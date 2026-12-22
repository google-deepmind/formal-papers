module

public import PaperLib.Combinatorics.Digraph.Tournament

/-!
# Tournament Irregularity, Semidegree Extremality, and Moon's Embedding Theorem

This module develops global irregularity, regular and almost regular tournaments, extremal
semidegree criteria, cyclic triangles on every regular tournament arc, and a constructive proof
of Moon's regular super-tournament embedding theorem via Hakimi's graph-orientation criterion:

1. **Irregularity, regularity, and almost regularity** (`Digraph.irregularity`,
   `Digraph.IsRegularTournament`, `Digraph.IsAlmostRegularTournament`):
   supremum characterization, empty and `⊥` values, converse reversal duality, isomorphism
   invariance, two-sided semidegree bounds `|2 d⁺(v) - (p - 1)| = |2 d⁻(v) - (p - 1)| ≤ i(T)`,
   parity `Odd (card V + D.irregularity)`, and order parity consequences for regular (`2n + 1`)
   and almost regular (`2n ≥ 2`) tournaments.
2. **Extremal semidegree dichotomies**:
   distinct balanced witnesses for `p ≥ 2`, constant `(2n + 1, n)` degrees for regular
   tournaments, distinct strict witnesses `2 d ≤ p - 2` and `2 d ≥ p` for non-regular tournaments,
   exact `n`/`(n - 1)` half-split for almost regular tournaments, two-sided strict `< p + 1`
   bounds forcing almost regularity alongside a one-sided separation witness on `Fin 4`, and
   universal `< p` upper bounds forcing regularity.
3. **Regular cyclic triangles** (`Digraph.IsRegularTournament.exists_three_cycle_arc`):
   every directed arc `(u, v)` of a regular tournament extends to a directed `3`-cycle `u → v → w`.
4. **Moon's regular super-tournament theorem**
   (`Digraph.IsTournament.exists_regular_super_tournament_on_sum`,
   `Digraph.IsTournament.exists_regular_super_tournament`):
   embedding any finite nonempty tournament `H` of order `p` with `i(H) ≤ m` and `Odd (p + m)`
   as an induced subtournament of a regular tournament on `V ⊕ Fin m` via Hakimi's criterion.
5. **Canonical regular, almost regular, and parity-obstruction witnesses** on `Fin 2`, `Fin 3`,
   and `Fin 4`.

## Main declarations

- `Digraph.irregularity`, `Digraph.IsRegularTournament`, `Digraph.IsAlmostRegularTournament`
- `Digraph.IsTournament.odd_card_add_irregularity`,
  `Digraph.IsTournament.irregularity_le_iff_two_mul_outDegree`,
  `Digraph.IsTournament.irregularity_le_iff_two_mul_inDegree`
- `Digraph.IsTournament.exists_two_mul_inDegree_le_and_ge`,
  `Digraph.IsTournament.exists_two_mul_outDegree_le_and_ge`,
  `Digraph.IsRegularTournament.exists_card_eq_two_mul_add_one`,
  `Digraph.IsTournament.exists_two_mul_inDegree_strict_of_not_regular`,
  `Digraph.IsTournament.exists_two_mul_outDegree_strict_of_not_regular`,
  `Digraph.IsAlmostRegularTournament.exists_card_eq_two_mul_and_degree_count`,
  `Digraph.IsTournament.isAlmostRegularTournament_of_forall_two_mul_lt_card_add_one`,
  `Digraph.IsTournament.isRegularTournament_of_forall_two_mul_inDegree_lt`,
  `Digraph.IsTournament.isRegularTournament_of_forall_two_mul_outDegree_lt`
- `Digraph.IsRegularTournament.exists_three_cycle_arc`
- `Digraph.IsTournament.exists_regular_super_tournament_on_sum`,
  `Digraph.IsTournament.exists_regular_super_tournament`
- `Digraph.isRegularTournament_cycTournamentFinThree`, `Digraph.almostRegularFinFour`,
  `Digraph.isAlmostRegularTournament_almostRegularFinFour`, `Digraph.finFourSourceOverCycThree`,
  `Digraph.not_exists_regular_tournament_fin_two`

## References

* Samvel Kh. Darbinyan, Gregory Z. Gutin, *On $d$-panconnected tournaments with large
  semidegrees*, arXiv:2112.08807 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace Digraph

/-! ### Section 1: Tournament Irregularity, Regularity, and Semidegree Calculus -/

section IrregularityAndRegularity
variable {V : Type*}

/-- The *irregularity* of a finite digraph `D`, defined as
`sup_{v ∈ V} |d⁺(v) - d⁻(v)|` (with convention `0` on empty vertex types). -/
noncomputable def irregularity [Fintype V] (D : Digraph V) : ℕ :=
  Finset.univ.sup fun v : V ↦ Int.natAbs ((D.outDegree v : ℤ) - D.inDegree v)

/-- Definitional unfolding of `Digraph.irregularity`. -/
lemma irregularity_def [Fintype V] (D : Digraph V) :
    D.irregularity =
      Finset.univ.sup fun v : V ↦ Int.natAbs ((D.outDegree v : ℤ) - D.inDegree v) := rfl

/-- Supremum characterization of `Digraph.irregularity`. -/
@[grind =] theorem irregularity_eq_sup [Fintype V] (D : Digraph V) :
    D.irregularity =
      Finset.univ.sup fun v : V ↦ Int.natAbs ((D.outDegree v : ℤ) - D.inDegree v) := rfl

/-- A digraph has irregularity at most `m` iff every vertex satisfies `|d⁺(v) - d⁻(v)| ≤ m`. -/
theorem irregularity_le_iff [Fintype V] {D : Digraph V} {m : ℕ} :
    D.irregularity ≤ m ↔ ∀ v : V, Int.natAbs ((D.outDegree v : ℤ) - D.inDegree v) ≤ m := by
  simp [irregularity]

/-- At every vertex `v`, `|d⁺(v) - d⁻(v)| ≤ D.irregularity`. -/
theorem natAbs_outDegree_sub_inDegree_le_irregularity [Fintype V] (D : Digraph V) (v : V) :
    Int.natAbs ((D.outDegree v : ℤ) - D.inDegree v) ≤ D.irregularity :=
  irregularity_le_iff.mp le_rfl v

/-- On any nonempty finite vertex type, some vertex realizes `|d⁺(v) - d⁻(v)| = D.irregularity`. -/
theorem exists_irregularity_eq_natAbs [Fintype V] [Nonempty V] (D : Digraph V) :
    ∃ v : V, Int.natAbs ((D.outDegree v : ℤ) - D.inDegree v) = D.irregularity := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup (univ : Finset V) univ_nonempty
    fun v : V ↦ Int.natAbs ((D.outDegree v : ℤ) - D.inDegree v)
  exact ⟨v, hv.symm⟩

/-- On an empty vertex type, `D.irregularity = 0`. -/
@[simp] theorem irregularity_of_isEmpty [Fintype V] [IsEmpty V] (D : Digraph V) :
    D.irregularity = 0 := by
  simp [irregularity]

/-- The empty digraph `⊥` has irregularity `0`. -/
@[simp] theorem irregularity_bot [Fintype V] : (⊥ : Digraph V).irregularity = 0 := by
  simp [irregularity]

/-- Converse reversal leaves `irregularity` unchanged. -/
@[simp] theorem irregularity_reverse [Fintype V] (D : Digraph V) :
    D.reverse.irregularity = D.irregularity := by
  refine le_antisymm ?_ ?_ <;> rw [irregularity_le_iff] <;> intro v
  · have hv := D.natAbs_outDegree_sub_inDegree_le_irregularity v
    rw [outDegree_reverse, inDegree_reverse,
      show (D.inDegree v : ℤ) - D.outDegree v = -((D.outDegree v : ℤ) - D.inDegree v) by omega,
      Int.natAbs_neg]
    exact hv
  · have hv := D.reverse.natAbs_outDegree_sub_inDegree_le_irregularity v
    rw [outDegree_reverse, inDegree_reverse] at hv
    rw [show (D.outDegree v : ℤ) - D.inDegree v = -((D.inDegree v : ℤ) - D.outDegree v) by omega,
      Int.natAbs_neg]
    exact hv

/-- Digraph isomorphisms preserve irregularity. -/
theorem Iso.irregularity_eq {W : Type*} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : E.irregularity = D.irregularity := by
  refine le_antisymm ?_ ?_ <;> rw [irregularity_le_iff] <;> intro v
  · obtain ⟨u, rfl⟩ := φ.surjective v
    simpa [φ.outDegree_eq u, φ.inDegree_eq u] using
      D.natAbs_outDegree_sub_inDegree_le_irregularity u
  · simpa [← φ.outDegree_eq v, ← φ.inDegree_eq v] using
      E.natAbs_outDegree_sub_inDegree_le_irregularity (φ v)

/-- A finite digraph `D` is a *regular tournament* if it is a tournament with
`D.outDegree v = D.inDegree v` at every vertex `v`. -/
def IsRegularTournament [Fintype V] (D : Digraph V) : Prop :=
  D.IsTournament ∧ ∀ v : V, D.outDegree v = D.inDegree v

/-- Definitional unfolding of `Digraph.IsRegularTournament`. -/
lemma isRegularTournament_def [Fintype V] (D : Digraph V) :
    D.IsRegularTournament = (D.IsTournament ∧ ∀ v : V, D.outDegree v = D.inDegree v) := rfl

/-- Characterization of `Digraph.IsRegularTournament`. -/
@[grind =] theorem isRegularTournament_iff [Fintype V] {D : Digraph V} :
    D.IsRegularTournament ↔ D.IsTournament ∧ ∀ v : V, D.outDegree v = D.inDegree v := .rfl

/-- Extract `D.IsTournament` from `D.IsRegularTournament`. -/
theorem IsRegularTournament.isTournament [Fintype V] {D : Digraph V}
    (h : D.IsRegularTournament) : D.IsTournament := h.1

/-- Every vertex of a regular tournament has equal outdegree and indegree. -/
theorem IsRegularTournament.outDegree_eq_inDegree [Fintype V] {D : Digraph V}
    (h : D.IsRegularTournament) (v : V) : D.outDegree v = D.inDegree v := h.2 v

/-- A finite digraph is a regular tournament iff it is a tournament of irregularity `0`. -/
theorem isRegularTournament_iff_irregularity_eq_zero [Fintype V] {D : Digraph V} :
    D.IsRegularTournament ↔ D.IsTournament ∧ D.irregularity = 0 := by
  constructor
  · rintro ⟨hT, hdeg⟩
    refine ⟨hT, Nat.le_zero.mp (irregularity_le_iff.mpr fun v ↦ ?_)⟩
    simp [hdeg v]
  · rintro ⟨hT, hi⟩
    refine ⟨hT, fun v ↦ ?_⟩
    have hle := D.natAbs_outDegree_sub_inDegree_le_irregularity v
    rw [hi, Nat.le_zero, Int.natAbs_eq_zero, sub_eq_zero] at hle
    exact Int.ofNat.inj hle

/-- Converse reversal preserves and reflects regular tournaments. -/
@[simp] theorem isRegularTournament_reverse_iff [Fintype V] {D : Digraph V} :
    D.reverse.IsRegularTournament ↔ D.IsRegularTournament := by
  simp only [isRegularTournament_iff_irregularity_eq_zero, isTournament_reverse_iff,
    irregularity_reverse]

/-- Digraph isomorphisms preserve and reflect regular tournaments. -/
theorem Iso.isRegularTournament_iff {W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    E.IsRegularTournament ↔ D.IsRegularTournament := by
  rw [isRegularTournament_iff_irregularity_eq_zero, isRegularTournament_iff_irregularity_eq_zero,
    φ.isTournament_iff, φ.irregularity_eq]

/-- A finite digraph `D` is an *almost regular tournament* if it is a tournament with
`D.irregularity = 1`. -/
def IsAlmostRegularTournament [Fintype V] (D : Digraph V) : Prop :=
  D.IsTournament ∧ D.irregularity = 1

/-- Definitional unfolding of `Digraph.IsAlmostRegularTournament`. -/
lemma isAlmostRegularTournament_def [Fintype V] (D : Digraph V) :
    D.IsAlmostRegularTournament = (D.IsTournament ∧ D.irregularity = 1) := rfl

/-- Characterization of `Digraph.IsAlmostRegularTournament`. -/
@[grind =] theorem isAlmostRegularTournament_iff [Fintype V] {D : Digraph V} :
    D.IsAlmostRegularTournament ↔ D.IsTournament ∧ D.irregularity = 1 := .rfl

/-- Extract `D.IsTournament` from `D.IsAlmostRegularTournament`. -/
theorem IsAlmostRegularTournament.isTournament [Fintype V] {D : Digraph V}
    (h : D.IsAlmostRegularTournament) : D.IsTournament := h.1

/-- An almost regular tournament has irregularity `1`. -/
theorem IsAlmostRegularTournament.irregularity_eq [Fintype V] {D : Digraph V}
    (h : D.IsAlmostRegularTournament) : D.irregularity = 1 := h.2

/-- An almost regular tournament is not regular. -/
theorem IsAlmostRegularTournament.not_isRegularTournament [Fintype V] {D : Digraph V}
    (h : D.IsAlmostRegularTournament) : ¬ D.IsRegularTournament := by
  intro hreg
  have h0 := (isRegularTournament_iff_irregularity_eq_zero.mp hreg).2
  have h1 := h.irregularity_eq
  omega

/-- Converse reversal preserves and reflects almost regular tournaments. -/
@[simp] theorem isAlmostRegularTournament_reverse_iff [Fintype V] {D : Digraph V} :
    D.reverse.IsAlmostRegularTournament ↔ D.IsAlmostRegularTournament := by
  simp only [isAlmostRegularTournament_iff, isTournament_reverse_iff, irregularity_reverse]

/-- Digraph isomorphisms preserve and reflect almost regular tournaments. -/
theorem Iso.isAlmostRegularTournament_iff {W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    E.IsAlmostRegularTournament ↔ D.IsAlmostRegularTournament :=
  and_congr φ.isTournament_iff.symm (by rw [φ.irregularity_eq])

/-- In a finite nonempty tournament of order `p`, `|d⁺(v) - d⁻(v)|` agrees with both
`|2 d⁺(v) - (p - 1)|` and `|2 d⁻(v) - (p - 1)|`. -/
theorem IsTournament.natAbs_outDegree_sub_inDegree [Fintype V] [Nonempty V] {D : Digraph V}
    (hT : D.IsTournament) (v : V) :
    Int.natAbs ((D.outDegree v : ℤ) - D.inDegree v) =
      Int.natAbs (2 * (D.outDegree v : ℤ) - ((Fintype.card V : ℤ) - 1)) ∧
    Int.natAbs ((D.outDegree v : ℤ) - D.inDegree v) =
      Int.natAbs (2 * (D.inDegree v : ℤ) - ((Fintype.card V : ℤ) - 1)) := by
  have hsum := hT.outDegree_add_inDegree v
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have h1 : (D.outDegree v : ℤ) - D.inDegree v =
      2 * (D.outDegree v : ℤ) - ((Fintype.card V : ℤ) - 1) := by omega
  have h2 : -((D.outDegree v : ℤ) - D.inDegree v) =
      2 * (D.inDegree v : ℤ) - ((Fintype.card V : ℤ) - 1) := by omega
  refine ⟨congrArg Int.natAbs h1, ?_⟩
  rw [← Int.natAbs_neg]
  exact congrArg Int.natAbs h2

/-- Semidegree lower envelope for outdegrees in a nonempty finite tournament:
`card V - 1 ≤ 2 * outDegree v + irregularity`. -/
theorem IsTournament.le_two_mul_outDegree_add_irregularity [Fintype V] [Nonempty V]
    {D : Digraph V} (hT : D.IsTournament) (v : V) :
    Fintype.card V - 1 ≤ 2 * D.outDegree v + D.irregularity := by
  have hnat := (hT.natAbs_outDegree_sub_inDegree v).1
  have hle : Int.natAbs ((D.outDegree v : ℤ) - D.inDegree v) ≤ D.irregularity :=
    D.natAbs_outDegree_sub_inDegree_le_irregularity v
  rw [hnat] at hle
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

/-- Semidegree upper envelope for outdegrees in a nonempty finite tournament:
`2 * outDegree v ≤ card V - 1 + irregularity`. -/
theorem IsTournament.two_mul_outDegree_le_card_sub_one_add_irregularity [Fintype V] [Nonempty V]
    {D : Digraph V} (hT : D.IsTournament) (v : V) :
    2 * D.outDegree v ≤ Fintype.card V - 1 + D.irregularity := by
  have hnat := (hT.natAbs_outDegree_sub_inDegree v).1
  have hle : Int.natAbs ((D.outDegree v : ℤ) - D.inDegree v) ≤ D.irregularity :=
    D.natAbs_outDegree_sub_inDegree_le_irregularity v
  rw [hnat] at hle
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

/-- Semidegree lower envelope for indegrees in a nonempty finite tournament:
`card V - 1 ≤ 2 * inDegree v + irregularity`. -/
theorem IsTournament.le_two_mul_inDegree_add_irregularity [Fintype V] [Nonempty V]
    {D : Digraph V} (hT : D.IsTournament) (v : V) :
    Fintype.card V - 1 ≤ 2 * D.inDegree v + D.irregularity := by
  simpa [outDegree_reverse, irregularity_reverse] using
    (isTournament_reverse_iff.mpr hT).le_two_mul_outDegree_add_irregularity v

/-- Semidegree upper envelope for indegrees in a nonempty finite tournament:
`2 * inDegree v ≤ card V - 1 + irregularity`. -/
theorem IsTournament.two_mul_inDegree_le_card_sub_one_add_irregularity [Fintype V] [Nonempty V]
    {D : Digraph V} (hT : D.IsTournament) (v : V) :
    2 * D.inDegree v ≤ Fintype.card V - 1 + D.irregularity := by
  simpa [outDegree_reverse, irregularity_reverse] using
    (isTournament_reverse_iff.mpr hT).two_mul_outDegree_le_card_sub_one_add_irregularity v

/-- Two-sided outdegree characterization of `irregularity ≤ m` in nonempty tournaments. -/
theorem IsTournament.irregularity_le_iff_two_mul_outDegree [Fintype V] [Nonempty V]
    {D : Digraph V} (hT : D.IsTournament) {m : ℕ} :
    D.irregularity ≤ m ↔
      ∀ v : V, Fintype.card V - 1 ≤ 2 * D.outDegree v + m ∧
        2 * D.outDegree v ≤ Fintype.card V - 1 + m := by
  constructor
  · intro hm v
    exact ⟨hT.le_two_mul_outDegree_add_irregularity v |>.trans (Nat.add_le_add_left hm _),
      hT.two_mul_outDegree_le_card_sub_one_add_irregularity v |>.trans (Nat.add_le_add_left hm _)⟩
  · intro h
    rw [irregularity_le_iff]
    intro v
    have hnat := (hT.natAbs_outDegree_sub_inDegree v).1
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    obtain ⟨hl, hu⟩ := h v
    rw [hnat]
    omega

/-- Two-sided indegree characterization of `irregularity ≤ m` in nonempty tournaments. -/
theorem IsTournament.irregularity_le_iff_two_mul_inDegree [Fintype V] [Nonempty V]
    {D : Digraph V} (hT : D.IsTournament) {m : ℕ} :
    D.irregularity ≤ m ↔
      ∀ v : V, Fintype.card V - 1 ≤ 2 * D.inDegree v + m ∧
        2 * D.inDegree v ≤ Fintype.card V - 1 + m := by
  simpa [outDegree_reverse, irregularity_reverse] using
    (isTournament_reverse_iff.mpr hT).irregularity_le_iff_two_mul_outDegree (m := m)

/-- **Parity and global bound**: in any finite nonempty tournament `D`, `card V + D.irregularity`
is odd and `D.irregularity ≤ Fintype.card V - 1`. -/
theorem IsTournament.odd_card_add_irregularity [Fintype V] [Nonempty V] {D : Digraph V}
    (hT : D.IsTournament) : Odd (Fintype.card V + D.irregularity) := by
  obtain ⟨v, hv⟩ := D.exists_irregularity_eq_natAbs
  have hsum := hT.outDegree_add_inDegree v
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have habs :
      Int.natAbs ((D.outDegree v : ℤ) - D.inDegree v) = D.outDegree v - D.inDegree v ∨
      Int.natAbs ((D.outDegree v : ℤ) - D.inDegree v) = D.inDegree v - D.outDegree v := by
    omega
  rcases habs with heq | heq
  · have hle : D.inDegree v ≤ D.outDegree v := by omega
    refine ⟨Fintype.card V - 1 - D.inDegree v, ?_⟩
    omega
  · have hle : D.outDegree v ≤ D.inDegree v := by omega
    refine ⟨Fintype.card V - 1 - D.outDegree v, ?_⟩
    omega

/-- Upper bound `D.irregularity ≤ Fintype.card V - 1` for finite tournaments. -/
theorem IsTournament.irregularity_le_card_sub_one [Fintype V] {D : Digraph V}
    (hT : D.IsTournament) : D.irregularity ≤ Fintype.card V - 1 := by
  rw [irregularity_le_iff]
  intro v
  have hsum := hT.outDegree_add_inDegree v
  omega

/-- Every nonempty finite regular tournament has odd order. -/
theorem IsRegularTournament.odd_card [Fintype V] [Nonempty V] {D : Digraph V}
    (hreg : D.IsRegularTournament) : Odd (Fintype.card V) := by
  have hi := (isRegularTournament_iff_irregularity_eq_zero.mp hreg).2
  simpa [hi] using hreg.isTournament.odd_card_add_irregularity

/-- Every almost regular tournament has order at least `2`. -/
theorem IsAlmostRegularTournament.two_le_card [Fintype V] {D : Digraph V}
    (halm : D.IsAlmostRegularTournament) : 2 ≤ Fintype.card V := by
  by_contra hlt
  have hle1 : Fintype.card V ≤ 1 := by omega
  have h01 : Fintype.card V = 0 ∨ Fintype.card V = 1 := by omega
  rcases h01 with hc0 | hc1
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hc0
    have hi := halm.irregularity_eq
    simp only [irregularity_of_isEmpty] at hi
    omega
  · obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.mp hc1
    have hsum := halm.isTournament.outDegree_add_inDegree v
    rw [hc1] at hsum
    have h0 : D.outDegree v = 0 ∧ D.inDegree v = 0 := by omega
    have hreg : D.IsRegularTournament := by
      refine ⟨halm.isTournament, fun w ↦ ?_⟩
      obtain rfl : w = v := hv w
      omega
    exact halm.not_isRegularTournament hreg

/-- Every almost regular tournament has even order. -/
theorem IsAlmostRegularTournament.even_card [Fintype V] {D : Digraph V}
    (halm : D.IsAlmostRegularTournament) : Even (Fintype.card V) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by have := halm.two_le_card; omega)
  have hodd := halm.isTournament.odd_card_add_irregularity
  rw [halm.irregularity_eq] at hodd
  exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)

end IrregularityAndRegularity

/-! ### Section 2: Extremal Semidegree Dichotomies and Regular Cyclic Triangles -/

section SemidegreeDichotomies
variable {V : Type*}

private lemma two_mul_sum_inDegree_eq_card_mul [Fintype V] {D : Digraph V} (hT : D.IsTournament) :
    2 * ∑ v : V, D.inDegree v = Fintype.card V * (Fintype.card V - 1) := by
  rw [sum_inDegree_eq_arcCount, hT.arcCount_eq_choose_two, Nat.choose_two_right,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd]

/-- Every nonempty regular tournament has order `2 * n + 1` and constant
indegrees and outdegrees equal to `n`. -/
theorem IsRegularTournament.exists_card_eq_two_mul_add_one [Fintype V] [Nonempty V]
    {D : Digraph V} (hreg : D.IsRegularTournament) :
    ∃ n : ℕ, Fintype.card V = 2 * n + 1 ∧ ∀ x : V, D.inDegree x = n ∧ D.outDegree x = n := by
  obtain ⟨n, hn⟩ := hreg.odd_card
  refine ⟨n, hn, fun x ↦ ?_⟩
  have hsum := hreg.isTournament.outDegree_add_inDegree x
  have heq := hreg.outDegree_eq_inDegree x
  omega

/-- Any finite tournament that is not regular has at least `2` vertices. -/
theorem IsTournament.two_le_card_of_not_regular [Fintype V] {D : Digraph V}
    (hT : D.IsTournament) (hnreg : ¬ D.IsRegularTournament) : 2 ≤ Fintype.card V := by
  by_contra hlt
  have hle1 : Fintype.card V ≤ 1 := by omega
  apply hnreg
  refine ⟨hT, fun v ↦ ?_⟩
  have hsum := hT.outDegree_add_inDegree v
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have h0 : Fintype.card V - 1 = 0 := by omega
  omega

/-- Any non-regular finite tournament contains two distinct vertices `x ≠ y` with
`2 * inDegree x ≤ card V - 2` and `card V ≤ 2 * inDegree y`. -/
theorem IsTournament.exists_two_mul_inDegree_strict_of_not_regular [Fintype V] {D : Digraph V}
    (hT : D.IsTournament) (hnreg : ¬ D.IsRegularTournament) :
    ∃ x y : V,
      x ≠ y ∧ 2 * D.inDegree x ≤ Fintype.card V - 2 ∧ Fintype.card V ≤ 2 * D.inDegree y := by
  have hcard : 2 ≤ Fintype.card V := hT.two_le_card_of_not_regular hnreg
  have hsum : 2 * ∑ v : V, D.inDegree v = Fintype.card V * (Fintype.card V - 1) :=
    two_mul_sum_inDegree_eq_card_mul hT
  have hnot_eq : ¬ ∀ v : V, 2 * D.inDegree v = Fintype.card V - 1 := by
    intro hall
    apply hnreg
    refine ⟨hT, fun v ↦ ?_⟩
    have h1 := hall v
    have h2 := hT.outDegree_add_inDegree v
    omega
  have hsum2 : ∑ v : V, (2 * D.inDegree v) = ∑ _v : V, (Fintype.card V - 1) := by
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hex_lt : ∃ x : V, 2 * D.inDegree x < Fintype.card V - 1 := by
    by_contra hge
    push Not at hge
    have hall : ∀ v : V, 2 * D.inDegree v = Fintype.card V - 1 := fun v ↦
      Nat.le_antisymm (by
        by_contra hgt
        have hsum_gt : ∑ w : V, (Fintype.card V - 1) < ∑ w : V, (2 * D.inDegree w) :=
          Finset.sum_lt_sum (fun w _ ↦ hge w) ⟨v, Finset.mem_univ v, by omega⟩
        omega) (hge v)
    exact hnot_eq hall
  have hex_gt : ∃ y : V, Fintype.card V - 1 < 2 * D.inDegree y := by
    by_contra hle
    push Not at hle
    have hall : ∀ v : V, 2 * D.inDegree v = Fintype.card V - 1 := fun v ↦
      Nat.le_antisymm (hle v) (by
        by_contra hlt
        have hsum_lt : ∑ w : V, (2 * D.inDegree w) < ∑ w : V, (Fintype.card V - 1) :=
          Finset.sum_lt_sum (fun w _ ↦ hle w) ⟨v, Finset.mem_univ v, by omega⟩
        omega)
    exact hnot_eq hall
  obtain ⟨x, hx⟩ := hex_lt
  obtain ⟨y, hy⟩ := hex_gt
  refine ⟨x, y, fun hxy ↦ ?_, by omega, by omega⟩
  subst hxy; omega

/-- Any non-regular finite tournament contains two distinct vertices `u ≠ v` with
`2 * outDegree u ≤ card V - 2` and `card V ≤ 2 * outDegree v`. -/
theorem IsTournament.exists_two_mul_outDegree_strict_of_not_regular [Fintype V] {D : Digraph V}
    (hT : D.IsTournament) (hnreg : ¬ D.IsRegularTournament) :
    ∃ u v : V,
      u ≠ v ∧ 2 * D.outDegree u ≤ Fintype.card V - 2 ∧ Fintype.card V ≤ 2 * D.outDegree v := by
  simpa [inDegree_reverse] using
    (isTournament_reverse_iff.mpr hT).exists_two_mul_inDegree_strict_of_not_regular
      (by simpa [isRegularTournament_reverse_iff] using hnreg)

/-- Any tournament on at least `2` vertices contains distinct vertices `x ≠ y` with
`2 * inDegree x ≤ card V - 1` and `card V - 1 ≤ 2 * inDegree y`. -/
theorem IsTournament.exists_two_mul_inDegree_le_and_ge [Fintype V] {D : Digraph V}
    (hT : D.IsTournament) (hcard : 2 ≤ Fintype.card V) :
    ∃ x y : V,
      x ≠ y ∧ 2 * D.inDegree x ≤ Fintype.card V - 1 ∧ Fintype.card V - 1 ≤ 2 * D.inDegree y := by
  by_cases hreg : D.IsRegularTournament
  · have hpos : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x, y, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    obtain ⟨n, hn, hdeg⟩ := hreg.exists_card_eq_two_mul_add_one
    refine ⟨x, y, hne, ?_, ?_⟩
    · have := (hdeg x).1; omega
    · have := (hdeg y).1; omega
  · obtain ⟨x, y, hne, hx, hy⟩ := hT.exists_two_mul_inDegree_strict_of_not_regular hreg
    exact ⟨x, y, hne, by omega, by omega⟩

/-- Any tournament on at least `2` vertices contains distinct vertices `u ≠ v` with
`2 * outDegree u ≤ card V - 1` and `card V - 1 ≤ 2 * outDegree v`. -/
theorem IsTournament.exists_two_mul_outDegree_le_and_ge [Fintype V] {D : Digraph V}
    (hT : D.IsTournament) (hcard : 2 ≤ Fintype.card V) :
    ∃ u v : V,
      u ≠ v ∧ 2 * D.outDegree u ≤ Fintype.card V - 1 ∧ Fintype.card V - 1 ≤ 2 * D.outDegree v := by
  simpa [inDegree_reverse] using
    (isTournament_reverse_iff.mpr hT).exists_two_mul_inDegree_le_and_ge hcard

/-- Every almost regular tournament has order `2 * n` (`1 ≤ n`) with `n` vertices having
`(inDegree, outDegree) = (n, n - 1)` and `n` vertices having `(n - 1, n)`. -/
theorem IsAlmostRegularTournament.exists_card_eq_two_mul_and_degree_count [Fintype V]
    {D : Digraph V} (halm : D.IsAlmostRegularTournament) :
    ∃ n : ℕ, 1 ≤ n ∧ Fintype.card V = 2 * n ∧
      (∀ v : V, (D.inDegree v = n ∧ D.outDegree v = n - 1) ∨
        (D.inDegree v = n - 1 ∧ D.outDegree v = n)) ∧
      ({v : V | D.inDegree v = n}.ncard = n ∧
        {v : V | D.outDegree v = n}.ncard = n) := by
  obtain ⟨n, hn⟩ := halm.even_card
  have h2card : 2 ≤ Fintype.card V := halm.two_le_card
  have hn1 : 1 ≤ n := by omega
  have hcard : Fintype.card V = 2 * n := by omega
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdeg_dich : ∀ v : V,
      (D.inDegree v = n ∧ D.outDegree v = n - 1) ∨
      (D.inDegree v = n - 1 ∧ D.outDegree v = n) := by
    intro v
    have hlow := halm.isTournament.le_two_mul_inDegree_add_irregularity v
    have hhigh := halm.isTournament.two_mul_inDegree_le_card_sub_one_add_irregularity v
    have hsum := halm.isTournament.outDegree_add_inDegree v
    rw [halm.irregularity_eq, hcard] at hlow hhigh
    rw [hcard] at hsum
    omega
  let S : Set V := {v : V | D.inDegree v = n}
  let k : ℕ := S.ncard
  classical
  let Sf : Finset V := Finset.univ.filter fun v : V ↦ D.inDegree v = n
  have hk_eq : k = #Sf := by
    dsimp [k, S, Sf]
    rw [← Set.ncard_coe_finset]
    congr 1; ext v; simp
  have hpart :
      ∑ v : V, D.inDegree v = ∑ v ∈ Sf, D.inDegree v + ∑ v ∈ Sfᶜ, D.inDegree v := by
    rw [Finset.sum_add_sum_compl Sf (fun v ↦ D.inDegree v)]
  have hSf_sum : ∑ v ∈ Sf, D.inDegree v = k * n := by
    have hcongr : ∑ v ∈ Sf, D.inDegree v = ∑ _v ∈ Sf, n :=
      Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
    rw [hcongr, Finset.sum_const, smul_eq_mul, hk_eq]
  have hcompl_card : #Sfᶜ = 2 * n - k := by
    rw [Finset.card_compl, hcard, hk_eq]
  have hcompl_sum : ∑ v ∈ Sfᶜ, D.inDegree v = (2 * n - k) * (n - 1) := by
    have hcongr : ∑ v ∈ Sfᶜ, D.inDegree v = ∑ _v ∈ Sfᶜ, (n - 1) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne : D.inDegree v ≠ n := by simpa [Sf] using hv
      exact (hdeg_dich v).elim (fun h ↦ absurd h.1 hne) (fun h ↦ h.1)
    rw [hcongr, Finset.sum_const, smul_eq_mul, hcompl_card]
  have htotal : 2 * ∑ v : V, D.inDegree v = 2 * n * (2 * n - 1) := by
    simpa [hcard] using two_mul_sum_inDegree_eq_card_mul halm.isTournament
  have hk_le : k ≤ 2 * n := by
    rw [hk_eq, ← hcard]; exact Finset.card_le_univ Sf
  have hk_n : k = n := by
    have htot_z : 2 * ((k : ℤ) * n + (2 * (n : ℤ) - k) * ((n : ℤ) - 1)) =
        2 * (n : ℤ) * (2 * (n : ℤ) - 1) := by
      have h1 : ∑ v : V, D.inDegree v = k * n + (2 * n - k) * (n - 1) := by
        rw [hpart, hSf_sum, hcompl_sum]
      have h2 : 2 * (k * n + (2 * n - k) * (n - 1)) = 2 * n * (2 * n - 1) := by
        rw [← h1, htotal]
      have h2z : (2 * (k * n + (2 * n - k) * (n - 1)) : ℤ) = (2 * n * (2 * n - 1) : ℕ) := by
        exact_mod_cast h2
      have hsub3 : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
      push_cast at h2z
      rwa [hsub3] at h2z
    have hkn_z : (k : ℤ) = n := by linarith
    exact_mod_cast hkn_z
  let SfOut : Finset V := Finset.univ.filter fun v : V ↦ D.outDegree v = n
  have hSfOut_eq : SfOut = Sfᶜ := by
    ext v
    simp only [SfOut, Sf, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hdeg_dich v with ⟨hin, hout⟩ | ⟨hin, hout⟩ <;> constructor <;> intro h <;> omega
  have hk_out : {v : V | D.outDegree v = n}.ncard = n := by
    have hnc : {v : V | D.outDegree v = n}.ncard = #SfOut := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext v; simp [SfOut, Set.mem_ofPred_eq]
    rw [hnc, hSfOut_eq, hcompl_card, hk_n]
    omega
  exact ⟨n, hn1, hcard, hdeg_dich, ⟨hk_n, hk_out⟩⟩

/-- If a non-regular finite tournament satisfies both `2 * inDegree v < card V + 1` and
`2 * outDegree v < card V + 1` at every vertex `v`, then it is almost regular. -/
theorem IsTournament.isAlmostRegularTournament_of_forall_two_mul_lt_card_add_one [Fintype V]
    {D : Digraph V} (hT : D.IsTournament) (hnreg : ¬ D.IsRegularTournament)
    (hin : ∀ v : V, 2 * D.inDegree v < Fintype.card V + 1)
    (hout : ∀ v : V, 2 * D.outDegree v < Fintype.card V + 1) :
    D.IsAlmostRegularTournament := by
  refine ⟨hT, ?_⟩
  have h2le : 2 ≤ Fintype.card V := hT.two_le_card_of_not_regular hnreg
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hle1 : D.irregularity ≤ 1 := by
    rw [irregularity_le_iff]
    intro v
    have hsum := hT.outDegree_add_inDegree v
    have hi := hin v
    have ho := hout v
    omega
  have hne0 : D.irregularity ≠ 0 := fun h0 ↦
    hnreg (isRegularTournament_iff_irregularity_eq_zero.mpr ⟨hT, h0⟩)
  omega

/-- Separating witness on `Fin 4`: a source vertex `3` dominating the cyclic `3`-tournament
`0 → 1 → 2 → 0`. Every vertex satisfies `2 * inDegree v < 5`, yet its irregularity is `3`. -/
def finFourSourceOverCycThree : Digraph (Fin 4) where
  Adj u v :=
    (u = 3 ∧ v ≠ 3) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)

/-- Definitional unfolding of `Digraph.finFourSourceOverCycThree`. -/
lemma finFourSourceOverCycThree_def :
    finFourSourceOverCycThree =
      ⟨fun u v : Fin 4 ↦
        (u = 3 ∧ v ≠ 3) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)⟩ := rfl

/-- Adjacency characterization for `Digraph.finFourSourceOverCycThree`. -/
@[simp, grind =] theorem finFourSourceOverCycThree_adj (u v : Fin 4) :
    finFourSourceOverCycThree.Adj u v ↔
      (u = 3 ∧ v ≠ 3) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := .rfl

/-- Decidable adjacency instance for `Digraph.finFourSourceOverCycThree`. -/
instance instDecidableRelFinFourSourceOverCycThreeAdj :
    DecidableRel finFourSourceOverCycThree.Adj := fun u v ↦
  inferInstanceAs
    (Decidable ((u = 3 ∧ v ≠ 3) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)))

/-- `Digraph.finFourSourceOverCycThree` is a tournament on `Fin 4`. -/
theorem isTournament_finFourSourceOverCycThree : finFourSourceOverCycThree.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨by decide, fun u v hne ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl hne | decide

/-- Every vertex of `finFourSourceOverCycThree` satisfies `2 * inDegree v < 4 + 1`. -/
theorem two_mul_inDegree_lt_finFourSourceOverCycThree (v : Fin 4) :
    2 * finFourSourceOverCycThree.inDegree v < Fintype.card (Fin 4) + 1 := by
  rw [inDegree_eq_card_filter, Fintype.card_fin]
  fin_cases v <;> decide

/-- `finFourSourceOverCycThree` has irregularity `3`, so it is non-regular and not almost
regular despite satisfying the one-sided bound `∀ v, 2 * inDegree v < card + 1`. -/
theorem not_isAlmostRegularTournament_finFourSourceOverCycThree :
    ¬ finFourSourceOverCycThree.IsRegularTournament ∧
      finFourSourceOverCycThree.irregularity = 3 ∧
      ¬ finFourSourceOverCycThree.IsAlmostRegularTournament := by
  have hout3 : finFourSourceOverCycThree.outDegree 3 = 3 := by
    rw [outDegree_eq_card_filter]; decide
  have hin3 : finFourSourceOverCycThree.inDegree 3 = 0 := by
    rw [inDegree_eq_card_filter]; decide
  have hirr_ge : 3 ≤ finFourSourceOverCycThree.irregularity := by
    have h := finFourSourceOverCycThree.natAbs_outDegree_sub_inDegree_le_irregularity 3
    rw [hout3, hin3] at h
    exact h
  have hirr_le : finFourSourceOverCycThree.irregularity ≤ 3 := by
    simpa [Fintype.card_fin] using
      isTournament_finFourSourceOverCycThree.irregularity_le_card_sub_one
  have hirr : finFourSourceOverCycThree.irregularity = 3 := Nat.le_antisymm hirr_le hirr_ge
  refine ⟨fun hreg ↦ ?_, hirr, fun halm ↦ by have := halm.irregularity_eq; omega⟩
  have h0 := (isRegularTournament_iff_irregularity_eq_zero.mp hreg).2
  omega

/-- If every vertex of a finite tournament satisfies `2 * inDegree v < card V`, then the
tournament is regular. -/
theorem IsTournament.isRegularTournament_of_forall_two_mul_inDegree_lt [Fintype V]
    {D : Digraph V} (hT : D.IsTournament) (hin : ∀ v : V, 2 * D.inDegree v < Fintype.card V) :
    D.IsRegularTournament := by
  by_contra hnreg
  obtain ⟨_, y, _, _, hy⟩ := hT.exists_two_mul_inDegree_strict_of_not_regular hnreg
  exact absurd (hin y) (Nat.not_lt.mpr hy)

/-- If every vertex of a finite tournament satisfies `2 * outDegree v < card V`, then the
tournament is regular. -/
theorem IsTournament.isRegularTournament_of_forall_two_mul_outDegree_lt [Fintype V]
    {D : Digraph V} (hT : D.IsTournament) (hout : ∀ v : V, 2 * D.outDegree v < Fintype.card V) :
    D.IsRegularTournament := by
  rw [← isRegularTournament_reverse_iff]
  exact (isTournament_reverse_iff.mpr hT).isRegularTournament_of_forall_two_mul_inDegree_lt
    (fun v ↦ by simpa [inDegree_reverse] using hout v)

/-- **Regular cyclic triangles**: every arc `(u, v)` of a finite regular tournament belongs to a
directed `3`-cycle `u → v → w → u`. -/
theorem IsRegularTournament.exists_three_cycle_arc [Fintype V] {D : Digraph V}
    (hreg : D.IsRegularTournament) {u v : V} (huv : D.Adj u v) :
    ∃ w : V, w ≠ u ∧ w ≠ v ∧ D.Adj v w ∧ D.Adj w u := by
  have : Nonempty V := ⟨u⟩
  obtain ⟨n, hcard, hdeg⟩ := hreg.exists_card_eq_two_mul_add_one
  have hne : u ≠ v := hreg.isTournament.isLoopless.ne_of_adj huv
  classical
  let A : Finset V := univ.filter fun w : V ↦ D.Adj v w
  let B : Finset V := univ.filter fun w : V ↦ D.Adj w u
  let S : Finset V := (univ : Finset V) \ {u, v}
  have hAS : A ⊆ S := by
    intro w hw
    have hvw : D.Adj v w := (mem_filter.mp hw).2
    refine mem_sdiff.mpr ⟨mem_univ w, ?_⟩
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun hwu ↦ hreg.isTournament.isOriented.not_adj_symm huv (hwu ▸ hvw),
      (hreg.isTournament.isLoopless.ne_of_adj hvw).symm⟩
  have hBS : B ⊆ S := by
    intro w hw
    have hwu : D.Adj w u := (mem_filter.mp hw).2
    refine mem_sdiff.mpr ⟨mem_univ w, ?_⟩
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hreg.isTournament.isLoopless.ne_of_adj hwu,
      fun hwv ↦ hreg.isTournament.isOriented.not_adj_symm huv (hwv ▸ hwu)⟩
  have hAcard : #A = n := by
    simpa [A, outDegree_eq_card_filter] using (hdeg v).2
  have hBcard : #B = n := by
    simpa [B, inDegree_eq_card_filter] using (hdeg u).1
  have hScard : #S = 2 * n - 1 := by
    have hsub : ({u, v} : Finset V) ⊆ univ := subset_univ _
    have hpair : #({u, v} : Finset V) = 2 := card_pair hne
    rw [card_sdiff_of_subset hsub, card_univ, hpair, hcard]
    omega
  have hUle : #(A ∪ B) ≤ #S := card_le_card (Finset.union_subset hAS hBS)
  have hIpos : 0 < #(A ∩ B) := by
    have hUI := card_union_add_card_inter A B
    have hn1 : 1 ≤ n := by
      have : 2 ≤ Fintype.card V := by
        rw [← card_pair hne]; exact card_le_univ _
      omega
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hIpos
  obtain ⟨hwA, hwB⟩ := mem_inter.mp hw
  have hwS := hAS hwA
  simp only [S, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hwS
  exact ⟨w, hwS.1, hwS.2, (mem_filter.mp hwA).2, (mem_filter.mp hwB).2⟩

end SemidegreeDichotomies

/-! ### Section 3: Moon's Regular Super-Tournament Embedding Theorem -/

section MoonsTheorem

private def moonSuperGraph (V : Type*) (m : ℕ) : SimpleGraph (V ⊕ Fin m) where
  Adj x y := match x, y with
    | .inl _, .inl _ => False
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr j₁, .inr j₂ => j₁ ≠ j₂
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x hx ↦ by
    cases x with
    | inl _ => exact hx
    | inr _ => exact hx rfl⟩

private instance instDecidableRelMoonSuperGraph (V : Type*) (m : ℕ) :
    DecidableRel (moonSuperGraph V m).Adj := fun x y ↦ by
  cases x <;> cases y <;> dsimp [moonSuperGraph] <;> infer_instance

private lemma disjoint_map_inl_map_inr {V W : Type*} (A : Finset V) (B : Finset W) :
    Disjoint (A.map ⟨Sum.inl, Sum.inl_injective⟩) (B.map ⟨Sum.inr, Sum.inr_injective⟩) :=
  Finset.disjoint_left.mpr fun _ hz1 hz2 ↦ by
    rcases Finset.mem_map.mp hz1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hz2 with ⟨_, _, h⟩
    cases h

private lemma card_filter_moonSuperGraph {V : Type*} [DecidableEq V] (m : ℕ)
    (A : Finset V) (B : Finset (Fin m)) (x : V ⊕ Fin m) :
    #{y ∈ A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩ |
        (moonSuperGraph V m).Adj x y} =
      match x with
      | .inl _ => #B
      | .inr j => #A + (if j ∈ B then #B - 1 else #B) := by
  classical
  let S₀ : Finset (V ⊕ Fin m) :=
    A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj := disjoint_map_inl_map_inr A B
  change #{y ∈ S₀ | (moonSuperGraph V m).Adj x y} = _
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  cases x with
  | inl u =>
    have hL :
        #{y ∈ A.map ⟨Sum.inl, Sum.inl_injective⟩ | (moonSuperGraph V m).Adj (.inl u) y} = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun z hz ↦ by
        rcases Finset.mem_map.mp hz with ⟨_, _, rfl⟩; simp [moonSuperGraph])
    have hR :
        #{y ∈ B.map ⟨Sum.inr, Sum.inr_injective⟩ | (moonSuperGraph V m).Adj (.inl u) y} = #B := by
      have :
          {z ∈ B.map ⟨Sum.inr, Sum.inr_injective⟩ | (moonSuperGraph V m).Adj (.inl u) z} =
            B.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
          and_iff_left_iff_imp]
        rintro ⟨b, _, rfl⟩
        trivial
      rw [this, Finset.card_map]
    rw [hL, hR, zero_add]
  | inr j =>
    have hL :
        #{y ∈ A.map ⟨Sum.inl, Sum.inl_injective⟩ | (moonSuperGraph V m).Adj (.inr j) y} = #A := by
      have :
          {z ∈ A.map ⟨Sum.inl, Sum.inl_injective⟩ | (moonSuperGraph V m).Adj (.inr j) z} =
            A.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
          and_iff_left_iff_imp]
        rintro ⟨a, _, rfl⟩
        trivial
      rw [this, Finset.card_map]
    have hR : #{y ∈ B.map ⟨Sum.inr, Sum.inr_injective⟩ | (moonSuperGraph V m).Adj (.inr j) y} =
        if j ∈ B then #B - 1 else #B := by
      have hfil :
          {z ∈ B.map ⟨Sum.inr, Sum.inr_injective⟩ | (moonSuperGraph V m).Adj (.inr j) z} =
            (B.erase j).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
          Finset.mem_erase]
        constructor
        · rintro ⟨⟨b, hb, rfl⟩, hne⟩
          exact ⟨b, ⟨hne.symm, hb⟩, rfl⟩
        · rintro ⟨b, ⟨hne, hb⟩, rfl⟩
          exact ⟨⟨b, hb, rfl⟩, hne.symm⟩
      rw [hfil, Finset.card_map]
      split_ifs with hj
      · exact Finset.card_erase_of_mem hj
      · rw [Finset.erase_eq_of_notMem hj]
    rw [hL, hR]

private lemma two_mul_edgeFinset_moonSuperGraph {V : Type*} [Fintype V] (m : ℕ) :
    2 * #(moonSuperGraph V m).edgeFinset =
      2 * Fintype.card V * m + m * (m - 1) := by
  classical
  have hsum := (moonSuperGraph V m).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ x : V ⊕ Fin m,
      (moonSuperGraph V m).degree x = match x with
        | .inl _ => m
        | .inr _ => Fintype.card V + (m - 1) := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hU : (univ : Finset (V ⊕ Fin m)) =
        (univ : Finset V).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (univ : Finset (Fin m)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext z; cases z <;> simp
    have hnf : (moonSuperGraph V m).neighborFinset x =
        {y ∈ (univ : Finset (V ⊕ Fin m)) | (moonSuperGraph V m).Adj x y} := by
      ext z; simp [SimpleGraph.mem_neighborFinset]
    rw [hnf, hU]
    have hcard := card_filter_moonSuperGraph (V := V) m univ univ x
    cases x with
    | inl u => simpa using hcard
    | inr j => simpa using hcard
  rw [← hsum]
  calc
    ∑ x : V ⊕ Fin m, (moonSuperGraph V m).degree x
        = ∑ u : V, (moonSuperGraph V m).degree (.inl u) +
          ∑ j : Fin m, (moonSuperGraph V m).degree (.inr j) := by
          rw [Fintype.sum_sum_type]
    _ = ∑ _u : V, m + ∑ _j : Fin m, (Fintype.card V + (m - 1)) := by
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> simp [hdeg]
    _ = Fintype.card V * m + m * (Fintype.card V + (m - 1)) := by
          simp [Finset.sum_const]
    _ = 2 * Fintype.card V * m + m * (m - 1) := by ring

private lemma two_mul_induce_edgeFinset_moonSuperGraph {V : Type*}
    (m : ℕ) (S : Finset (V ⊕ Fin m)) :
    2 * #((moonSuperGraph V m).induce (S : Set (V ⊕ Fin m))).edgeFinset =
      2 * #(S.preimage Sum.inl Sum.inl_injective.injOn) *
          #(S.preimage Sum.inr Sum.inr_injective.injOn) +
        #(S.preimage Sum.inr Sum.inr_injective.injOn) *
          (#(S.preimage Sum.inr Sum.inr_injective.injOn) - 1) := by
  classical
  let A : Finset V := S.preimage Sum.inl Sum.inl_injective.injOn
  let B : Finset (Fin m) := S.preimage Sum.inr Sum.inr_injective.injOn
  have hS_eq :
      S = A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z; cases z <;> simp [A, B]
  have hdisj := disjoint_map_inl_map_inr A B
  have hdeg : ∀ y : S,
      ((moonSuperGraph V m).induce (S : Set (V ⊕ Fin m))).degree y =
        match y.val with
        | .inl _ => #B
        | .inr _ => #A + (#B - 1) := by
    intro ⟨y, hy⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hcard_bij :
        #(((moonSuperGraph V m).induce (S : Set (V ⊕ Fin m))).neighborFinset ⟨y, hy⟩) =
          #{z ∈ S | (moonSuperGraph V m).Adj y z} := by
      refine Finset.card_bij (fun z _ ↦ z.val)
        (fun z hz ↦ by
          simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp z.property, hz⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun z hz ↦ by
          obtain ⟨hzS, hadj⟩ := Finset.mem_filter.mp hz
          refine ⟨⟨z, Finset.mem_coe.mpr hzS⟩, ?_, rfl⟩
          simpa [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] using hadj)
    have hfilt :
        #{z ∈ S | (moonSuperGraph V m).Adj y z} =
          #{z ∈ A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩ |
            (moonSuperGraph V m).Adj y z} := by
      rw [hS_eq]
    rw [hcard_bij, hfilt]
    have hc := card_filter_moonSuperGraph (V := V) m A B y
    cases y with
    | inl u => exact hc
    | inr j =>
      have hjB : j ∈ B := by simpa [B] using Finset.mem_coe.mp hy
      simpa [hjB] using hc
  have hsum :=
    ((moonSuperGraph V m).induce (S : Set (V ⊕ Fin m))).sum_degrees_eq_twice_card_edges
  have hsum_deg :
      ∑ y : (S : Set (V ⊕ Fin m)),
          ((moonSuperGraph V m).induce (S : Set (V ⊕ Fin m))).degree y =
        ∑ y ∈ S, (match y with | .inl _ => #B | .inr _ => #A + (#B - 1)) := by
    have hattach :
        (∑ y : (S : Set (V ⊕ Fin m)),
            ((moonSuperGraph V m).induce (S : Set (V ⊕ Fin m))).degree y) =
          ∑ y ∈ S.attach, ((moonSuperGraph V m).induce (S : Set (V ⊕ Fin m))).degree y := by
      convert Finset.sum_coe_sort_eq_attach S
        (fun y : S ↦ ((moonSuperGraph V m).induce (S : Set (V ⊕ Fin m))).degree y)
    rw [hattach]
    calc
      ∑ y ∈ S.attach, ((moonSuperGraph V m).induce (S : Set (V ⊕ Fin m))).degree y =
          ∑ y ∈ S.attach, match y.val with | .inl _ => #B | .inr _ => #A + (#B - 1) :=
        Finset.sum_congr rfl fun y _ ↦ hdeg y
      _ = ∑ y ∈ S, match y with | .inl _ => #B | .inr _ => #A + (#B - 1) :=
        Finset.sum_attach S (fun y ↦ match y with | .inl _ => #B | .inr _ => #A + (#B - 1))
  have hsum_val :
      (∑ y ∈ S, match y with | .inl _ => #B | .inr _ => #A + (#B - 1)) =
        2 * #A * #B + #B * (#B - 1) := by
    have hLhs :
        (∑ y ∈ S, match y with | .inl _ => #B | .inr _ => #A + (#B - 1)) =
          ∑ y ∈ A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩,
            match y with | .inl _ => #B | .inr _ => #A + (#B - 1) :=
      Finset.sum_congr hS_eq fun _ _ ↦ rfl
    rw [hLhs, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Finset.sum_const, smul_eq_mul]
    ring
  exact (hsum.symm.trans hsum_deg).trans hsum_val

/-- **Moon's theorem (arbitrary odd-extension order)**: any finite nonempty tournament `H` of
order `p` with `H.irregularity ≤ m` and `Odd (p + m)` embeds as an induced subtournament on the
left summand `V` of a regular tournament `T` on `V ⊕ Fin m` of order `p + m`. -/
theorem IsTournament.exists_regular_super_tournament_on_sum {V : Type*} [Fintype V] [Nonempty V]
    {H : Digraph V} (hH : H.IsTournament) {m : ℕ} (hm : H.irregularity ≤ m)
    (hodd : Odd (Fintype.card V + m)) :
    ∃ T : Digraph (V ⊕ Fin m),
      T.IsRegularTournament ∧ ∀ u v : V, T.Adj (.inl u) (.inl v) ↔ H.Adj u v := by
  classical
  obtain ⟨n, hn⟩ := hodd
  let p : ℕ := Fintype.card V
  have hp_pos : 1 ≤ p := Fintype.card_pos
  have hdeg_bounds : ∀ u : V, n ≤ H.outDegree u + m ∧ H.outDegree u ≤ n := by
    intro u
    obtain ⟨hl, hu⟩ := (hH.irregularity_le_iff_two_mul_outDegree.mp hm) u
    change Fintype.card V - 1 ≤ 2 * H.outDegree u + m at hl
    change 2 * H.outDegree u ≤ Fintype.card V - 1 + m at hu
    omega
  let a : V → ℕ := fun u ↦ n - H.outDegree u
  have ha_le : ∀ u : V, a u ≤ m := fun u ↦ by
    have h1 := (hdeg_bounds u).1
    have h2 := (hdeg_bounds u).2
    dsimp [a]; omega
  have hsum_H : 2 * ∑ u : V, H.outDegree u = p * (p - 1) := by
    rw [sum_outDegree_eq_arcCount, hH.arcCount_eq_choose_two, Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd
  have hsum_a : 2 * ∑ u : V, a u = m * p := by
    have hsum_split : ∑ u : V, a u + ∑ u : V, H.outDegree u = p * n := by
      calc
        ∑ u : V, (n - H.outDegree u) + ∑ u : V, H.outDegree u
            = ∑ u : V, ((n - H.outDegree u) + H.outDegree u) := Finset.sum_add_distrib.symm
        _ = ∑ _u : V, n := Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hdeg_bounds u).2
        _ = p * n := by simp [p, Finset.sum_const]
    have hp_sub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have h_z : (2 * ∑ u : V, a u : ℤ) = (m * p : ℤ) := by
      have hn_z : (p : ℤ) + m = 2 * n + 1 := by exact_mod_cast hn
      have hsp_z : (∑ u : V, a u : ℤ) + (∑ u : V, H.outDegree u : ℤ) = p * n := by
        exact_mod_cast hsum_split
      have hH_z : 2 * (∑ u : V, H.outDegree u : ℤ) = p * ((p : ℤ) - 1) := by
        calc
          2 * (∑ u : V, H.outDegree u : ℤ) = ((p * (p - 1) : ℕ) : ℤ) := by exact_mod_cast hsum_H
          _ = p * ((p - 1 : ℕ) : ℤ) := by push_cast; rfl
          _ = p * ((p : ℤ) - 1) := by rw [hp_sub]
      push_cast
      nlinarith
    exact_mod_cast h_z
  let d : (V ⊕ Fin m) → ℕ := fun x ↦ match x with
    | .inl u => a u
    | .inr _ => n
  have hsum_d_eq : ∑ x : V ⊕ Fin m, d x = #(moonSuperGraph V m).edgeFinset := by
    have h1 : 2 * ∑ x : V ⊕ Fin m, d x = 2 * p * m + m * (m - 1) := by
      rw [Fintype.sum_sum_type]
      have hR : ∑ _j : Fin m, n = m * n := by simp [Finset.sum_const]
      change 2 * (∑ u : V, a u + ∑ _j : Fin m, n) = _
      rw [hR, Nat.mul_add, hsum_a]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hm_sub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
        have h_z : (m : ℤ) * p + 2 * (m * n) = 2 * p * m + m * ((m - 1 : ℕ) : ℤ) := by
          have hn_z : (p : ℤ) + m = 2 * n + 1 := by exact_mod_cast hn
          rw [hm_sub]; nlinarith
        exact_mod_cast h_z
    have h2 : 2 * #(moonSuperGraph V m).edgeFinset = 2 * p * m + m * (m - 1) :=
      two_mul_edgeFinset_moonSuperGraph (V := V) m
    omega
  have hsub_d :
      ∀ S : Finset (V ⊕ Fin m),
        #((moonSuperGraph V m).induce (S : Set (V ⊕ Fin m))).edgeFinset ≤ ∑ x ∈ S, d x := by
    intro S
    let A : Finset V := S.preimage Sum.inl Sum.inl_injective.injOn
    let B : Finset (Fin m) := S.preimage Sum.inr Sum.inr_injective.injOn
    have hS_eq :
        S = A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext z; cases z <;> simp [A, B]
    have hdisj := disjoint_map_inl_map_inr A B
    have hsumS : ∑ x ∈ S, d x = ∑ u ∈ A, a u + #B * n := by
      rw [hS_eq, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
      simp [d, Finset.sum_const]
    have hedgeS := two_mul_induce_edgeFinset_moonSuperGraph m S
    change 2 * #((moonSuperGraph V m).induce (S : Set (V ⊕ Fin m))).edgeFinset =
      2 * #A * #B + #B * (#B - 1) at hedgeS
    have hr_le : #A ≤ p := Finset.card_le_univ A
    have hs_le : #B ≤ m := (Finset.card_le_univ B).trans_eq (Fintype.card_fin m)
    have hn_p : p + m = 2 * n + 1 := hn
    suffices h2 : 2 * #A * #B + #B * (#B - 1) ≤ 2 * ∑ u ∈ A, a u + 2 * (#B * n) by omega
    by_cases hB0 : #B = 0
    · simp [hB0]
    have hB_pos : 1 ≤ #B := Nat.pos_of_ne_zero hB0
    by_cases hcase : 2 * #A + #B ≤ p + m
    · have hquad : 2 * #A * #B + #B * (#B - 1) ≤ 2 * (#B * n) := by
        calc
          2 * #A * #B + #B * (#B - 1) = #B * (2 * #A + (#B - 1)) := by ring
          _ ≤ #B * (2 * n) := Nat.mul_le_mul_left #B (by omega)
          _ = 2 * (#B * n) := by ring
      omega
    · have ha_compl : ∑ u ∈ Aᶜ, a u ≤ (p - #A) * m := by
        calc
          ∑ u ∈ Aᶜ, a u ≤ ∑ _u ∈ Aᶜ, m := Finset.sum_le_sum fun u _ ↦ ha_le u
          _ = #Aᶜ * m := by simp [Finset.sum_const]
          _ = (p - #A) * m := by rw [Finset.card_compl]
      have hsplit_a : ∑ u ∈ A, a u + ∑ u ∈ Aᶜ, a u = ∑ u : V, a u :=
        Finset.sum_add_sum_compl A a
      have h2sumA : m * p ≤ 2 * ∑ u ∈ A, a u + 2 * ((p - #A) * m) := by omega
      have hz :
          ((2 * #A * #B + #B * (#B - 1) : ℕ) : ℤ) ≤
            ((2 * ∑ u ∈ A, a u + 2 * (#B * n) : ℕ) : ℤ) := by
        have hB_sub : ((#B - 1 : ℕ) : ℤ) = (#B : ℤ) - 1 := by omega
        have hA_sub : ((p - #A : ℕ) : ℤ) = (p : ℤ) - #A := by omega
        have hn_z : (p : ℤ) + m = 2 * n + 1 := by exact_mod_cast hn_p
        have hsumA_z :
            ((m * p : ℕ) : ℤ) ≤ ((2 * ∑ u ∈ A, a u + 2 * ((p - #A) * m) : ℕ) : ℤ) :=
          Int.ofNat_le.mpr h2sumA
        push_cast at hsumA_z ⊢
        rw [hA_sub] at hsumA_z
        rw [hB_sub]
        have h2Bn : 2 * ((#B : ℤ) * n) = (#B : ℤ) * (p + m - 1) := by nlinarith
        have hdiff_nonneg : 0 ≤ ((m : ℤ) - #B) * (2 * (#A : ℤ) + #B - p) :=
          mul_nonneg (by omega) (by omega)
        nlinarith
      exact_mod_cast hz
  obtain ⟨D₀, hD₀_ori, hD₀_deg⟩ :=
    (moonSuperGraph V m).exists_isOrientationOf_outDegree_eq_iff d |>.mpr ⟨hsum_d_eq, hsub_d⟩
  let T : Digraph (V ⊕ Fin m) := {
    Adj := fun x y ↦ match x, y with
      | .inl u, .inl v => H.Adj u v
      | _, _ => D₀.Adj x y }
  have hT_inl : ∀ u v : V, T.Adj (.inl u) (.inl v) ↔ H.Adj u v := fun _ _ ↦ .rfl
  have hT_tour : T.IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      cases x with
      | inl u => exact hH.isLoopless.not_adj_self u hx
      | inr j => exact hD₀_ori.isLoopless.not_adj_self (.inr j) hx
    · intro x y hne
      cases x with
      | inl u =>
        cases y with
        | inl v => exact hH.adj_iff_not_adj (fun h ↦ hne (congrArg Sum.inl h))
        | inr j =>
          have hadj : (moonSuperGraph V m).Adj (.inl u) (.inr j) := trivial
          exact ⟨hD₀_ori.isOriented.not_adj_symm,
            fun hn ↦ (hD₀_ori.adj_or_adj_of_adj hadj).resolve_right hn⟩
      | inr j =>
        cases y with
        | inl v =>
          have hadj : (moonSuperGraph V m).Adj (.inr j) (.inl v) := trivial
          exact ⟨hD₀_ori.isOriented.not_adj_symm,
            fun hn ↦ (hD₀_ori.adj_or_adj_of_adj hadj).resolve_right hn⟩
        | inr j' =>
          have hjj' : j ≠ j' := fun h ↦ hne (congrArg Sum.inr h)
          have hadj : (moonSuperGraph V m).Adj (.inr j) (.inr j') := hjj'
          exact ⟨hD₀_ori.isOriented.not_adj_symm,
            fun hn ↦ (hD₀_ori.adj_or_adj_of_adj hadj).resolve_right hn⟩
  have hT_out : ∀ x : V ⊕ Fin m, T.outDegree x = n := by
    intro x
    rw [outDegree_eq_card_filter]
    have hD₀_no_inl : ∀ u v : V, ¬ D₀.Adj (.inl u) (.inl v) := fun u v h ↦
      hD₀_ori.adj_of_adj h
    cases x with
    | inl u =>
      have hfil : univ.filter (T.Adj (.inl u)) =
          ((univ : Finset V).filter (H.Adj u)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (univ.filter (D₀.Adj (.inl u))) := by
        ext z; cases z with
        | inl v =>
          simp only [mem_filter, mem_univ, true_and, mem_union, mem_map,
            Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right]
          exact ⟨fun h ↦ .inl h, fun h ↦ h.elim id fun h' ↦ (hD₀_no_inl u v h').elim⟩
        | inr j =>
          simp only [mem_filter, mem_univ, true_and, mem_union, mem_map,
            Function.Embedding.coeFn_mk]
          exact ⟨fun h ↦ .inr h, fun h ↦ h.elim (fun ⟨_, _, hc⟩ ↦ nomatch hc) id⟩
      have hd_disj :
          Disjoint (((univ : Finset V).filter (H.Adj u)).map ⟨Sum.inl, Sum.inl_injective⟩)
            (univ.filter (D₀.Adj (.inl u))) := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        rcases Finset.mem_map.mp hz1 with ⟨v, _, rfl⟩
        exact hD₀_no_inl u v (mem_filter.mp hz2).2
      rw [hfil, Finset.card_union_of_disjoint hd_disj, Finset.card_map,
        ← H.outDegree_eq_card_filter u, ← D₀.outDegree_eq_card_filter (.inl u), hD₀_deg (.inl u)]
      exact Nat.add_sub_cancel' (hdeg_bounds u).2
    | inr j =>
      have hsame : univ.filter (T.Adj (.inr j)) = univ.filter (D₀.Adj (.inr j)) := by
        ext z; cases z <;> simp [T]
      rw [hsame, ← D₀.outDegree_eq_card_filter (.inr j), hD₀_deg (.inr j)]
  have hT_reg : T.IsRegularTournament := by
    refine ⟨hT_tour, fun x ↦ ?_⟩
    have hsum := hT_tour.outDegree_add_inDegree x
    have hc : Fintype.card (V ⊕ Fin m) = 2 * n + 1 := by simp [hn]
    have ho := hT_out x
    omega
  exact ⟨T, hT_reg, hT_inl⟩

/-- **Moon's theorem**: any finite nonempty tournament `H` embeds as an induced subtournament
of a regular tournament of order `Fintype.card V + H.irregularity`. -/
theorem IsTournament.exists_regular_super_tournament {V : Type*} [Fintype V] [Nonempty V]
    {H : Digraph V} (hH : H.IsTournament) :
    ∃ T : Digraph (V ⊕ Fin H.irregularity),
      T.IsRegularTournament ∧ ∀ u v : V, T.Adj (.inl u) (.inl v) ↔ H.Adj u v :=
  hH.exists_regular_super_tournament_on_sum le_rfl hH.odd_card_add_irregularity

end MoonsTheorem

/-! ### Section 4: Canonical Regular, Almost Regular, and Parity Obstruction Witnesses -/

section RegularityWitnesses

/-- Positive witness: `cycTournamentFinThree` is a regular tournament on `Fin 3`
(`irregularity = 0`). -/
theorem isRegularTournament_cycTournamentFinThree :
    cycTournamentFinThree.IsRegularTournament := by
  refine ⟨isTournament_cycTournamentFinThree, fun v ↦ ?_⟩
  rw [outDegree_eq_card_filter, inDegree_eq_card_filter]
  fin_cases v <;> decide

/-- Explicit almost regular tournament on `Fin 4`: directed `4`-cycle `0 → 1 → 2 → 3 → 0`
together with chords `0 → 2` and `1 → 3`. -/
def almostRegularFinFour : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
    (u = 2 ∧ v = 3) ∨
    (u = 3 ∧ v = 0)

/-- Definitional unfolding of `Digraph.almostRegularFinFour`. -/
lemma almostRegularFinFour_def :
    almostRegularFinFour =
      ⟨fun u v : Fin 4 ↦
        (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)⟩ := rfl

/-- Adjacency characterization for `Digraph.almostRegularFinFour`. -/
@[simp, grind =] theorem almostRegularFinFour_adj (u v : Fin 4) :
    almostRegularFinFour.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) := .rfl

/-- Decidable adjacency instance for `Digraph.almostRegularFinFour`. -/
instance instDecidableRelAlmostRegularFinFourAdj : DecidableRel almostRegularFinFour.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)))

/-- Positive witness: `almostRegularFinFour` is an almost regular tournament
(`irregularity = 1`). -/
theorem isAlmostRegularTournament_almostRegularFinFour :
    almostRegularFinFour.IsAlmostRegularTournament := by
  have hT : almostRegularFinFour.IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
    refine ⟨by decide, fun u v hne ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> first | exact absurd rfl hne | decide
  have hirr_le : almostRegularFinFour.irregularity ≤ 1 := by
    rw [irregularity_le_iff]
    intro v
    rw [outDegree_eq_card_filter, inDegree_eq_card_filter]
    fin_cases v <;> decide
  have hirr_ge : 1 ≤ almostRegularFinFour.irregularity := by
    have h := almostRegularFinFour.natAbs_outDegree_sub_inDegree_le_irregularity 0
    have ho : almostRegularFinFour.outDegree 0 = 2 := by rw [outDegree_eq_card_filter]; decide
    have hi : almostRegularFinFour.inDegree 0 = 1 := by rw [inDegree_eq_card_filter]; decide
    rw [ho, hi] at h
    exact h
  exact ⟨hT, Nat.le_antisymm hirr_le hirr_ge⟩

/-- Parity obstruction: no regular tournament exists on `Fin 2`. -/
theorem not_exists_regular_tournament_fin_two :
    ¬ ∃ D : Digraph (Fin 2), D.IsRegularTournament := by
  rintro ⟨D, hreg⟩
  have hodd : Odd (Fintype.card (Fin 2)) := hreg.odd_card
  rw [Fintype.card_fin] at hodd
  exact (by decide : ¬ Odd 2) hodd

end RegularityWitnesses

end Digraph

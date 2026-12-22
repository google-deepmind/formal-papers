module

public import PaperLib.Combinatorics.DoubleSchubert.FinitaryPerm
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Sym.Sym2

/-!
# Pipe Dreams (RC-Graphs), Wiring Semantics, Reading Words, and Reducedness

This module develops the combinatorial model of pipe dreams (RC-graphs, following
Bergeron–Billey 1993 and Knutson–Miller 2005) for finite symmetric groups $S_n \le S_\infty$.
A pipe dream of size $n$ is a finite set of crossings $(r, c)$ strictly above the anti-diagonal
$r + c = n - 1$, interpreted as a planar wiring diagram whose wires enter from the left of rows
$0, \dots, n - 1$, travel right and up through crosses and bumping elbows, and exit at the top
of columns $0, \dots, n - 1$.

## Main declarations

- `PipeDream`, `PipeDream.equivUpperFinset`, `instDecidableEqPipeDream`, `instFintypePipeDream`,
  `PipeDream.empty`, `PipeDream.full`, `PipeDream.colSum`, `PipeDream.rowWeight`,
  `PipeDream.weight`, `PipeDream.weight_eq_prod_X`.
- `PipeDream.wireExit`, `PipeDream.topWire`, `PipeDream.rightWire`, `PipeDream.leftWire`,
  `PipeDream.botWire`, `PipeDream.wirePermFin`, `PipeDream.wirePerm`, `PipeDream.IsReduced`.
- `PipeDream.rowWord`, `PipeDream.readingWord`, `PipeDream.length_readingWord`,
  `PipeDream.wirePerm_eq_wordProd_readingWord`, `PipeDream.leftWire_ne_botWire_of_mem`,
  `PipeDream.mem_inversionFinset_wirePerm_iff_odd`,
  `PipeDream.isReduced_iff_card_eq_coxeterLength`, `PipeDream.isReduced_iff_length_readingWord`,
  `reducedPipeDreams`.

## References

* Dora Woodruff, *Single-SEM Schubert Polynomials*, arXiv:2503.03903 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.DoubleSchubert

section PipeDreamCarrier

/-- A pipe dream (RC-graph) of size $n$: a subset of crossings $(r, c) \in \{0, \dots, n - 1\}^2$
strictly above the anti-diagonal ($r + c + 1 < n$). -/
@[ext]
structure PipeDream (n : ℕ) where
  /-- The finite set of crossing boxes `(r, c)`. -/
  crossings : Finset (Fin n × Fin n)
  /-- Every crossing lies strictly above the anti-diagonal `r + c = n - 1`. -/
  mem_upper : ∀ p ∈ crossings, p.1.val + p.2.val + 1 < n

/-- Decidable equality on pipe dreams via their crossing sets. -/
instance instDecidableEqPipeDream (n : ℕ) : DecidableEq (PipeDream n) :=
  fun D₁ D₂ ↦ decidable_of_iff (D₁.crossings = D₂.crossings) PipeDream.ext_iff.symm

namespace PipeDream

/-- Equivalence between `PipeDream n` and subsets of the strict upper triangle. -/
def equivUpperFinset (n : ℕ) :
    PipeDream n ≃ {S : Finset (Fin n × Fin n) // ∀ p ∈ S, p.1.val + p.2.val + 1 < n} where
  toFun D := ⟨D.crossings, D.mem_upper⟩
  invFun S := ⟨S.val, S.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivUpperFinset_apply_val {n : ℕ} (D : PipeDream n) :
    (equivUpperFinset n D).val = D.crossings := rfl

@[simp, grind =] theorem equivUpperFinset_symm_apply_crossings {n : ℕ}
    (S : {S : Finset (Fin n × Fin n) // ∀ p ∈ S, p.1.val + p.2.val + 1 < n}) :
    ((equivUpperFinset n).symm S).crossings = S.val := rfl

/-- Finiteness of `PipeDream n`. -/
instance instFintypePipeDream (n : ℕ) : Fintype (PipeDream n) :=
  Fintype.ofEquiv _ (equivUpperFinset n).symm

/-- The empty pipe dream of size $n$ with no crossings. -/
def empty (n : ℕ) : PipeDream n where
  crossings := ∅
  mem_upper _ h := (Finset.notMem_empty _ h).elim

@[simp, grind =] theorem crossings_empty (n : ℕ) : (empty n).crossings = ∅ := rfl

/-- The full pipe dream of size $n$ with crossings at every box strictly above the anti-diagonal. -/
def full (n : ℕ) : PipeDream n where
  crossings := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.val + p.2.val + 1 < n
  mem_upper _ hp := (Finset.mem_filter.mp hp).2

@[simp, grind =] theorem mem_crossings_full {n : ℕ} {p : Fin n × Fin n} :
    p ∈ (full n).crossings ↔ p.1.val + p.2.val + 1 < n := by simp [full]

/-- The sum of column indices over all crossings of a pipe dream. -/
def colSum {n : ℕ} (D : PipeDream n) : ℕ := ∑ p ∈ D.crossings, p.2.val

theorem colSum_def {n : ℕ} (D : PipeDream n) : D.colSum = ∑ p ∈ D.crossings, p.2.val := rfl

@[simp] theorem colSum_empty (n : ℕ) : (empty n).colSum = 0 := rfl

/-- The row-weight vector $\mathrm{wt}_{\mathrm{row}}(D) : \mathbb{N}_0 \to_0 \mathbb{N}_0$
counting crossings of `D` in each row. -/
def rowWeight {n : ℕ} (D : PipeDream n) : ℕ →₀ ℕ where
  support := D.crossings.image fun p ↦ p.1.val
  toFun i := (D.crossings.filter fun p ↦ p.1.val = i).card
  mem_support_toFun i := by
    simp only [Finset.mem_image, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    push Not; rfl

theorem rowWeight_apply {n : ℕ} (D : PipeDream n) (i : ℕ) :
    D.rowWeight i = (D.crossings.filter fun p ↦ p.1.val = i).card := rfl

@[simp] theorem rowWeight_empty (n : ℕ) : (empty n).rowWeight = 0 := by
  ext i; simp [rowWeight_apply]

/-- The row weight vanishes on rows $i \ge n$. -/
theorem rowWeight_eq_zero_of_le {n i : ℕ} (D : PipeDream n) (hi : n ≤ i) : D.rowWeight i = 0 := by
  rw [rowWeight_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _; have := p.1.isLt; omega

/-- The sum of row weights over the support equals the number of crossings. -/
theorem sum_rowWeight_eq_card {n : ℕ} (D : PipeDream n) :
    D.rowWeight.sum (fun _ c ↦ c) = D.crossings.card := by
  rw [Finsupp.sum, Finset.card_eq_sum_card_fiberwise
    (f := fun p : Fin n × Fin n ↦ p.1.val) (t := D.rowWeight.support)
    fun p hp ↦ Finset.mem_image.mpr ⟨p, hp, rfl⟩]; rfl

/-- The sum of row weights over $\{0, \dots, n - 1\}$ equals the number of crossings. -/
theorem sum_range_rowWeight_eq_card {n : ℕ} (D : PipeDream n) :
    ∑ i ∈ Finset.range n, D.rowWeight i = D.crossings.card := by
  rw [← sum_rowWeight_eq_card D, Finsupp.sum_of_support_subset _ ?_ _ (fun _ _ ↦ rfl)]
  intro i hi; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hi; exact Finset.mem_range.mpr p.1.isLt

/-- The row-weight vector equals the sum of unit basis vectors over all crossings. -/
theorem rowWeight_eq_sum_single {n : ℕ} (D : PipeDream n) :
    D.rowWeight = ∑ p ∈ D.crossings, Finsupp.single p.1.val 1 := by
  ext i
  rw [rowWeight_apply, show (∑ p ∈ D.crossings, Finsupp.single p.1.val 1) i =
    ∑ p ∈ D.crossings, Finsupp.single p.1.val 1 i from
      map_sum (FunLike.evalAddMonoidHom (ℕ →₀ ℕ) i) _ _]
  simp_rw [Finsupp.single_apply, eq_comm (a := i), Finset.sum_boole, Nat.cast_id]

/-- The monomial weight $\mathrm{wt}(D) = \prod_{(r,c) \in D} x_r \in R[x_0, x_1, \dots]$. -/
noncomputable def weight {n : ℕ} (D : PipeDream n) (R : Type*) [CommSemiring R] :
    MvPolynomial ℕ R := MvPolynomial.monomial D.rowWeight 1

theorem weight_def {n : ℕ} (D : PipeDream n) (R : Type*) [CommSemiring R] :
    D.weight R = MvPolynomial.monomial D.rowWeight 1 := rfl

@[simp] theorem weight_empty (n : ℕ) (R : Type*) [CommSemiring R] :
    (empty n).weight R = 1 := by
  rw [weight_def, rowWeight_empty, MvPolynomial.monomial_zero']; exact map_one _

/-- Product-over-crossings formula for the monomial weight of a pipe dream. -/
theorem weight_eq_prod_X {n : ℕ} (D : PipeDream n) (R : Type*) [CommSemiring R] :
    D.weight R = ∏ p ∈ D.crossings, (MvPolynomial.X p.1.val : MvPolynomial ℕ R) := by
  rw [weight_def, rowWeight_eq_sum_single]
  induction D.crossings using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty, MvPolynomial.monomial_zero']; exact map_one _
  | cons p s hp ih =>
    rw [Finset.sum_cons, Finset.prod_cons, ← ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      one_mul]

end PipeDream

end PipeDreamCarrier

section WiringSemantics

namespace PipeDream

/-- Forward wire-label tracing: `wireExit D r c` returns `(topWire, rightWire)` at box `(r, c)`,
where wires enter from the left boundary of row `r` with label `r`, go straight through crosses,
and bend at elbows (and on the anti-diagonal `r + c = n - 1`). -/
def wireExit {n : ℕ} (D : PipeDream n) (r c : Fin n) : Fin n × Fin n :=
  let leftW : Fin n :=
    if hc : 0 < c.val then (D.wireExit r ⟨c.val - 1, by omega⟩).2 else r
  if hrc : r.val + c.val + 1 < n then
    let botW : Fin n := (D.wireExit ⟨r.val + 1, by omega⟩ c).1
    if (r, c) ∈ D.crossings then (botW, leftW) else (leftW, botW)
  else (leftW, leftW)
termination_by c.val + (n - 1 - r.val)
decreasing_by all_goals omega

/-- The label of the wire exiting the top edge of box `(r, c)`. -/
def topWire {n : ℕ} (D : PipeDream n) (r c : Fin n) : Fin n := (D.wireExit r c).1

/-- The label of the wire exiting the right edge of box `(r, c)` (for `r + c + 1 < n`). -/
def rightWire {n : ℕ} (D : PipeDream n) (r c : Fin n) : Fin n := (D.wireExit r c).2

/-- The label of the wire entering the left edge of box `(r, c)`. -/
def leftWire {n : ℕ} (D : PipeDream n) (r c : Fin n) : Fin n :=
  if hc : 0 < c.val then D.rightWire r ⟨c.val - 1, by omega⟩ else r

/-- The label of the wire entering the bottom edge of box `(r, c)` (for `r + c + 1 < n`). -/
def botWire {n : ℕ} (D : PipeDream n) (r c : Fin n) : Fin n :=
  if hrc : r.val + c.val + 1 < n then D.topWire ⟨r.val + 1, by omega⟩ c else D.leftWire r c

@[simp, grind =] theorem leftWire_zero {n : ℕ} (D : PipeDream n) (r : Fin n) (h0 : 0 < n) :
    D.leftWire r ⟨0, h0⟩ = r := by simp [leftWire]

@[simp, grind =] theorem leftWire_succ {n : ℕ} (D : PipeDream n) (r : Fin n) {c : ℕ}
    (hc : c + 1 < n) : D.leftWire r ⟨c + 1, hc⟩ = D.rightWire r ⟨c, by omega⟩ := by simp [leftWire]

/-- For a box strictly above the anti-diagonal, the bottom incoming wire is the top outgoing wire
of the box directly below it. -/
theorem botWire_of_lt {n : ℕ} (D : PipeDream n) {r c : Fin n} (hrc : r.val + c.val + 1 < n) :
    D.botWire r c = D.topWire ⟨r.val + 1, by omega⟩ c := by simp [botWire, hrc]

private theorem wireExit_eq_cases {n : ℕ} (D : PipeDream n) (r c : Fin n) :
    D.wireExit r c =
      if r.val + c.val + 1 < n then
        if (r, c) ∈ D.crossings then (D.botWire r c, D.leftWire r c)
        else (D.leftWire r c, D.botWire r c)
      else (D.leftWire r c, D.leftWire r c) := by
  conv_lhs => rw [wireExit]
  dsimp only
  by_cases hc : 0 < c.val <;> split_ifs with hrc hmem <;>
    simp [leftWire, botWire, topWire, rightWire, hc, hrc]

/-- At a crossing box `(r, c)`, the bottom wire passes straight to the top edge. -/
theorem topWire_of_mem {n : ℕ} (D : PipeDream n) {r c : Fin n} (h : (r, c) ∈ D.crossings) :
    D.topWire r c = D.botWire r c := by
  rw [topWire, wireExit_eq_cases, ite_eq_left (D.mem_upper (r, c) h), ite_eq_left h]

/-- At a crossing box `(r, c)`, the left wire passes straight to the right edge. -/
theorem rightWire_of_mem {n : ℕ} (D : PipeDream n) {r c : Fin n} (h : (r, c) ∈ D.crossings) :
    D.rightWire r c = D.leftWire r c := by
  rw [rightWire, wireExit_eq_cases, ite_eq_left (D.mem_upper (r, c) h), ite_eq_left h]

/-- At a non-crossing box `(r, c)` (including on the anti-diagonal), the left wire bends to the
top edge. -/
theorem topWire_of_notMem {n : ℕ} (D : PipeDream n) {r c : Fin n} (h : (r, c) ∉ D.crossings) :
    D.topWire r c = D.leftWire r c := by
  rw [topWire, wireExit_eq_cases]; split_ifs <;> simp_all

/-- At an elbow box `(r, c)` strictly above the anti-diagonal, the bottom wire bends to the right
edge. -/
theorem rightWire_of_notMem {n : ℕ} (D : PipeDream n) {r c : Fin n}
    (hrc : r.val + c.val + 1 < n) (h : (r, c) ∉ D.crossings) :
    D.rightWire r c = D.botWire r c := by
  rw [rightWire, wireExit_eq_cases, ite_eq_left hrc, ite_eq_right h]

end PipeDream

end WiringSemantics

section ReadingWordAndSeam

namespace PipeDream

/-- The reading-word fragment of row `r`, scanning columns `n - 2 - r` down to `0` and emitting
`r + c` at each crossing `(r, c)`. -/
def rowWord {n : ℕ} (D : PipeDream n) (r : ℕ) : List ℕ :=
  ((List.range (n - 1 - r)).reverse).filterMap fun c ↦
    if h : r < n ∧ c < n then
      if (⟨r, h.1⟩, ⟨c, h.2⟩) ∈ D.crossings then some (r + c) else none
    else none

/-- Definitional unfolding of `PipeDream.rowWord`. -/
lemma rowWord_def {n : ℕ} (D : PipeDream n) (r : ℕ) :
    D.rowWord r = ((List.range (n - 1 - r)).reverse).filterMap fun c ↦
      if h : r < n ∧ c < n then
        if (⟨r, h.1⟩, ⟨c, h.2⟩) ∈ D.crossings then some (r + c) else none
      else none := rfl

/-- The reading word of a pipe dream `D`, scanning rows top-to-bottom (`0, ..., n - 1`) and
columns right-to-left within each row, emitting `r + c` at each crossing `(r, c)`. -/
def readingWord {n : ℕ} (D : PipeDream n) : List ℕ := (List.range n).flatMap D.rowWord

/-- Definitional unfolding of `PipeDream.readingWord`. -/
lemma readingWord_def {n : ℕ} (D : PipeDream n) :
    D.readingWord = (List.range n).flatMap D.rowWord := rfl

@[simp] theorem readingWord_empty (n : ℕ) : (empty n).readingWord = [] := by
  simp [readingWord, rowWord]

/-- Every letter in `D.readingWord` satisfies `k + 1 < n`. -/
theorem mem_readingWord_lt {n : ℕ} (D : PipeDream n) {k : ℕ} (hk : k ∈ D.readingWord) :
    k + 1 < n := by
  rw [readingWord, List.mem_flatMap] at hk; obtain ⟨r, _, hkr⟩ := hk
  rw [rowWord, List.mem_filterMap] at hkr; obtain ⟨c, hc, hval⟩ := hkr
  rw [List.mem_reverse, List.mem_range] at hc
  by_cases h1 : r < n ∧ c < n
  · rw [dite_eq_left h1] at hval
    by_cases h2 : (⟨r, h1.1⟩, ⟨c, h1.2⟩) ∈ D.crossings
    · rw [ite_eq_left h2] at hval; simp only [Option.some.injEq] at hval; omega
    · rw [ite_eq_right h2] at hval; simp at hval
  · rw [dite_eq_right h1] at hval; simp at hval

/-- The length of `D.rowWord r` equals the row weight `D.rowWeight r`. -/
theorem length_rowWord {n : ℕ} (D : PipeDream n) (r : ℕ) :
    (D.rowWord r).length = D.rowWeight r := by
  by_cases hr : r < n
  · rw [rowWord, List.filterMap_reverse, List.length_reverse, rowWeight_apply]
    have hfilt : ∀ m ≤ n - 1 - r,
        ((List.range m).filterMap fun c ↦
          if h : r < n ∧ c < n then
            if (⟨r, h.1⟩, ⟨c, h.2⟩) ∈ D.crossings then some (r + c) else none
          else none).length =
          (D.crossings.filter fun p ↦ p.1.val = r ∧ p.2.val < m).card := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.filterMap_append, List.length_append, ih (by omega),
          List.filterMap_cons, List.filterMap_nil, dite_eq_left ⟨hr, by omega⟩]
        split_ifs with hmem
        · rw [List.length_singleton,
            show (D.crossings.filter fun p ↦ p.1.val = r ∧ p.2.val < m + 1) =
              insert (⟨r, hr⟩, ⟨m, by omega⟩)
                (D.crossings.filter fun p ↦ p.1.val = r ∧ p.2.val < m) by
              ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_insert, Prod.mk.injEq,
                Fin.ext_iff]
              exact ⟨fun ⟨hp, ha, hb⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hb).elim
                (fun h ↦ Or.inr ⟨hp, ha, h⟩) (fun h ↦ Or.inl ⟨ha, h⟩),
                fun h ↦ h.elim (fun ⟨ha, hb⟩ ↦ ⟨by rwa [show (a, b) = (⟨r, hr⟩, ⟨m, by omega⟩) from
                  Prod.ext (Fin.ext ha) (Fin.ext hb)], ha, by omega⟩)
                  fun ⟨hp, ha, hb⟩ ↦ ⟨hp, ha, Nat.lt_succ_of_lt hb⟩⟩,
            Finset.card_insert_of_notMem (by simp)]
        · rw [List.length_nil, add_zero]; congr 1; ext ⟨a, b⟩; simp only [Finset.mem_filter]
          refine ⟨fun ⟨hp, ha, hb⟩ ↦ ⟨hp, ha, Nat.lt_succ_of_lt hb⟩,
            fun ⟨hp, ha, hb⟩ ↦ ⟨hp, ha, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) fun he ↦
              hmem (by rwa [show (⟨r, hr⟩, ⟨m, by omega⟩) = (a, b) from
                Prod.ext (Fin.ext ha.symm) (Fin.ext he.symm)])⟩⟩
    rw [hfilt (n - 1 - r) le_rfl]; congr 1; ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp, ha, _⟩ ↦ ⟨hp, ha⟩, fun ⟨hp, ha⟩ ↦ ⟨hp, ha, by have := D.mem_upper p hp; omega⟩⟩
  · rw [rowWord, show n - 1 - r = 0 by omega, List.range_zero, List.reverse_nil,
      List.filterMap_nil, List.length_nil, rowWeight_eq_zero_of_le D (Nat.le_of_not_lt hr)]

/-- The length of the reading word equals the number of crossings. -/
theorem length_readingWord {n : ℕ} (D : PipeDream n) : D.readingWord.length = D.crossings.card := by
  rw [readingWord, List.length_flatMap, ← sum_range_rowWeight_eq_card D]
  have hsum : ∀ m : ℕ, ((List.range m).map fun r ↦ (D.rowWord r).length).sum =
      ∑ i ∈ Finset.range m, D.rowWeight i := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ, ih, length_rowWord]
  exact hsum n

private def seamFun {n : ℕ} (D : PipeDream n) (r c : ℕ) (hrc : r + c < n) (k : Fin n) : Fin n :=
  if h1 : k.val < r then k
  else if h2 : k.val < r + c then D.topWire ⟨r, by omega⟩ ⟨k.val - r, by omega⟩
  else if h3 : k.val = r + c then D.leftWire ⟨r, by omega⟩ ⟨c, by omega⟩
  else D.topWire ⟨r + 1, by omega⟩ ⟨k.val - r - 1, by omega⟩

private theorem seamFun_of_lt {n : ℕ} (D : PipeDream n) {r c : ℕ} (hrc : r + c < n) {k : Fin n}
    (hk : k.val < r) : seamFun D r c hrc k = k := by rw [seamFun, dite_eq_left hk]

private theorem seamFun_of_mid {n : ℕ} (D : PipeDream n) {r c : ℕ} (hrc : r + c < n) {k : Fin n}
    (h1 : r ≤ k.val) (h2 : k.val < r + c) :
    seamFun D r c hrc k = D.topWire ⟨r, by omega⟩ ⟨k.val - r, by omega⟩ := by
  rw [seamFun, dite_eq_right (by omega), dite_eq_left h2]

private theorem seamFun_of_eq {n : ℕ} (D : PipeDream n) {r c : ℕ} (hrc : r + c < n) {k : Fin n}
    (hk : k.val = r + c) : seamFun D r c hrc k = D.leftWire ⟨r, by omega⟩ ⟨c, by omega⟩ := by
  rw [seamFun, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hk]

private theorem seamFun_of_gt {n : ℕ} (D : PipeDream n) {r c : ℕ} (hrc : r + c < n) {k : Fin n}
    (hk : r + c < k.val) :
    seamFun D r c hrc k = D.topWire ⟨r + 1, by omega⟩ ⟨k.val - r - 1, by omega⟩ := by
  rw [seamFun, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

private def revRowPrefix {n : ℕ} (D : PipeDream n) (r c : ℕ) : List ℕ :=
  (List.range c).filterMap fun c' ↦
    if h : r < n ∧ c' < n then
      if (⟨r, h.1⟩, ⟨c', h.2⟩) ∈ D.crossings then some (r + c') else none
    else none

private def revWordUpTo {n : ℕ} (D : PipeDream n) (r c : ℕ) : List ℕ :=
  ((List.Ico (r + 1) n).reverse.flatMap fun r' ↦ (D.rowWord r').reverse) ++ revRowPrefix D r c

private def crossingsBefore {n : ℕ} (D : PipeDream n) (r c : ℕ) : Finset (Fin n × Fin n) :=
  D.crossings.filter fun p ↦ r < p.1.val ∨ (p.1.val = r ∧ p.2.val < c)

private theorem revWordUpTo_succ {n : ℕ} (D : PipeDream n) {r c : ℕ} (hrc : r + c + 1 < n) :
    revWordUpTo D r (c + 1) =
      revWordUpTo D r c ++
        if (⟨r, by omega⟩, ⟨c, by omega⟩) ∈ D.crossings then [r + c] else [] := by
  rw [revWordUpTo, revWordUpTo, revRowPrefix, List.range_succ, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil, dite_eq_left ⟨by omega, by omega⟩, ← List.append_assoc]
  congr 1; split_ifs <;> rfl

private theorem revWordUpTo_row_step {n : ℕ} (D : PipeDream n) {r : ℕ} (hr : r + 1 < n) :
    revWordUpTo D r 0 = revWordUpTo D (r + 1) (n - 1 - (r + 1)) := by
  rw [revWordUpTo, revRowPrefix, List.range_zero, List.filterMap_nil, List.append_nil, revWordUpTo,
    show revRowPrefix D (r + 1) (n - 1 - (r + 1)) = (D.rowWord (r + 1)).reverse by
      rw [revRowPrefix, rowWord, List.filterMap_reverse, List.reverse_reverse],
    List.Ico.eq_cons hr, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

private theorem revWordUpTo_end {n : ℕ} (D : PipeDream n) (hn : 0 < n) :
    revWordUpTo D 0 (n - 1) = D.readingWord.reverse := by
  rw [revWordUpTo,
    show revRowPrefix D 0 (n - 1) = (D.rowWord 0).reverse by
      rw [revRowPrefix, rowWord, show n - 1 - 0 = n - 1 by omega, List.filterMap_reverse,
        List.reverse_reverse],
    readingWord, List.reverse_flatMap, ← List.Ico.zero_bot, List.Ico.eq_cons hn, List.reverse_cons,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl

private theorem crossingsBefore_row_step {n : ℕ} (D : PipeDream n) (r : ℕ) :
    crossingsBefore D r 0 = crossingsBefore D (r + 1) (n - 1 - (r + 1)) := by
  ext p; simp only [crossingsBefore, Finset.mem_filter, Nat.not_lt_zero, and_false, or_false]
  exact ⟨fun ⟨hp, hgt⟩ ↦ ⟨hp, (eq_or_lt_of_le (Nat.add_one_le_of_lt hgt)).elim
    (fun heq ↦ Or.inr ⟨heq.symm, by have := D.mem_upper p hp; omega⟩) Or.inl⟩,
    fun ⟨hp, h⟩ ↦ ⟨hp, by rcases h with h | ⟨h, _⟩ <;> omega⟩⟩

private theorem crossingsBefore_end {n : ℕ} (D : PipeDream n) (hn : 0 < n) :
    crossingsBefore D 0 (n - 1) = D.crossings := by
  ext p; simp only [crossingsBefore, Finset.mem_filter, and_iff_left_iff_imp]
  intro hp; have := D.mem_upper p hp; omega

private theorem seamFun_step {n : ℕ} (D : PipeDream n) {r c : ℕ} (hrc : r + (c + 1) < n)
    (k : Fin n) :
    seamFun D r (c + 1) hrc k =
      seamFun D r c (by omega)
        (if (⟨r, by omega⟩, ⟨c, by omega⟩) ∈ D.crossings then
          Equiv.swap ⟨r + c, by omega⟩ ⟨r + c + 1, by omega⟩ k
        else k) := by
  have hrc0 : r + c < n := by omega
  have hrc1 : r + c + 1 < n := by omega
  by_cases hk1 : k.val < r
  · rw [seamFun_of_lt D hrc hk1]
    split_ifs
    · rw [Equiv.swap_apply_of_ne_of_ne
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        seamFun_of_lt D _ hk1]
    · rw [seamFun_of_lt D _ hk1]
  · by_cases hk2 : k.val < r + c
    · rw [seamFun_of_mid D hrc (by omega) (by omega)]
      split_ifs
      · rw [Equiv.swap_apply_of_ne_of_ne
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
          seamFun_of_mid D _ (by omega) hk2]
      · rw [seamFun_of_mid D _ (by omega) hk2]
    · by_cases hk3 : k.val = r + c
      · rw [seamFun_of_mid D hrc (by omega) (by omega),
          show (⟨k.val - r, by omega⟩ : Fin n) = ⟨c, by omega⟩ from Fin.ext (by dsimp; omega)]
        split_ifs with hmem
        · have hsw : Equiv.swap (⟨r + c, hrc0⟩ : Fin n) ⟨r + c + 1, hrc1⟩ k =
              ⟨r + c + 1, hrc1⟩ := by
            have hk_eq : k = ⟨r + c, hrc0⟩ := Fin.ext hk3
            rw [hk_eq, Equiv.swap_apply_left]
          rw [hsw, seamFun_of_gt D _ (by simp), D.topWire_of_mem hmem, D.botWire_of_lt (by omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
        · rw [seamFun_of_eq D _ hk3, D.topWire_of_notMem hmem]
      · by_cases hk4 : k.val = r + c + 1
        · rw [seamFun_of_eq D hrc (by omega), D.leftWire_succ]
          split_ifs with hmem
          · have hsw : Equiv.swap (⟨r + c, hrc0⟩ : Fin n) ⟨r + c + 1, hrc1⟩ k =
                ⟨r + c, hrc0⟩ := by
              have hk_eq : k = ⟨r + c + 1, hrc1⟩ := Fin.ext hk4
              rw [hk_eq, Equiv.swap_apply_right]
            rw [hsw, seamFun_of_eq D _ (by simp), D.rightWire_of_mem hmem]
          · rw [seamFun_of_gt D _ (by omega), D.rightWire_of_notMem (by omega) hmem,
              D.botWire_of_lt (by omega)]
            congr 1; exact Fin.ext (by dsimp; omega)
        · rw [seamFun_of_gt D hrc (by omega)]
          split_ifs
          · rw [Equiv.swap_apply_of_ne_of_ne
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
              seamFun_of_gt D _ (by omega)]
          · rw [seamFun_of_gt D _ (by omega)]

private theorem seamFun_row_step {n : ℕ} (D : PipeDream n) {r : ℕ} (hr : r + 1 < n) (k : Fin n) :
    seamFun D r 0 (by omega) k = seamFun D (r + 1) (n - 1 - (r + 1)) (by omega) k := by
  by_cases hk1 : k.val < r
  · rw [seamFun_of_lt D _ hk1, seamFun_of_lt D _ (by omega)]
  · by_cases hk2 : k.val = r
    · rw [seamFun_of_eq D _ (by omega), seamFun_of_lt D _ (by omega), D.leftWire_zero]
      exact Fin.ext hk2.symm
    · rw [seamFun_of_gt D _ (by omega)]
      by_cases hlast : k.val < n - 1
      · rw [seamFun_of_mid D _ (by omega) (by omega)]; congr 1
      · have hnot : (⟨r + 1, hr⟩, ⟨n - 1 - (r + 1), by omega⟩) ∉ D.crossings := fun hm ↦ by
          have := D.mem_upper _ hm; dsimp at this; omega
        rw [seamFun_of_eq D _ (by have := k.isLt; omega),
          show (⟨k.val - r - 1, by omega⟩ : Fin n) = ⟨n - 1 - (r + 1), by omega⟩ from
            Fin.ext (by dsimp; have := k.isLt; omega),
          D.topWire_of_notMem hnot]

private theorem simpleReflection_mul_inv_xor (m : ℕ) (τ : SymmInf) {a b : ℕ} (hab : a ≠ b) :
    ((simpleReflection m * τ : SymmInf) : Equiv.Perm ℕ) b <
      ((simpleReflection m * τ : SymmInf) : Equiv.Perm ℕ) a ↔
      Xor ((τ : Equiv.Perm ℕ) b < (τ : Equiv.Perm ℕ) a)
        (((τ : Equiv.Perm ℕ) a = m ∧ (τ : Equiv.Perm ℕ) b = m + 1) ∨
          ((τ : Equiv.Perm ℕ) a = m + 1 ∧ (τ : Equiv.Perm ℕ) b = m)) := by
  have hne : (τ : Equiv.Perm ℕ) a ≠ (τ : Equiv.Perm ℕ) b := (τ : Equiv.Perm ℕ).injective.ne hab
  simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, coe_simpleReflection,
    Equiv.swap_apply_def, Xor]
  split_ifs <;> omega

private theorem seamFun_and_parity {n : ℕ} (D : PipeDream n) (hn : 0 < n) :
    ∀ (r c : ℕ) (hrc : r + c < n),
      (∀ k : Fin n,
        (seamFun D r c hrc k).val = (wordProd (revWordUpTo D r c) : Equiv.Perm ℕ) k.val) ∧
      (∀ u v : Fin n, u < v →
        ((u.val, v.val) ∈ inversionFinset (wordProd (revWordUpTo D r c))⁻¹ ↔
          Odd ((crossingsBefore D r c).filter fun p ↦
            s(D.leftWire p.1 p.2, D.botWire p.1 p.2) = s(u, v)).card)) := by
  intro r c hrc
  obtain ⟨m, hm⟩ : ∃ m, (n - 1 - r) * n + c = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing r c with
  | _ m ih =>
    by_cases hc : c = 0
    · subst hc
      by_cases hlast : r + 1 < n
      · have hm' : (n - 1 - (r + 1)) * n + (n - 1 - (r + 1)) < m := by
          have : (n - 1 - (r + 1) + 1) * n = (n - 1 - r) * n := by congr 1; omega
          rw [← hm, Nat.add_zero, ← this, Nat.succ_mul]; omega
        obtain ⟨hseam, hpar⟩ := ih _ hm' (r + 1) (n - 1 - (r + 1)) (by omega) rfl
        rw [revWordUpTo_row_step D hlast, crossingsBefore_row_step D r]
        exact ⟨fun k ↦ by rw [seamFun_row_step D hlast, hseam k], hpar⟩
      · have hr_eq : r = n - 1 := by omega
        subst hr_eq
        have hword : revWordUpTo D (n - 1) 0 = [] := by
          rw [revWordUpTo, revRowPrefix, List.Ico.eq_empty_iff.mpr (by omega)]; rfl
        have hcb : crossingsBefore D (n - 1) 0 = ∅ := by
          ext p; simp only [crossingsBefore, Finset.mem_filter, Finset.notMem_empty, iff_false,
            not_and]; intro _; have := p.1.isLt; omega
        rw [hword, hcb, wordProd_nil, inv_one]
        refine ⟨fun k ↦ ?_, fun u v huv ↦ by
          simp [mem_inversionFinset_iff, lt_asymm (Fin.lt_def.mp huv)]⟩
        simp only [Subgroup.coe_one, Equiv.Perm.coe_one, id_eq]
        by_cases hk : k.val < n - 1
        · rw [seamFun_of_lt D _ hk]
        · rw [seamFun_of_eq D _ (by have := k.isLt; omega), D.leftWire_zero]
          dsimp; have := k.isLt; omega
    · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      obtain ⟨hseam, hpar⟩ := ih _ (show (n - 1 - r) * n + c' < m by omega) r c' (by omega) rfl
      have hcb_step : crossingsBefore D r (c' + 1) =
          if (⟨r, by omega⟩, ⟨c', by omega⟩) ∈ D.crossings then
            insert (⟨r, by omega⟩, ⟨c', by omega⟩) (crossingsBefore D r c')
          else crossingsBefore D r c' := by
        split_ifs with hmem
        · ext ⟨a, b⟩; simp only [crossingsBefore, Finset.mem_filter, Finset.mem_insert,
            Prod.mk.injEq, Fin.ext_iff]
          exact ⟨fun ⟨hp, h⟩ ↦ h.elim (fun h1 ↦ Or.inr ⟨hp, Or.inl h1⟩)
            fun ⟨h1, h2⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp h2).elim
              (fun h2' ↦ Or.inr ⟨hp, Or.inr ⟨h1, h2'⟩⟩) (fun h2' ↦ Or.inl ⟨h1, h2'⟩),
            fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨by rwa [show (a, b) = (⟨r, by omega⟩, ⟨c', by omega⟩)
              from Prod.ext (Fin.ext h1) (Fin.ext h2)], Or.inr ⟨h1, by omega⟩⟩)
              fun ⟨hp, h⟩ ↦ ⟨hp, h.imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.lt_succ_of_lt h2⟩⟩⟩
        · ext ⟨a, b⟩; simp only [crossingsBefore, Finset.mem_filter]
          refine ⟨fun ⟨hp, h⟩ ↦ ⟨hp, h.imp_right fun ⟨h1, h2⟩ ↦
            ⟨h1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) fun he ↦
              hmem (by rwa [show (⟨r, by omega⟩, ⟨c', by omega⟩) = (a, b) from
                Prod.ext (Fin.ext h1.symm) (Fin.ext he.symm)])⟩⟩,
            fun ⟨hp, h⟩ ↦ ⟨hp, h.imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.lt_succ_of_lt h2⟩⟩⟩
      rw [revWordUpTo_succ D (by omega), hcb_step]
      split_ifs with hmem
      · set σ := wordProd (revWordUpTo D r c')
        have hnot : (⟨r, by omega⟩, ⟨c', by omega⟩) ∉ crossingsBefore D r c' := by
          simp [crossingsBefore]
        have hword_eq : wordProd (revWordUpTo D r c' ++ [r + c']) =
            σ * simpleReflection (r + c') := by rw [wordProd_append, wordProd_singleton]
        refine ⟨fun k ↦ ?_, fun u v huv ↦ ?_⟩
        · rw [seamFun_step D hrc, ite_eq_left hmem, hseam, hword_eq, Subgroup.coe_mul,
            Equiv.Perm.coe_mul, Function.comp_apply, coe_simpleReflection]
          congr 1; simp only [Equiv.swap_apply_def]; split_ifs <;> simp_all [Fin.ext_iff]
        · rw [hword_eq, mul_inv_rev, simpleReflection_inv, mem_inversionFinset_iff,
            and_iff_right (Fin.lt_def.mp huv),
            simpleReflection_mul_inv_xor (r + c') σ⁻¹ (Fin.lt_def.mp huv).ne]
          have hσL : (σ : Equiv.Perm ℕ) (r + c') =
              (D.leftWire ⟨r, by omega⟩ ⟨c', by omega⟩).val := by
            have := hseam ⟨r + c', by omega⟩; rw [seamFun_of_eq D _ rfl] at this; exact this.symm
          have hσB : (σ : Equiv.Perm ℕ) (r + c' + 1) =
              (D.botWire ⟨r, by omega⟩ ⟨c', by omega⟩).val := by
            have := hseam ⟨r + c' + 1, by omega⟩
            rw [seamFun_of_gt D _ (by simp)] at this
            rw [D.botWire_of_lt (by omega)]
            simpa [show r + c' + 1 - r - 1 = c' by omega] using this.symm
          have hmatch :
              (((σ⁻¹ : SymmInf) : Equiv.Perm ℕ) u.val = r + c' ∧
                ((σ⁻¹ : SymmInf) : Equiv.Perm ℕ) v.val = r + c' + 1) ∨
              (((σ⁻¹ : SymmInf) : Equiv.Perm ℕ) u.val = r + c' + 1 ∧
                ((σ⁻¹ : SymmInf) : Equiv.Perm ℕ) v.val = r + c') ↔
              s(D.leftWire ⟨r, by omega⟩ ⟨c', by omega⟩, D.botWire ⟨r, by omega⟩ ⟨c', by omega⟩) =
                s(u, v) := by
            rw [Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, ← hσL, ← hσB]
            have hinv : ∀ a b : ℕ, ((σ⁻¹ : SymmInf) : Equiv.Perm ℕ) a = b ↔
                (σ : Equiv.Perm ℕ) b = a := fun a b ↦ by
              rw [Subgroup.coe_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact eq_comm
            simp only [hinv]; tauto
          rw [hmatch, Finset.filter_insert]
          have hpar_uv := hpar u v huv
          rw [mem_inversionFinset_iff, and_iff_right (Fin.lt_def.mp huv)] at hpar_uv
          by_cases heq : s(D.leftWire ⟨r, by omega⟩ ⟨c', by omega⟩,
              D.botWire ⟨r, by omega⟩ ⟨c', by omega⟩) = s(u, v)
          · rw [ite_eq_left heq, Finset.card_insert_of_notMem (by simp [hnot]), Nat.odd_add_one]
            simp only [Xor, heq, not_true_eq_false, and_false, false_or, true_and, hpar_uv]
          · rw [ite_eq_right heq]
            simp only [Xor, heq, not_false_eq_true, and_true, false_and, or_false, hpar_uv]
      · rw [List.append_nil]
        exact ⟨fun k ↦ by rw [seamFun_step D hrc, ite_eq_right hmem, hseam], hpar⟩

private theorem topWire_zero_val {n : ℕ} (D : PipeDream n) (hn : 0 < n) (k : Fin n) :
    (D.topWire ⟨0, hn⟩ k).val = (((wordProd D.readingWord)⁻¹ : SymmInf) : Equiv.Perm ℕ) k.val := by
  have hk := (seamFun_and_parity D hn 0 (n - 1) (by omega)).1 k
  rw [revWordUpTo_end D hn, wordProd_reverse] at hk
  by_cases hlt : k.val < n - 1
  · rw [seamFun_of_mid D _ (Nat.zero_le _) (by omega),
      show (⟨k.val - 0, by omega⟩ : Fin n) = k from Fin.ext rfl] at hk
    exact hk
  · have hnot : (⟨0, hn⟩, k) ∉ D.crossings := fun hm ↦ by
      have := D.mem_upper _ hm; dsimp at this; omega
    rw [seamFun_of_eq D _ (by have := k.isLt; omega)] at hk
    rw [← hk, D.topWire_of_notMem hnot]
    exact congrArg (fun c ↦ (D.leftWire ⟨0, hn⟩ c).val)
      (Fin.ext (by dsimp; have := k.isLt; omega))

/-- The permutation `w(D) ∈ Perm (Fin n)` of a pipe dream `D`, sending each left-boundary wire `i`
to the column `j` where wire `i` exits at the top (`D.topWire 0 (D.wirePermFin i) = i`). -/
def wirePermFin {n : ℕ} (D : PipeDream n) : Equiv.Perm (Fin n) :=
  if hn : 0 < n then
    { toFun := fun i ↦
        ⟨(wordProd D.readingWord : Equiv.Perm ℕ) i.val,
          apply_lt_of_mem_symmSubgroup
            (wordProd_mem_symmSubgroup fun _ hk ↦ D.mem_readingWord_lt hk) i.isLt⟩
      invFun := D.topWire ⟨0, hn⟩
      left_inv := fun i ↦ Fin.ext (by rw [D.topWire_zero_val hn]; simp)
      right_inv := fun j ↦ Fin.ext (by simp [D.topWire_zero_val hn]) }
  else 1

/-- Wire `i` exits at the top of column `D.wirePermFin i`. -/
@[simp] theorem topWire_zero_wirePermFin {n : ℕ} (D : PipeDream n) (hn : 0 < n) (i : Fin n) :
    D.topWire ⟨0, hn⟩ (D.wirePermFin i) = i := by
  rw [wirePermFin, dite_eq_left hn]; exact Fin.ext (by rw [D.topWire_zero_val hn]; simp)

/-- The column where wire `D.topWire 0 j` exits is `j`. -/
@[simp] theorem wirePermFin_topWire_zero {n : ℕ} (D : PipeDream n) (hn : 0 < n) (j : Fin n) :
    D.wirePermFin (D.topWire ⟨0, hn⟩ j) = j := by
  rw [wirePermFin, dite_eq_left hn]; exact Fin.ext (by simp [D.topWire_zero_val hn])

/-- For `n > 0`, the top-row wire labels form a bijection `Fin n → Fin n`. -/
theorem topWire_zero_bijective {n : ℕ} (D : PipeDream n) (hn : 0 < n) :
    Function.Bijective (D.topWire ⟨0, hn⟩) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨D.wirePermFin, D.wirePermFin_topWire_zero hn, D.topWire_zero_wirePermFin hn⟩

/-- The finitary permutation $w(D) \in S_n \le S_\infty$ associated to a pipe dream `D`. -/
def wirePerm {n : ℕ} (D : PipeDream n) : SymmInf := ofPermFin n D.wirePermFin

theorem wirePerm_def {n : ℕ} (D : PipeDream n) : D.wirePerm = ofPermFin n D.wirePermFin := rfl

/-- The wire permutation of a size-$n$ pipe dream lies in $S_n$. -/
theorem wirePerm_mem_symmSubgroup {n : ℕ} (D : PipeDream n) : D.wirePerm ∈ symmSubgroup n :=
  ofPermFin_mem_symmSubgroup n D.wirePermFin

/-- The wire permutation of `D` equals the Coxeter word product of its reading word. -/
theorem wirePerm_eq_wordProd_readingWord {n : ℕ} (D : PipeDream n) :
    D.wirePerm = wordProd D.readingWord := by
  have hmem : wordProd D.readingWord ∈ symmSubgroup n :=
    wordProd_mem_symmSubgroup fun _ hk ↦ D.mem_readingWord_lt hk
  ext i; by_cases hi : i < n
  · rw [wirePerm, coe_ofPermFin, dite_eq_left hi, wirePermFin, dite_eq_left (by omega)]; rfl
  · rw [D.wirePerm_mem_symmSubgroup i (Nat.le_of_not_lt hi), hmem i (Nat.le_of_not_lt hi)]

@[simp] theorem wirePerm_empty (n : ℕ) : (empty n).wirePerm = 1 := by
  rw [wirePerm_eq_wordProd_readingWord, readingWord_empty, wordProd_nil]

/-- A pipe dream `D` is *reduced* if no two wires cross more than once. -/
def IsReduced {n : ℕ} (D : PipeDream n) : Prop :=
  ∀ p ∈ D.crossings, ∀ q ∈ D.crossings,
    s(D.leftWire p.1 p.2, D.botWire p.1 p.2) = s(D.leftWire q.1 q.2, D.botWire q.1 q.2) → p = q

/-- At every crossing box, the left and bottom incoming wires are distinct. -/
theorem leftWire_ne_botWire_of_mem {n : ℕ} (D : PipeDream n) {p : Fin n × Fin n}
    (hp : p ∈ D.crossings) : D.leftWire p.1 p.2 ≠ D.botWire p.1 p.2 := by
  have hrc := D.mem_upper p hp
  have hseam := (seamFun_and_parity D (by omega) p.1.val p.2.val (by omega)).1
  intro heq
  have h1 := hseam ⟨p.1.val + p.2.val, by omega⟩; rw [seamFun_of_eq D _ rfl] at h1; dsimp at h1
  have h2 := hseam ⟨p.1.val + p.2.val + 1, hrc⟩; rw [seamFun_of_gt D _ (by simp)] at h2
  have h2' : (D.botWire p.1 p.2).val =
      (wordProd (revWordUpTo D p.1.val p.2.val) : Equiv.Perm ℕ) (p.1.val + p.2.val + 1) := by
    rw [D.botWire_of_lt hrc]
    simpa [show p.1.val + p.2.val + 1 - p.1.val - 1 = p.2.val by omega] using h2
  rw [← heq, h1] at h2'
  have := (wordProd (revWordUpTo D p.1.val p.2.val) : Equiv.Perm ℕ).injective h2'; omega

/-- Parity characterization of inversions of `D.wirePerm`: a pair `u < v` is an inversion iff wires
`u` and `v` cross an odd number of times in `D`. -/
theorem mem_inversionFinset_wirePerm_iff_odd {n : ℕ} (D : PipeDream n) {u v : Fin n}
    (huv : u < v) :
    (u.val, v.val) ∈ inversionFinset D.wirePerm ↔
      Odd (D.crossings.filter fun p ↦
        s(D.leftWire p.1 p.2, D.botWire p.1 p.2) = s(u, v)).card := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le u.val) u.isLt
  have hpar := (seamFun_and_parity D hn 0 (n - 1) (by omega)).2 u v huv
  rwa [revWordUpTo_end D hn, crossingsBefore_end D hn, wordProd_reverse, inv_inv,
    ← D.wirePerm_eq_wordProd_readingWord] at hpar

/-- The Coxeter length of `D.wirePerm` never exceeds the number of crossings of `D`. -/
theorem coxeterLength_wirePerm_le_card {n : ℕ} (D : PipeDream n) :
    coxeterLength D.wirePerm ≤ D.crossings.card := by
  rw [D.wirePerm_eq_wordProd_readingWord, ← D.length_readingWord]
  exact coxeterLength_wordProd_le D.readingWord

/-- A pipe dream is reduced iff its crossing count equals the Coxeter length of `D.wirePerm`. -/
theorem isReduced_iff_card_eq_coxeterLength {n : ℕ} (D : PipeDream n) :
    D.IsReduced ↔ D.crossings.card = coxeterLength D.wirePerm := by
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun q ↦ q.1 < q.2
  let pairOf : Fin n × Fin n → Fin n × Fin n := fun p ↦
    (min (D.leftWire p.1 p.2) (D.botWire p.1 p.2), max (D.leftWire p.1 p.2) (D.botWire p.1 p.2))
  have hpair_mem : ∀ p ∈ D.crossings, pairOf p ∈ P := fun p hp ↦ by
    have hne := D.leftWire_ne_botWire_of_mem hp
    simp only [P, pairOf, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne hne with h | h
    · rwa [min_eq_left h.le, max_eq_right h.le]
    · rwa [min_eq_right h.le, max_eq_left h.le]
  have hpair_eq_iff : ∀ p ∈ D.crossings, ∀ q ∈ P,
      pairOf p = q ↔ s(D.leftWire p.1 p.2, D.botWire p.1 p.2) = s(q.1, q.2) := by
    intro p hp q hq; have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    simp only [pairOf, Prod.ext_iff, Sym2.eq_iff]
    rcases lt_or_gt_of_ne (D.leftWire_ne_botWire_of_mem hp) with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      exact ⟨Or.inl, fun h' ↦ h'.elim id fun ⟨h1, h2⟩ ↦ absurd (h1 ▸ h2 ▸ hqlt) (lt_asymm h)⟩
    · rw [min_eq_right h.le, max_eq_left h.le]
      exact ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩, fun h' ↦
        h'.elim (fun ⟨h1, h2⟩ ↦ absurd (h1 ▸ h2 ▸ hqlt) (lt_asymm h)) fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  have hlen_sum : coxeterLength D.wirePerm =
      ∑ q ∈ P, if (q.1.val, q.2.val) ∈ inversionFinset D.wirePerm then 1 else 0 := by
    conv_lhs => rw [coxeterLength_def, inversionFinset_eq_filter_range D.wirePerm_mem_symmSubgroup]
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun p hp ↦
      (⟨p.1, Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
       ⟨p.2, Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩))
      (fun ⟨_, _⟩ hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨_, hab, hinv⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩,
          mem_inversionFinset_iff.mpr ⟨hab, hinv⟩⟩)
      (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq, Fin.ext_iff] at h; exact Prod.ext h.1 h.2)
      fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hp ↦ by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩, hp.1,
          (mem_inversionFinset_iff.mp hp.2).2⟩, rfl⟩
  have hfilt : ∀ q ∈ P, (D.crossings.filter fun p ↦ pairOf p = q) =
      (D.crossings.filter fun p ↦ s(D.leftWire p.1 p.2, D.botWire p.1 p.2) = s(q.1, q.2)) :=
    fun q hq ↦ Finset.filter_congr fun p hp ↦ hpair_eq_iff p hp q hq
  have hterm_le : ∀ q ∈ P,
      (if (q.1.val, q.2.val) ∈ inversionFinset D.wirePerm then 1 else 0) ≤
        (D.crossings.filter fun p ↦ pairOf p = q).card := fun q hq ↦ by
    split_ifs with hinv
    · rw [hfilt q hq]; obtain ⟨k, hk⟩ :=
        (D.mem_inversionFinset_wirePerm_iff_odd (Finset.mem_filter.mp hq).2).mp hinv; omega
    · exact Nat.zero_le _
  rw [Finset.card_eq_sum_card_fiberwise hpair_mem, hlen_sum, eq_comm,
    Finset.sum_eq_sum_iff_of_le hterm_le]
  refine ⟨fun hred q hq ↦ ?_, fun hEq p hp q hq hsym ↦ ?_⟩
  · rw [hfilt q hq]
    have hle1 : (D.crossings.filter fun p ↦
        s(D.leftWire p.1 p.2, D.botWire p.1 p.2) = s(q.1, q.2)).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ by
        rw [Finset.mem_filter] at ha hb; exact hred a ha.1 b hb.1 (ha.2.trans hb.2.symm)
    have hpar := D.mem_inversionFinset_wirePerm_iff_odd (Finset.mem_filter.mp hq).2
    split_ifs with hinv
    · obtain ⟨k, hk⟩ := hpar.mp hinv; omega
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp (mt hpar.mpr hinv); omega
  · have hpP := hpair_mem p hp
    have hcard_le : (D.crossings.filter fun x ↦ pairOf x = pairOf p).card ≤ 1 := by
      rw [← hEq (pairOf p) hpP]; split_ifs <;> omega
    exact Finset.card_le_one.mp hcard_le p (Finset.mem_filter.mpr ⟨hp, rfl⟩) q
      (Finset.mem_filter.mpr ⟨hq, (hpair_eq_iff q hq (pairOf p) hpP).mpr
        (hsym.symm.trans ((hpair_eq_iff p hp (pairOf p) hpP).mp rfl))⟩)

/-- A pipe dream is reduced iff its reading word is a reduced expression for `D.wirePerm`. -/
theorem isReduced_iff_length_readingWord {n : ℕ} (D : PipeDream n) :
    D.IsReduced ↔ D.readingWord.length = coxeterLength D.wirePerm := by
  rw [D.length_readingWord, D.isReduced_iff_card_eq_coxeterLength]

/-- The empty pipe dream is reduced. -/
theorem isReduced_empty (n : ℕ) : (empty n).IsReduced := by
  rw [isReduced_iff_card_eq_coxeterLength, crossings_empty, Finset.card_empty, wirePerm_empty,
    coxeterLength_one]

end PipeDream

/-- The finite set of all reduced pipe dreams of size $n$ representing a permutation $w$. -/
noncomputable def reducedPipeDreams (n : ℕ) (w : SymmInf) : Finset (PipeDream n) :=
  @Finset.filter _ (fun D ↦ D.IsReduced ∧ D.wirePerm = w) (Classical.decPred _) Finset.univ

@[simp, grind =] theorem mem_reducedPipeDreams_iff {n : ℕ} {w : SymmInf} {D : PipeDream n} :
    D ∈ reducedPipeDreams n w ↔ D.IsReduced ∧ D.wirePerm = w := by simp [reducedPipeDreams]

end ReadingWordAndSeam

end Combinatorics.DoubleSchubert

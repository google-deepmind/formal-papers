module

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath
public import Mathlib.Data.Int.Interval
public import TauCeti.Combinatorics.Enumerative.DyckWord

/-!
# Upper East--North Lattice Paths, André's Reflection Principle, and Dyck Path Bijections

This module develops the unweighted enumerative and bijective theory of East--North lattice paths on
$\mathbb{Z}^2$ confined weakly above the main diagonal $y = x$:

1. **Integer-lower-index binomial coefficients** (`Nat.chooseInt`): extension of `Nat.choose n r` to
   all `r : ℤ` (vanishing for `r < 0` or `r > n`), unconditional Pascal recurrence
   `Nat.chooseInt_succ`, unconditional index symmetry `Nat.chooseInt_symm`, and telescoping
   backward-difference sums over `Finset.Icc`.
2. **Unweighted path counts and upper East--North lattice paths**
   (`PaperLib.CylindricPartition.LatticePath.IsUpper`,
   `PaperLib.CylindricPartition.UpperLatticePath`,
   `PaperLib.CylindricPartition.upperLatticePathCount`): unweighted cardinality formulas
   `LatticePath.card_add_natCast` and `LatticePath.card_eq_chooseInt`, constructive decidability,
   prefix/suffix/concatenation closure, diagonal shift equivalence
   `UpperLatticePath.translateDiagEquiv`, fixed-vertex step-splitting equivalence
   `UpperLatticePath.splitAtVertexEquiv`, and the four-inequality positivity criterion
   `upperLatticePathCount_pos_iff`.
3. **André's reflection bijection and ballot enumeration**
   (`PaperLib.CylindricPartition.LatticePath.notIsUpperEquiv`,
   `PaperLib.CylindricPartition.upperLatticePathCount_eq_sub`,
   `PaperLib.CylindricPartition.upperLatticePathCount_add_natCast`): explicit involution bijection
   between non-upper paths $A \to E$ ($x_1 \le y_1$, $x_2 \le y_2 + 1$) and unconstrained paths
   $A \to (y_2 + 1, x_2 - 1)$, ballot difference formulas in `ℕ` and `ℤ`, Catalan specialization
   `upperLatticePathCount_zero_natCast`, and endpoint-hypothesis sharpness at $E = (2, 0)$.
4. **Rotation bijection with Dyck words** (`DyckStep.toUpperBool`, `DyckStep.ofUpperBool`,
   `DyckWord.equivUpperLatticePath`): the $\pi/4$-rotation bijection (`U ↦ North`, `D ↦ East`)
   between Dyck words of semilength $k$ and `UpperLatticePath (0, 0) (k, k)`, preserving contiguous
   subword step counts.

## Main declarations

- `Nat.chooseInt`, `Nat.chooseInt_succ`, `Nat.chooseInt_symm`, `Nat.sum_Icc_chooseInt_sub`,
  `Nat.sum_Icc_zero_chooseInt_sub`: integer-lower-index binomial coefficients and telescoping sums.
- `PaperLib.CylindricPartition.LatticePath.card_add_natCast`,
  `PaperLib.CylindricPartition.LatticePath.card_eq_chooseInt`: unweighted `LatticePath` enumeration.
- `PaperLib.CylindricPartition.LatticePath.IsUpper`,
  `PaperLib.CylindricPartition.UpperLatticePath`,
  `PaperLib.CylindricPartition.upperLatticePathCount`,
  `PaperLib.CylindricPartition.UpperLatticePath.translateDiagEquiv`,
  `PaperLib.CylindricPartition.upperLatticePathCount_add_diag`,
  `PaperLib.CylindricPartition.upperLatticePathCount_pos_iff`,
  `PaperLib.CylindricPartition.UpperLatticePath.splitAtVertexEquiv`: upper lattice paths, diagonal
  shift invariance, positivity, and fixed-vertex step splitting.
- `PaperLib.CylindricPartition.LatticePath.notIsUpperEquiv`,
  `PaperLib.CylindricPartition.upperLatticePathCount_eq_sub`,
  `PaperLib.CylindricPartition.natCast_upperLatticePathCount_eq_sub`,
  `PaperLib.CylindricPartition.upperLatticePathCount_add_natCast`,
  `PaperLib.CylindricPartition.natCast_upperLatticePathCount_add_natCast`,
  `PaperLib.CylindricPartition.upperLatticePathCount_zero_natCast`,
  `PaperLib.CylindricPartition.natCast_upperLatticePathCount_ne_sub_two_zero`: André's reflection
  bijection, ballot formulas, Catalan evaluation, and sharpness counterexample.
- `DyckStep.toUpperBool`, `DyckStep.ofUpperBool`, `DyckWord.equivUpperLatticePath`,
  `DyckWord.length_steps_equivUpperLatticePath`,
  `DyckWord.count_false_take_drop_equivUpperLatticePath`: $\pi/4$-rotation bijection between Dyck
  words and diagonal upper lattice paths with subword step-count preservation.

## References

* Jan Petr, Pavel Turek, *Intervals in Dyck paths and the wreath conjecture*, arXiv:2501.07277
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Integer-Lower-Index Binomial Coefficients and Telescoping Sums -/

namespace Nat

/-- Binomial coefficient $\binom{n}{r}$ with natural upper index `n : ℕ` and integer lower index
`r : ℤ`, equal to `n.choose k` for `r = (k : ℤ)` with `k : ℕ` and `0` for `r < 0`. -/
def chooseInt (n : ℕ) : ℤ → ℕ
  | Int.ofNat r => n.choose r
  | Int.negSucc _ => 0

/-- Definitional case split of `Nat.chooseInt`. -/
theorem chooseInt_def (n : ℕ) (r : ℤ) :
    n.chooseInt r = match r with | Int.ofNat k => n.choose k | Int.negSucc _ => 0 := by
  cases r <;> rfl

@[simp, grind =] theorem chooseInt_natCast (n r : ℕ) : n.chooseInt (r : ℤ) = n.choose r := rfl

@[simp, grind =] theorem chooseInt_zero_right (n : ℕ) : n.chooseInt 0 = 1 := n.choose_zero_right

/-- `n.chooseInt r` vanishes whenever `r < 0`. -/
theorem chooseInt_of_neg (n : ℕ) {r : ℤ} (hr : r < 0) : n.chooseInt r = 0 := by
  cases r with
  | ofNat k => rw [Int.ofNat_eq_natCast] at hr; exact absurd hr (not_lt.mpr (Int.natCast_nonneg k))
  | negSucc _ => rfl

/-- `n.chooseInt r` vanishes whenever `(n : ℤ) < r`. -/
theorem chooseInt_of_gt (n : ℕ) {r : ℤ} (hr : (n : ℤ) < r) : n.chooseInt r = 0 := by
  cases r with
  | ofNat k => rw [Int.ofNat_eq_natCast, Nat.cast_lt] at hr; exact Nat.choose_eq_zero_of_lt hr
  | negSucc k =>
    exact absurd (lt_of_le_of_lt (Nat.cast_nonneg n) hr) (not_lt_of_gt (Int.negSucc_lt_zero k))

@[simp high, grind =] theorem chooseInt_self (n : ℕ) : n.chooseInt (n : ℤ) = 1 := n.choose_self

/-- Evaluation of `(0 : ℕ).chooseInt r` for arbitrary `r : ℤ`. -/
theorem chooseInt_zero_left (r : ℤ) : (0 : ℕ).chooseInt r = if r = 0 then 1 else 0 := by
  rcases lt_trichotomy r 0 with hr | rfl | hr <;>
    [simp [chooseInt_of_neg 0 hr, hr.ne]; simp; simp [chooseInt_of_gt 0 hr, hr.ne']]

/-- Unconditional Pascal recurrence for `Nat.chooseInt` across all integer lower indices `r : ℤ`. -/
theorem chooseInt_succ (n : ℕ) (r : ℤ) :
    (n + 1).chooseInt r = n.chooseInt r + n.chooseInt (r - 1) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [chooseInt_of_neg _ hr, chooseInt_of_neg _ hr, chooseInt_of_neg _ (by omega)]
  · simp [chooseInt_of_neg n (show (-1 : ℤ) < 0 by omega)]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = (k : ℤ) + 1 := ⟨(r - 1).toNat, by omega⟩
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
      show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
      chooseInt_natCast, chooseInt_natCast, chooseInt_natCast, Nat.choose_succ_succ, add_comm]

/-- Unconditional index symmetry $\binom{n}{n - r} = \binom{n}{r}$ for all `n : ℕ` and `r : ℤ`. -/
theorem chooseInt_symm (n : ℕ) (r : ℤ) : n.chooseInt ((n : ℤ) - r) = n.chooseInt r := by
  by_cases hr0 : r < 0
  · rw [chooseInt_of_gt n (by omega), chooseInt_of_neg n hr0]
  · by_cases hrn : (n : ℤ) < r
    · rw [chooseInt_of_neg n (by omega), chooseInt_of_gt n hrn]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = (k : ℤ) := ⟨r.toNat, by omega⟩
      have hkn : k ≤ n := by omega
      rw [show (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) by omega,
        chooseInt_natCast, chooseInt_natCast, Nat.choose_symm hkn]

/-- Telescoping sum of backward differences of `Nat.chooseInt` over an integer interval
`Finset.Icc a b` when `a ≤ b + 1`. -/
theorem sum_Icc_chooseInt_sub (n : ℕ) (r a b : ℤ) (hab : a ≤ b + 1) :
    ∑ d ∈ Finset.Icc a b, ((n.chooseInt (r - d) : ℤ) - (n.chooseInt (r - d - 1) : ℤ)) =
      (n.chooseInt (r - a) : ℤ) - (n.chooseInt (r - b - 1) : ℤ) := by
  set m : ℕ := (b + 1 - a).toNat
  have hm : (m : ℤ) = b + 1 - a := by omega
  rw [Int.Icc_eq_finset_map, Finset.sum_map]
  let f : ℕ → ℤ := fun i ↦ (n.chooseInt (r - a - (i : ℤ)) : ℤ)
  have hcongr : ∀ i ∈ Finset.range m,
      ((n.chooseInt (r - ((Nat.castEmbedding.trans (addLeftEmbedding a)) i)) : ℤ) -
        (n.chooseInt (r - ((Nat.castEmbedding.trans (addLeftEmbedding a)) i) - 1) : ℤ)) =
      f i - f (i + 1) := by
    intro i _
    have h1 : r - (a + (i : ℤ)) = r - a - (i : ℤ) := by ring
    have h2 : r - a - (i : ℤ) - 1 = r - a - ((i + 1 : ℕ) : ℤ) := by push_cast; ring
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
      f, h1, h2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub' f m]
  simp only [f, Nat.cast_zero, sub_zero]
  congr 3
  omega

/-- Specializing `Nat.sum_Icc_chooseInt_sub` to `0 ≤ d ≤ l` with `r = l` recovers
`(n.choose l : ℤ)`. -/
theorem sum_Icc_zero_chooseInt_sub (n l : ℕ) :
    ∑ d ∈ Finset.Icc (0 : ℤ) (l : ℤ),
      ((n.chooseInt ((l : ℤ) - d) : ℤ) - (n.chooseInt ((l : ℤ) - d - 1) : ℤ)) =
      (n.choose l : ℤ) := by
  rw [sum_Icc_chooseInt_sub n (l : ℤ) 0 (l : ℤ) (by omega), sub_zero, chooseInt_natCast,
    show (l : ℤ) - (l : ℤ) - 1 = -1 by ring, chooseInt_of_neg n (by omega)]
  simp

end Nat

/-! ### Unweighted Lattice Path Enumeration and Upper East--North Lattice Paths -/

namespace PaperLib.CylindricPartition

namespace LatticePath

private theorem card_add_natCast_aux :
    ∀ m : ℕ, ∀ (A : ℤ × ℤ) (β α : ℕ), α + β = m →
      Fintype.card (LatticePath A (A.1 + β, A.2 + α)) = m.choose β := by
  intro m
  induction m with
  | zero =>
    intro A β α hm
    have hα : α = 0 := by omega
    have hβ : β = 0 := by omega
    subst hα hβ
    have hEq : (A.1 + (0 : ℕ), A.2 + (0 : ℕ)) = A := by ext <;> simp
    rw [hEq, Nat.choose_zero_right]
    exact Fintype.card_eq_one_iff.mpr ⟨nilPath A, eq_nilPath⟩
  | succ m ih =>
    intro A β α hm
    rcases Nat.eq_zero_or_pos β with rfl | hβ
    · rw [Nat.choose_zero_right]
      refine Fintype.card_eq_one_iff.mpr ⟨⟨List.replicate α true, ?_⟩, fun P ↦ ?_⟩
      · ext <;> simp [endPoint_def, List.count_replicate]
      · apply LatticePath.ext
        have hcf := P.count_false
        have hlen := P.length_eq
        refine List.eq_replicate_iff.mpr ⟨by simp at hlen; omega, fun b hb ↦ ?_⟩
        cases b
        · exact False.elim (by have := List.count_pos_iff.mpr hb; simp at hcf; omega)
        · rfl
    rcases Nat.eq_zero_or_pos α with rfl | hα
    · have hmβ : m + 1 = β := by omega
      rw [hmβ, Nat.choose_self]
      refine Fintype.card_eq_one_iff.mpr ⟨⟨List.replicate β false, ?_⟩, fun P ↦ ?_⟩
      · ext <;> simp [endPoint_def, List.count_replicate]
      · apply LatticePath.ext
        have hct := P.count_true
        have hlen := P.length_eq
        refine List.eq_replicate_iff.mpr ⟨by simp at hlen; omega, fun b hb ↦ ?_⟩
        cases b
        · rfl
        · exact False.elim (by have := List.count_pos_iff.mpr hb; simp at hct; omega)
    obtain ⟨β', rfl⟩ : ∃ β', β = β' + 1 := ⟨β - 1, by omega⟩
    obtain ⟨α', rfl⟩ : ∃ α', α = α' + 1 := ⟨α - 1, by omega⟩
    let E : ℤ × ℤ := (A.1 + ((β' + 1 : ℕ) : ℤ), A.2 + ((α' + 1 : ℕ) : ℤ))
    let A_E : ℤ × ℤ := (A.1 + 1, A.2)
    let A_N : ℤ × ℤ := (A.1, A.2 + 1)
    let splitEquiv : LatticePath A E ≃ LatticePath A_E E ⊕ LatticePath A_N E :=
      { toFun := fun P ↦ match hs : P.steps with
          | [] => False.elim (by
              have hlen := P.length_eq
              rw [hs] at hlen; simp [E] at hlen; omega)
          | false :: t => Sum.inl ⟨t, by simpa [A_E, hs] using P.endPoint_eq⟩
          | true :: t => Sum.inr ⟨t, by simpa [A_N, hs] using P.endPoint_eq⟩
        invFun := fun s ↦ match s with
          | Sum.inl Q => ⟨false :: Q.steps, by simpa [A_E] using Q.endPoint_eq⟩
          | Sum.inr Q => ⟨true :: Q.steps, by simpa [A_N] using Q.endPoint_eq⟩
        left_inv := fun ⟨s, hs⟩ ↦ by
          cases s with
          | nil =>
            have h1 := congrArg Prod.fst hs
            simp only [endPoint_nil, E] at h1; omega
          | cons b t => cases b <;> rfl
        right_inv := fun s ↦ by rcases s with Q | Q <;> rfl }
    have hcard := Fintype.card_congr splitEquiv
    rw [Fintype.card_sum] at hcard
    have hE1 : E = (A_E.1 + (β' : ℤ), A_E.2 + ((α' + 1 : ℕ) : ℤ)) := by
      dsimp only [E, A_E]; ext <;> [omega; rfl]
    have hE2 : E = (A_N.1 + ((β' + 1 : ℕ) : ℤ), A_N.2 + (α' : ℤ)) := by
      dsimp only [E, A_N]; ext <;> [rfl; omega]
    have hc1 : Fintype.card (LatticePath A_E E) = m.choose β' := by
      rw [hE1]; exact ih A_E β' (α' + 1) (by omega)
    have hc2 : Fintype.card (LatticePath A_N E) = m.choose (β' + 1) := by
      rw [hE2]; exact ih A_N (β' + 1) α' (by omega)
    change Fintype.card (LatticePath A E) = (m + 1).choose (β' + 1)
    rw [hcard, hc1, hc2, Nat.choose_succ_succ]

/-- Number of East--North lattice paths from `A` to `(A.1 + β, A.2 + α)` equals `(α + β).choose β`.
-/
theorem card_add_natCast (A : ℤ × ℤ) (β α : ℕ) :
    Fintype.card (LatticePath A (A.1 + β, A.2 + α)) = (α + β).choose β :=
  card_add_natCast_aux (α + β) A β α rfl

/-- Unconditional unweighted enumeration of `LatticePath A E` for any endpoints `A, E : ℤ × ℤ`
whose total coordinate displacement `(E.2 - A.2) + (E.1 - A.1)` equals `(n : ℤ)`. -/
theorem card_eq_chooseInt {A E : ℤ × ℤ} {n : ℕ} (hn : (n : ℤ) = E.2 - A.2 + (E.1 - A.1)) :
    Fintype.card (LatticePath A E) = n.chooseInt (E.1 - A.1) := by
  by_cases hle : A.1 ≤ E.1 ∧ A.2 ≤ E.2
  · obtain ⟨β, hβ⟩ : ∃ β : ℕ, E.1 - A.1 = (β : ℤ) := ⟨(E.1 - A.1).toNat, by omega⟩
    obtain ⟨α, hα⟩ : ∃ α : ℕ, E.2 - A.2 = (α : ℤ) := ⟨(E.2 - A.2).toNat, by omega⟩
    have hE : E = (A.1 + β, A.2 + α) := by ext <;> omega
    have hn' : n = α + β := by omega
    rw [hβ, hE, card_add_natCast, hn', Nat.chooseInt_natCast]
  · have : IsEmpty (LatticePath A E) := isEmpty_of_not_le hle
    rw [Fintype.card_eq_zero]
    by_cases hx : E.1 - A.1 < 0
    · exact (Nat.chooseInt_of_neg n hx).symm
    · exact (Nat.chooseInt_of_gt n (by omega)).symm

/-- An East--North lattice path `P : LatticePath A E` is *upper* if every visited vertex lies weakly
above the main diagonal $y = x$, i.e., `(P.vertex k).1 ≤ (P.vertex k).2` for all
`k ≤ P.steps.length`. -/
def IsUpper {A E : ℤ × ℤ} (P : LatticePath A E) : Prop :=
  ∀ k ≤ P.steps.length, (P.vertex k).1 ≤ (P.vertex k).2

/-- Definitional characterization of `LatticePath.IsUpper`. -/
theorem isUpper_def {A E : ℤ × ℤ} (P : LatticePath A E) :
    P.IsUpper ↔ ∀ k ≤ P.steps.length, (P.vertex k).1 ≤ (P.vertex k).2 := Iff.rfl

/-- `P.IsUpper` holds if and only if every grid point in `P.vertices` satisfies `p.1 ≤ p.2`. -/
theorem isUpper_iff_forall_mem_vertices {A E : ℤ × ℤ} (P : LatticePath A E) :
    P.IsUpper ↔ ∀ p ∈ P.vertices, p.1 ≤ p.2 := by
  simp only [isUpper_def, mem_vertices]
  constructor
  · rintro h p ⟨k, hk, rfl⟩
    exact h k hk
  · exact fun h k hk ↦ h (P.vertex k) ⟨k, hk, rfl⟩

/-- Constructive decidability of `LatticePath.IsUpper`. -/
instance instDecidablePredIsUpper {A E : ℤ × ℤ} : DecidablePred (@LatticePath.IsUpper A E) :=
  fun P ↦ decidable_of_iff
    (∀ k : Fin (P.steps.length + 1), (P.vertex k.val).1 ≤ (P.vertex k.val).2)
    ⟨fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩, fun h k ↦ h k.val (Nat.le_of_lt_succ k.isLt)⟩

/-- The starting point `A` of an upper path lies weakly above `y = x`. -/
theorem IsUpper.start_le {A E : ℤ × ℤ} {P : LatticePath A E} (hP : P.IsUpper) : A.1 ≤ A.2 := by
  simpa using hP 0 (Nat.zero_le _)

/-- The ending point `E` of an upper path lies weakly above `y = x`. -/
theorem IsUpper.end_le {A E : ℤ × ℤ} {P : LatticePath A E} (hP : P.IsUpper) : E.1 ≤ E.2 := by
  simpa using hP P.steps.length le_rfl

/-- Every prefix `P.head k` of an upper path `P` is upper. -/
theorem IsUpper.head {A E : ℤ × ℤ} {P : LatticePath A E} (hP : P.IsUpper) (k : ℕ) :
    (P.head k).IsUpper := by
  intro m hm
  rw [head_steps, List.length_take] at hm
  rw [P.vertex_head (le_trans hm (min_le_left _ _))]
  exact hP m (le_trans hm (min_le_right _ _))

/-- Every suffix `P.tail k` of an upper path `P` is upper. -/
theorem IsUpper.tail {A E : ℤ × ℤ} {P : LatticePath A E} (hP : P.IsUpper) (k : ℕ) :
    (P.tail k).IsUpper := by
  intro m hm
  rw [tail_steps, List.length_drop] at hm
  rw [P.vertex_tail]
  by_cases hk : k ≤ P.steps.length
  · exact hP (k + m) (by omega)
  · have hm0 : m = 0 := by omega
    rw [hm0, add_zero, vertex_def, List.take_of_length_le (by omega), P.endPoint_eq]
    exact hP.end_le

@[simp, grind =]
theorem isUpper_append_iff {A B E : ℤ × ℤ} (P : LatticePath A B) (Q : LatticePath B E) :
    (P.append Q).IsUpper ↔ P.IsUpper ∧ Q.IsUpper := by
  simp only [isUpper_iff_forall_mem_vertices, mem_vertices_append]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
    fun ⟨hP, hQ⟩ p hp ↦ hp.elim (hP p) (hQ p)⟩

@[simp, grind =]
theorem isUpper_translate_diag_iff {A E : ℤ × ℤ} (P : LatticePath A E) (j : ℤ) :
    (P.translate (j, j)).IsUpper ↔ P.IsUpper := by
  simp only [isUpper_def, translate_steps, vertex_translate]
  exact forall₂_congr fun _ _ ↦ by omega

end LatticePath

/-- Type of upper East--North lattice paths from `A` to `E`, i.e., paths never visiting any point
strictly below the diagonal $y = x$. -/
abbrev UpperLatticePath (A E : ℤ × ℤ) : Type :=
  { P : LatticePath A E // P.IsUpper }

/-- Number $\mathrm{P}_{A}^{E}$ of upper East--North lattice paths from `A` to `E`. -/
noncomputable def upperLatticePathCount (A E : ℤ × ℤ) : ℕ :=
  Fintype.card (UpperLatticePath A E)

/-- Definitional expansion of `upperLatticePathCount`. -/
theorem upperLatticePathCount_def (A E : ℤ × ℤ) :
    upperLatticePathCount A E = Fintype.card (UpperLatticePath A E) := rfl

namespace UpperLatticePath

/-- Diagonal translation `(x, y) ↦ (x + j, y + j)` as an equivalence on `UpperLatticePath`. -/
def translateDiagEquiv (A E : ℤ × ℤ) (j : ℤ) :
    UpperLatticePath A E ≃ UpperLatticePath (A.1 + j, A.2 + j) (E.1 + j, E.2 + j) where
  toFun P := ⟨P.val.translate (j, j), (P.val.isUpper_translate_diag_iff j).mpr P.property⟩
  invFun Q :=
    ⟨Q.val.translateCast (-j, -j) (by ext <;> omega) (by ext <;> omega), by
      intro k hk
      rw [LatticePath.translateCast_steps] at hk
      have hQ := Q.property k hk
      rw [LatticePath.vertex_def] at hQ ⊢
      rw [LatticePath.translateCast_steps]
      simp only [endPoint_def] at hQ ⊢
      omega⟩
  left_inv _ := Subtype.ext (LatticePath.ext rfl)
  right_inv _ := Subtype.ext (LatticePath.ext rfl)

@[simp, grind =]
theorem translateDiagEquiv_steps (A E : ℤ × ℤ) (j : ℤ) (P : UpperLatticePath A E) :
    (translateDiagEquiv A E j P).val.steps = P.val.steps := rfl

@[simp, grind =]
theorem translateDiagEquiv_symm_steps (A E : ℤ × ℤ) (j : ℤ)
    (Q : UpperLatticePath (A.1 + j, A.2 + j) (E.1 + j, E.2 + j)) :
    ((translateDiagEquiv A E j).symm Q).val.steps = Q.val.steps := rfl

/-- Fixed-vertex step-splitting equivalence: when `A.1 + A.2 + s = B.1 + B.2`, upper paths from `A`
to `E` passing through `B` at step `s` correspond bijectively to pairs in
`UpperLatticePath A B × UpperLatticePath B E`. -/
def splitAtVertexEquiv {A B E : ℤ × ℤ} {s : ℕ} (hs : A.1 + A.2 + (s : ℤ) = B.1 + B.2) :
    { P : UpperLatticePath A E // s ≤ P.val.steps.length ∧ P.val.vertex s = B } ≃
      UpperLatticePath A B × UpperLatticePath B E where
  toFun P :=
    (⟨⟨P.val.val.steps.take s, by
          have hvB : P.val.val.vertex s = B := P.property.2
          rw [← P.val.val.vertex_def s, hvB]⟩,
       by
         intro k hk
         have hhead := P.val.property.head s k hk
         rw [LatticePath.vertex_def] at hhead ⊢
         rwa [LatticePath.head_steps] at hhead⟩,
     ⟨⟨P.val.val.steps.drop s, by
          have hend : endPoint (P.val.val.vertex s) (P.val.val.steps.drop s) = E :=
            (P.val.val.tail s).endPoint_eq
          rwa [P.property.2] at hend⟩,
       by
         intro k hk
         have htail := P.val.property.tail s k hk
         rw [LatticePath.vertex_def] at htail ⊢
         rwa [LatticePath.tail_steps, P.property.2] at htail⟩)
  invFun PQ :=
    ⟨⟨PQ.1.val.append PQ.2.val,
        (PQ.1.val.isUpper_append_iff PQ.2.val).mpr ⟨PQ.1.property, PQ.2.property⟩⟩,
      by
        have hlen : PQ.1.val.steps.length = s := by
          have hv := PQ.1.val.vertex_fst_add_snd le_rfl
          rw [PQ.1.val.vertex_length] at hv
          omega
        refine ⟨by rw [LatticePath.append_steps, List.length_append]; omega, ?_⟩
        rw [← hlen, LatticePath.vertex_append_left PQ.1.val PQ.2.val le_rfl,
            PQ.1.val.vertex_length]⟩
  left_inv P := by
    apply Subtype.ext; apply Subtype.ext; apply LatticePath.ext
    exact List.take_append_drop s P.val.val.steps
  right_inv PQ := by
    rcases PQ with ⟨⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩⟩
    have hlen : P₁.steps.length = s := by
      have hv := P₁.vertex_fst_add_snd le_rfl
      rw [P₁.vertex_length] at hv
      omega
    apply Prod.ext <;> apply Subtype.ext <;> apply LatticePath.ext
    · exact List.take_left' hlen
    · exact List.drop_left' hlen

@[simp, grind =]
theorem splitAtVertexEquiv_fst_steps {A B E : ℤ × ℤ} {s : ℕ}
    (hs : A.1 + A.2 + (s : ℤ) = B.1 + B.2)
    (P : { P : UpperLatticePath A E // s ≤ P.val.steps.length ∧ P.val.vertex s = B }) :
    (splitAtVertexEquiv hs P).1.val.steps = P.val.val.steps.take s := rfl

@[simp, grind =]
theorem splitAtVertexEquiv_snd_steps {A B E : ℤ × ℤ} {s : ℕ}
    (hs : A.1 + A.2 + (s : ℤ) = B.1 + B.2)
    (P : { P : UpperLatticePath A E // s ≤ P.val.steps.length ∧ P.val.vertex s = B }) :
    (splitAtVertexEquiv hs P).2.val.steps = P.val.val.steps.drop s := rfl

@[simp, grind =]
theorem splitAtVertexEquiv_symm_steps {A B E : ℤ × ℤ} {s : ℕ}
    (hs : A.1 + A.2 + (s : ℤ) = B.1 + B.2)
    (PQ : UpperLatticePath A B × UpperLatticePath B E) :
    ((splitAtVertexEquiv hs).symm PQ).val.val.steps = PQ.1.val.steps ++ PQ.2.val.steps := rfl

end UpperLatticePath

@[simp, grind =]
theorem upperLatticePathCount_add_diag (A E : ℤ × ℤ) (j : ℤ) :
    upperLatticePathCount (A.1 + j, A.2 + j) (E.1 + j, E.2 + j) = upperLatticePathCount A E := by
  simp only [upperLatticePathCount_def]
  exact Fintype.card_congr (UpperLatticePath.translateDiagEquiv A E j).symm

/-- Exact positivity criterion for `upperLatticePathCount A E`: an upper East--North lattice path
from `A` to `E` exists if and only if `A.1 ≤ E.1`, `A.2 ≤ E.2`, `A.1 ≤ A.2`, and `E.1 ≤ E.2`. -/
theorem upperLatticePathCount_pos_iff {A E : ℤ × ℤ} :
    0 < upperLatticePathCount A E ↔ A.1 ≤ E.1 ∧ A.2 ≤ E.2 ∧ A.1 ≤ A.2 ∧ E.1 ≤ E.2 := by
  rw [upperLatticePathCount_def, Fintype.card_pos_iff]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P.fst_le, P.snd_le, hP.start_le, hP.end_le⟩
  · rintro ⟨hx, hy, hA, hE⟩
    set dy : ℕ := (E.2 - A.2).toNat
    set dx : ℕ := (E.1 - A.1).toNat
    have hdy : (dy : ℤ) = E.2 - A.2 := by omega
    have hdx : (dx : ℤ) = E.1 - A.1 := by omega
    let s : List Bool := List.replicate dy true ++ List.replicate dx false
    have hs_end : endPoint A s = E := by
      ext <;> simp only [s, endPoint_def, List.count_append, List.count_replicate] <;>
        simp <;> omega
    refine ⟨⟨⟨s, hs_end⟩, fun k hk ↦ ?_⟩⟩
    rw [LatticePath.vertex_def]
    by_cases hkdy : k ≤ dy
    · have hlen1 : k ≤ (List.replicate dy true).length := by simp [hkdy]
      have htake : s.take k = List.replicate k true := by
        dsimp only [s]
        rw [List.take_append_of_le_length hlen1, List.take_replicate, Nat.min_eq_left hkdy]
      rw [htake]
      simp only [endPoint_def, List.count_replicate]
      simp; omega
    · have hk_len : k ≤ dy + dx := by simpa [s] using hk
      have htake : s.take k = List.replicate dy true ++ List.replicate (k - dy) false := by
        dsimp only [s]
        rw [List.take_append, List.length_replicate,
          List.take_of_length_le (by simp; omega), List.take_replicate,
          Nat.min_eq_left (by omega)]
      rw [htake]
      simp only [endPoint_def, List.count_append, List.count_replicate]
      simp; omega

/-- If any of `A.1 ≤ E.1`, `A.2 ≤ E.2`, `A.1 ≤ A.2`, or `E.1 ≤ E.2` fails, then
`upperLatticePathCount A E = 0`. -/
theorem upperLatticePathCount_eq_zero_of_not {A E : ℤ × ℤ}
    (h : ¬ (A.1 ≤ E.1 ∧ A.2 ≤ E.2 ∧ A.1 ≤ A.2 ∧ E.1 ≤ E.2)) :
    upperLatticePathCount A E = 0 :=
  Nat.eq_zero_of_not_pos (mt upperLatticePathCount_pos_iff.mp h)

/-! ### André's Reflection Bijection and the Ballot Formula -/

namespace LatticePath

/-- Step-level reflection operator starting at `A`: keeps steps unchanged while weakly above
$y = x$, and complements (`!·`, exchanging East and North) all remaining steps from the first vertex
strictly below $y = x$ onward. -/
def reflectSteps (A : ℤ × ℤ) : List Bool → List Bool
  | [] => []
  | b :: t =>
    if A.2 < A.1 then (b :: t).map (!·)
    else b :: reflectSteps (A.1 + (stepDelta b).1, A.2 + (stepDelta b).2) t

/-- Definitional case split of `LatticePath.reflectSteps`. -/
theorem reflectSteps_def (A : ℤ × ℤ) (s : List Bool) :
    reflectSteps A s = match s with
      | [] => []
      | b :: t =>
        if A.2 < A.1 then (b :: t).map (!·)
        else b :: reflectSteps (A.1 + (stepDelta b).1, A.2 + (stepDelta b).2) t := by
  cases s <;> rfl

@[simp, grind =] theorem reflectSteps_nil (A : ℤ × ℤ) : reflectSteps A [] = [] := rfl

private theorem reflectSteps_of_lt {A : ℤ × ℤ} (hA : A.2 < A.1) (s : List Bool) :
    reflectSteps A s = s.map (!·) := by
  cases s with | nil => rfl | cons b t => simp [reflectSteps, hA]

/-- `LatticePath.reflectSteps A` is an involution on `List Bool` for every starting point `A`. -/
@[simp, grind =]
theorem reflectSteps_involutive (A : ℤ × ℤ) (s : List Bool) :
    reflectSteps A (reflectSteps A s) = s := by
  induction s generalizing A with
  | nil => rfl
  | cons b t ih =>
    by_cases hA : A.2 < A.1
    · rw [reflectSteps_of_lt hA, reflectSteps_of_lt hA, List.map_map]; simp [Function.comp_def]
    · simp only [reflectSteps, hA, ↓reduceIte, ih]

private def AllUpper (A : ℤ × ℤ) : List Bool → Prop
  | [] => A.1 ≤ A.2
  | b :: t => A.1 ≤ A.2 ∧ AllUpper (A.1 + (stepDelta b).1, A.2 + (stepDelta b).2) t

private theorem allUpper_iff (A : ℤ × ℤ) (s : List Bool) :
    AllUpper A s ↔ ∀ k ≤ s.length, (endPoint A (s.take k)).1 ≤ (endPoint A (s.take k)).2 := by
  induction s generalizing A with
  | nil =>
    simp only [AllUpper, List.length_nil, Nat.le_zero, forall_eq, List.take_zero, endPoint_nil]
  | cons b t ih =>
    simp only [AllUpper, ih, List.length_cons]
    refine ⟨fun ⟨h0, ht⟩ k hk ↦ ?_, fun h ↦ ⟨by simpa using h 0 (Nat.zero_le _), fun m hm ↦ ?_⟩⟩
    · cases k with
      | zero => simpa using h0
      | succ m =>
        rw [List.take_succ_cons, endPoint_cons]; exact ht m (Nat.le_of_succ_le_succ hk)
    · simpa [List.take_succ_cons, endPoint_cons] using h (m + 1) (Nat.succ_le_succ hm)

private theorem count_false_map_not (s : List Bool) : (s.map (!·)).count false = s.count true := by
  induction s with | nil => rfl | cons b t ih => cases b <;> simp [ih]

private theorem count_true_map_not (s : List Bool) : (s.map (!·)).count true = s.count false := by
  induction s with | nil => rfl | cons b t ih => cases b <;> simp [ih]

private theorem endPoint_reflectSteps {A : ℤ × ℤ} {s : List Bool}
    (hA : A.1 ≤ A.2) (hnot : ¬ AllUpper A s) :
    endPoint A (reflectSteps A s) = ((endPoint A s).2 + 1, (endPoint A s).1 - 1) ∧
      ¬ AllUpper A (reflectSteps A s) := by
  induction s generalizing A with
  | nil => exact False.elim (hnot hA)
  | cons b t ih =>
    have hnot_lt : ¬ A.2 < A.1 := not_lt.mpr hA
    simp only [reflectSteps, hnot_lt, ↓reduceIte]
    have hnot' : ¬ AllUpper (A.1 + (stepDelta b).1, A.2 + (stepDelta b).2) t :=
      fun ht ↦ hnot ⟨hA, ht⟩
    set A' : ℤ × ℤ := (A.1 + (stepDelta b).1, A.2 + (stepDelta b).2)
    by_cases hA' : A'.1 ≤ A'.2
    · obtain ⟨hend, hn'⟩ := ih hA' hnot'
      refine ⟨?_, fun ⟨_, hall⟩ ↦ hn' hall⟩
      rw [endPoint_cons, hend, ← endPoint_cons]
    · have hlt' : A'.2 < A'.1 := not_le.mp hA'
      have hb : b = false := by
        cases b with
        | false => rfl
        | true => simp [A'] at hlt'; omega
      subst hb
      have hdiag : A.1 = A.2 := by simp [A'] at hlt'; omega
      rw [reflectSteps_of_lt hlt']
      refine ⟨?_, fun ⟨_, hall⟩ ↦ ?_⟩
      · rw [endPoint_cons, endPoint_cons]
        ext <;> simp only [endPoint_def, count_false_map_not, count_true_map_not, stepDelta_false]
          <;> omega
      · cases hm : t.map (!·) with
        | nil =>
          rw [hm, AllUpper] at hall
          exact hA' hall
        | cons _ _ =>
          rw [hm, AllUpper] at hall
          exact hA' hall.1

private theorem reflectSteps_eq_take_append_map {A : ℤ × ℤ} (s : List Bool) :
    ∀ {k₀ : ℕ}, k₀ ≤ s.length →
      (endPoint A (s.take k₀)).2 < (endPoint A (s.take k₀)).1 →
      (∀ j < k₀, (endPoint A (s.take j)).1 ≤ (endPoint A (s.take j)).2) →
      reflectSteps A s = s.take k₀ ++ (s.drop k₀).map (!·) := by
  induction s generalizing A with
  | nil =>
    intro k₀ hk₀ _ _
    have hk0 : k₀ = 0 := Nat.le_zero.mp hk₀
    subst hk0
    simp
  | cons b t ih =>
    intro k₀ hk₀ hlt hprev
    cases k₀ with
    | zero =>
      simp only [List.take_zero, endPoint_nil] at hlt
      simp [reflectSteps_of_lt hlt]
    | succ m =>
      have h0 : A.1 ≤ A.2 := by simpa using hprev 0 (Nat.zero_lt_succ m)
      have hnot_lt : ¬ A.2 < A.1 := not_lt.mpr h0
      simp only [reflectSteps, hnot_lt, ↓reduceIte, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append]
      congr 1
      apply ih (Nat.le_of_succ_le_succ hk₀)
      · simpa only [List.take_succ_cons, endPoint_cons] using hlt
      · intro j hj
        simpa only [List.take_succ_cons, endPoint_cons] using hprev (j + 1) (Nat.succ_lt_succ hj)

/-- **André's reflection bijection**: when `A.1 ≤ A.2` and `E.1 ≤ E.2 + 1`, non-upper East--North
lattice paths from `A` to `E` are in explicit bijection with unconstrained East--North lattice paths
from `A` to `(E.2 + 1, E.1 - 1)` by exchanging East and North steps after the first vertex strictly
below the diagonal $y = x$. -/
def notIsUpperEquiv {A E : ℤ × ℤ} (hA : A.1 ≤ A.2) (hE : E.1 ≤ E.2 + 1) :
    { P : LatticePath A E // ¬ P.IsUpper } ≃ LatticePath A (E.2 + 1, E.1 - 1) where
  toFun P :=
    ⟨reflectSteps A P.val.steps, by
      have hnot : ¬ AllUpper A P.val.steps := by
        rw [allUpper_iff]; simpa only [isUpper_def, vertex_def] using P.property
      rw [(endPoint_reflectSteps hA hnot).1, P.val.endPoint_eq]⟩
  invFun Q :=
    ⟨⟨reflectSteps A Q.steps, by
        have hQnot : ¬ Q.IsUpper := fun hQ ↦ by have := hQ.end_le; dsimp only at this; omega
        have hnot : ¬ AllUpper A Q.steps := by
          rw [allUpper_iff]; simpa only [isUpper_def, vertex_def] using hQnot
        rw [(endPoint_reflectSteps hA hnot).1, Q.endPoint_eq]
        ext <;> dsimp only <;> omega⟩,
     by
       have hQnot : ¬ Q.IsUpper := fun hQ ↦ by have := hQ.end_le; dsimp only at this; omega
       have hnot : ¬ AllUpper A Q.steps := by
         rw [allUpper_iff]; simpa only [isUpper_def, vertex_def] using hQnot
       rw [isUpper_def]
       simpa only [allUpper_iff, vertex_def] using (endPoint_reflectSteps hA hnot).2⟩
  left_inv P := Subtype.ext <| LatticePath.ext <| reflectSteps_involutive A P.val.steps
  right_inv Q := LatticePath.ext <| reflectSteps_involutive A Q.steps

@[simp, grind =]
theorem notIsUpperEquiv_steps {A E : ℤ × ℤ} (hA : A.1 ≤ A.2) (hE : E.1 ≤ E.2 + 1)
    (P : { P : LatticePath A E // ¬ P.IsUpper }) :
    (notIsUpperEquiv hA hE P).steps = reflectSteps A P.val.steps := rfl

@[simp, grind =]
theorem notIsUpperEquiv_symm_steps {A E : ℤ × ℤ} (hA : A.1 ≤ A.2) (hE : E.1 ≤ E.2 + 1)
    (Q : LatticePath A (E.2 + 1, E.1 - 1)) :
    ((notIsUpperEquiv hA hE).symm Q).val.steps = reflectSteps A Q.steps := rfl

/-- Explicit prefix-retention and suffix-complement formula for `LatticePath.notIsUpperEquiv` at the
first vertex index `k₀` strictly below $y = x$. -/
theorem notIsUpperEquiv_steps_of_first_below {A E : ℤ × ℤ} (hA : A.1 ≤ A.2)
    (hE : E.1 ≤ E.2 + 1) (P : { P : LatticePath A E // ¬ P.IsUpper }) {k₀ : ℕ}
    (hk₀ : k₀ ≤ P.val.steps.length) (hbelow : (P.val.vertex k₀).2 < (P.val.vertex k₀).1)
    (hfirst : ∀ j < k₀, (P.val.vertex j).1 ≤ (P.val.vertex j).2) :
    (notIsUpperEquiv hA hE P).steps = P.val.steps.take k₀ ++ (P.val.steps.drop k₀).map (!·) :=
  reflectSteps_eq_take_append_map P.val.steps hk₀ hbelow hfirst

end LatticePath

private theorem upperLatticePathCount_add_chooseInt {A E : ℤ × ℤ} {n : ℕ}
    (hn : (n : ℤ) = E.2 - A.2 + (E.1 - A.1)) (hA : A.1 ≤ A.2) (hE : E.1 ≤ E.2 + 1) :
    upperLatticePathCount A E + n.chooseInt (E.1 - A.2 - 1) = n.chooseInt (E.1 - A.1) := by
  have hsum := Fintype.card_congr (Equiv.sumCompl (@LatticePath.IsUpper A E))
  rw [Fintype.card_sum] at hsum
  have hu : Fintype.card { a : LatticePath A E // a.IsUpper } = upperLatticePathCount A E :=
    Fintype.card_congr (Equiv.refl _)
  have hrefl := Fintype.card_congr (LatticePath.notIsUpperEquiv hA hE)
  have hc1 := LatticePath.card_eq_chooseInt (A := A) (E := E) hn
  have hc2 := LatticePath.card_eq_chooseInt (A := A) (E := (E.2 + 1, E.1 - 1)) (n := n)
    (by dsimp only; omega)
  have hsymm : n.chooseInt (E.2 + 1 - A.1) = n.chooseInt (E.1 - A.2 - 1) := by
    rw [← Nat.chooseInt_symm n (E.1 - A.2 - 1)]
    congr 1; omega
  dsimp only at hc2
  omega

/-- **Ballot formula** (`ℕ` form): for `A.1 ≤ A.2`, `E.1 ≤ E.2 + 1`, and
`(n : ℤ) = (E.2 - A.2) + (E.1 - A.1)`, the number of upper East--North lattice paths from `A` to
`E` equals `n.chooseInt (E.1 - A.1) - n.chooseInt (E.1 - A.2 - 1)`. -/
theorem upperLatticePathCount_eq_sub {A E : ℤ × ℤ} {n : ℕ}
    (hn : (n : ℤ) = E.2 - A.2 + (E.1 - A.1)) (hA : A.1 ≤ A.2) (hE : E.1 ≤ E.2 + 1) :
    upperLatticePathCount A E = n.chooseInt (E.1 - A.1) - n.chooseInt (E.1 - A.2 - 1) := by
  have h := upperLatticePathCount_add_chooseInt hn hA hE
  omega

/-- **Ballot formula** (`ℤ`-cast form): for `A.1 ≤ A.2`, `E.1 ≤ E.2 + 1`, and
`(n : ℤ) = (E.2 - A.2) + (E.1 - A.1)`, `(upperLatticePathCount A E : ℤ)` equals the integer
difference `(n.chooseInt (E.1 - A.1) : ℤ) - (n.chooseInt (E.1 - A.2 - 1) : ℤ)`. -/
theorem natCast_upperLatticePathCount_eq_sub {A E : ℤ × ℤ} {n : ℕ}
    (hn : (n : ℤ) = E.2 - A.2 + (E.1 - A.1)) (hA : A.1 ≤ A.2) (hE : E.1 ≤ E.2 + 1) :
    (upperLatticePathCount A E : ℤ) =
      (n.chooseInt (E.1 - A.1) : ℤ) - (n.chooseInt (E.1 - A.2 - 1) : ℤ) := by
  have h := upperLatticePathCount_add_chooseInt hn hA hE
  omega

/-- Displacement-coordinate ballot formula (`ℕ` form): for `x₁ ≤ y₁` and `x₁ + β ≤ y₁ + α`,
$\mathrm{P}_{(x_1, y_1)}^{(x_1 + \beta, y_1 + \alpha)}
  = \binom{\alpha + \beta}{\beta} - \binom{\alpha + \beta}{\beta - (y_1 - x_1) - 1}$. -/
theorem upperLatticePathCount_add_natCast {x₁ y₁ : ℤ} {α β : ℕ}
    (hxy₁ : x₁ ≤ y₁) (hxy₂ : x₁ + (β : ℤ) ≤ y₁ + (α : ℤ)) :
    upperLatticePathCount (x₁, y₁) (x₁ + β, y₁ + α) =
      (α + β).choose β - (α + β).chooseInt ((β : ℤ) - (y₁ - x₁) - 1) := by
  rw [upperLatticePathCount_eq_sub (n := α + β) (by dsimp only; omega) hxy₁ (by dsimp only; omega)]
  dsimp only
  rw [add_sub_cancel_left, Nat.chooseInt_natCast, show x₁ + (β : ℤ) - y₁ - 1 =
    (β : ℤ) - (y₁ - x₁) - 1 by ring]

/-- Displacement-coordinate ballot formula (`ℤ`-cast form): for `x₁ ≤ y₁` and `x₁ + β ≤ y₁ + α`,
$(\mathrm{P}_{(x_1, y_1)}^{(x_1 + \beta, y_1 + \alpha)} : \mathbb{Z})
  = \binom{\alpha + \beta}{\beta} - \binom{\alpha + \beta}{\beta - (y_1 - x_1) - 1}$. -/
theorem natCast_upperLatticePathCount_add_natCast {x₁ y₁ : ℤ} {α β : ℕ}
    (hxy₁ : x₁ ≤ y₁) (hxy₂ : x₁ + (β : ℤ) ≤ y₁ + (α : ℤ)) :
    (upperLatticePathCount (x₁, y₁) (x₁ + β, y₁ + α) : ℤ) =
      ((α + β).choose β : ℤ) - ((α + β).chooseInt ((β : ℤ) - (y₁ - x₁) - 1) : ℤ) := by
  rw [natCast_upperLatticePathCount_eq_sub (n := α + β) (by dsimp only; omega) hxy₁
    (by dsimp only; omega)]
  dsimp only
  rw [add_sub_cancel_left, Nat.chooseInt_natCast, show x₁ + (β : ℤ) - y₁ - 1 =
    (β : ℤ) - (y₁ - x₁) - 1 by ring]

/-- Catalan specialization: the number of upper East--North lattice paths from `(0, 0)` to `(k, k)`
equals `catalan k`. -/
theorem upperLatticePathCount_zero_natCast (k : ℕ) :
    upperLatticePathCount (0, 0) (k, k) = catalan k := by
  have h := upperLatticePathCount_add_natCast (x₁ := 0) (y₁ := 0) (α := k) (β := k) le_rfl le_rfl
  simp only [zero_add, sub_zero] at h
  rw [h]
  simp_rw [← two_mul]
  cases k with
  | zero =>
    simp [Nat.chooseInt_of_neg 0 (show (-1 : ℤ) < 0 by omega)]
  | succ m =>
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, Nat.chooseInt_natCast]
    have habs : (2 * (m + 1)).choose (m + 1) * (m + 1) = (2 * (m + 1)).choose m * (m + 2) := by
      simpa [show 2 * (m + 1) - m = m + 2 by omega] using
        Nat.choose_succ_right_eq (2 * (m + 1)) m
    have hcat := succ_mul_catalan_eq_centralBinom (m + 1)
    rw [Nat.centralBinom_eq_two_mul_choose] at hcat
    apply Nat.eq_of_mul_eq_mul_right (show 0 < m + 2 by omega)
    rw [Nat.sub_mul, ← habs, show m + 2 = (m + 1) + 1 by rfl, Nat.mul_succ,
      Nat.add_sub_cancel_left, mul_comm (catalan (m + 1)) (m + 1 + 1), hcat]

/-- Sharpness of the hypothesis `E.1 ≤ E.2 + 1` in `natCast_upperLatticePathCount_eq_sub`: at
`A = (0, 0)` and `E = (2, 0)` (`E.1 = 2 > 1 = E.2 + 1`), `upperLatticePathCount (0, 0) (2, 0) = 0`,
whereas `(2 : ℕ).chooseInt 2 - (2 : ℕ).chooseInt 1 = -1` in `ℤ`. -/
theorem natCast_upperLatticePathCount_ne_sub_two_zero :
    (upperLatticePathCount (0, 0) (2, 0) : ℤ) ≠
      ((2 : ℕ).chooseInt 2 : ℤ) - ((2 : ℕ).chooseInt 1 : ℤ) := by
  have h0 : upperLatticePathCount (0, 0) (2, 0) = 0 :=
    upperLatticePathCount_eq_zero_of_not (by omega)
  have h2 : (2 : ℕ).chooseInt 2 = 1 := Nat.chooseInt_natCast 2 2
  have h1 : (2 : ℕ).chooseInt 1 = 2 := Nat.chooseInt_natCast 2 1
  rw [h0, h2, h1]
  omega

/-- Concrete off-diagonal evaluation witness: $\mathrm{P}_{(1, 2)}^{(4, 5)} = 14$. -/
theorem upperLatticePathCount_one_two_four_five :
    upperLatticePathCount (1, 2) (4, 5) = 14 := by
  have h := upperLatticePathCount_add_natCast (x₁ := 1) (y₁ := 2) (α := 3) (β := 3)
    (by omega) (by omega)
  norm_num at h
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, Nat.chooseInt_natCast] at h
  simpa [Nat.choose] using h

end PaperLib.CylindricPartition

/-! ### The $\pi/4$-Rotation Bijection with Dyck Words -/

namespace DyckStep

/-- Map a `DyckStep` to an East--North boolean step via $\pi/4$ rotation: `U ↦ true` (North) and
`D ↦ false` (East). -/
def toUpperBool : DyckStep → Bool
  | U => true
  | D => false

/-- Inverse map from East--North boolean steps to `DyckStep`: `true ↦ U` and `false ↦ D`. -/
def ofUpperBool : Bool → DyckStep
  | true => U
  | false => D

/-- Definitional expansion of `DyckStep.toUpperBool`. -/
theorem toUpperBool_def (s : DyckStep) :
    s.toUpperBool = match s with | U => true | D => false := by cases s <;> rfl

/-- Definitional expansion of `DyckStep.ofUpperBool`. -/
theorem ofUpperBool_def (b : Bool) : ofUpperBool b = if b then U else D := by cases b <;> rfl

@[simp, grind =] theorem toUpperBool_U : U.toUpperBool = true := rfl

@[simp, grind =] theorem toUpperBool_D : D.toUpperBool = false := rfl

@[simp, grind =] theorem ofUpperBool_true : ofUpperBool true = U := rfl

@[simp, grind =] theorem ofUpperBool_false : ofUpperBool false = D := rfl

@[simp, grind =] theorem ofUpperBool_toUpperBool (s : DyckStep) : ofUpperBool s.toUpperBool = s :=
  by cases s <;> rfl

@[simp, grind =] theorem toUpperBool_ofUpperBool (b : Bool) : (ofUpperBool b).toUpperBool = b :=
  by cases b <;> rfl

/-- `DyckStep.toUpperBool` is injective. -/
theorem toUpperBool_injective : Function.Injective toUpperBool :=
  Function.LeftInverse.injective ofUpperBool_toUpperBool

/-- `DyckStep.ofUpperBool` is injective. -/
theorem ofUpperBool_injective : Function.Injective ofUpperBool :=
  Function.LeftInverse.injective toUpperBool_ofUpperBool

end DyckStep

namespace DyckWord

private theorem count_false_map_toUpperBool (l : List DyckStep) :
    (l.map DyckStep.toUpperBool).count false = l.count DyckStep.D := by
  induction l with | nil => rfl | cons a t ih => cases a <;> simp [ih]

private theorem count_true_map_toUpperBool (l : List DyckStep) :
    (l.map DyckStep.toUpperBool).count true = l.count DyckStep.U := by
  induction l with | nil => rfl | cons a t ih => cases a <;> simp [ih]

private theorem count_D_map_ofUpperBool (l : List Bool) :
    (l.map DyckStep.ofUpperBool).count DyckStep.D = l.count false := by
  induction l with | nil => rfl | cons b t ih => cases b <;> simp [ih]

private theorem count_U_map_ofUpperBool (l : List Bool) :
    (l.map DyckStep.ofUpperBool).count DyckStep.U = l.count true := by
  induction l with | nil => rfl | cons b t ih => cases b <;> simp [ih]

/-- Canonical $\pi/4$-rotation bijection between Dyck words of semilength `k` and upper East--North
lattice paths from `(0, 0)` to `(k, k)`, mapping `U ↦ North` (`true`) and `D ↦ East` (`false`). -/
def equivUpperLatticePath (k : ℕ) :
    { p : DyckWord // p.semilength =
      k } ≃ PaperLib.CylindricPartition.UpperLatticePath (0, 0) (k, k) where
  toFun p :=
    ⟨⟨p.val.toList.map DyckStep.toUpperBool, by
        have hU : p.val.toList.count DyckStep.U = k := p.property
        have hD : p.val.toList.count DyckStep.D = k :=
            p.val.semilength_eq_count_D.symm.trans p.property
        ext <;> simp [PaperLib.CylindricPartition.endPoint_def, count_false_map_toUpperBool,
          count_true_map_toUpperBool, hU, hD]⟩,
     fun i _ ↦ by
       rw [PaperLib.CylindricPartition.LatticePath.vertex_def, ← List.map_take]
       simp only [PaperLib.CylindricPartition.endPoint_def, zero_add, count_false_map_toUpperBool,
         count_true_map_toUpperBool]
       exact Nat.cast_le.mpr (p.val.count_D_le_count_U i)⟩
  invFun P :=
    ⟨⟨P.val.steps.map DyckStep.ofUpperBool,
      by
        have hcf := P.val.count_false; have hct := P.val.count_true
        rw [count_U_map_ofUpperBool, count_D_map_ofUpperBool]; omega,
      fun i ↦ by
        rw [← List.map_take, count_D_map_ofUpperBool, count_U_map_ofUpperBool]
        by_cases hi : i ≤ P.val.steps.length
        · have hP := P.property i hi
          rw [PaperLib.CylindricPartition.LatticePath.vertex_def] at hP
          simpa only [PaperLib.CylindricPartition.endPoint_def, zero_add, Nat.cast_le] using hP
        · rw [List.take_of_length_le (by omega), ← List.take_length (l := P.val.steps)]
          have hP := P.property P.val.steps.length le_rfl
          rw [PaperLib.CylindricPartition.LatticePath.vertex_def] at hP
          simpa only [PaperLib.CylindricPartition.endPoint_def, zero_add, Nat.cast_le] using hP⟩,
     by
       change (P.val.steps.map DyckStep.ofUpperBool).count DyckStep.U = k
       have hct := P.val.count_true; rw [count_U_map_ofUpperBool]; omega⟩
  left_inv _ := Subtype.ext <| DyckWord.ext <| by simp [List.map_map, Function.comp_def]
  right_inv _ := Subtype.ext <| PaperLib.CylindricPartition.LatticePath.ext <| by
    simp [List.map_map, Function.comp_def]

@[simp, grind =]
theorem equivUpperLatticePath_steps (k : ℕ) (p : { p : DyckWord // p.semilength = k }) :
    (equivUpperLatticePath k p).val.steps = p.val.toList.map DyckStep.toUpperBool := rfl

@[simp, grind =]
theorem equivUpperLatticePath_symm_toList (k : ℕ)
    (P : PaperLib.CylindricPartition.UpperLatticePath (0, 0) (k, k)) :
    ((equivUpperLatticePath k).symm P).val.toList = P.val.steps.map DyckStep.ofUpperBool := rfl

/-- Every path in the image of `DyckWord.equivUpperLatticePath k` has step length `2 * k`. -/
theorem length_steps_equivUpperLatticePath (k : ℕ) (p : { p : DyckWord // p.semilength = k }) :
    (equivUpperLatticePath k p).val.steps.length = 2 * k := by
  rw [equivUpperLatticePath_steps, List.length_map, ← p.val.two_mul_semilength_eq_length,
      p.property]

/-- Subword fall-to-East-step preservation: the number of East (`false`) steps in any contiguous
subword `(drop s).take m` of `equivUpperLatticePath k p` equals the number of down-steps `D` in the
corresponding contiguous subword of `p`. -/
theorem count_false_take_drop_equivUpperLatticePath (k : ℕ)
    (p : { p : DyckWord // p.semilength = k }) (s m : ℕ) :
    (((equivUpperLatticePath k p).val.steps.drop s).take m).count false =
      ((p.val.toList.drop s).take m).count DyckStep.D := by
  rw [equivUpperLatticePath_steps, ← List.map_drop, ← List.map_take, count_false_map_toUpperBool]

/-- Subword rise-to-North-step preservation: the number of North (`true`) steps in any contiguous
subword `(drop s).take m` of `equivUpperLatticePath k p` equals the number of up-steps `U` in the
corresponding contiguous subword of `p`. -/
theorem count_true_take_drop_equivUpperLatticePath (k : ℕ)
    (p : { p : DyckWord // p.semilength = k }) (s m : ℕ) :
    (((equivUpperLatticePath k p).val.steps.drop s).take m).count true =
      ((p.val.toList.drop s).take m).count DyckStep.U := by
  rw [equivUpperLatticePath_steps, ← List.map_drop, ← List.map_take, count_true_map_toUpperBool]

end DyckWord

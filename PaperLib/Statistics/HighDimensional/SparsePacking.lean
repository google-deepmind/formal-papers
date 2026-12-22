module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Sparse Alphabet Hamming Packings and Binomial Ratio Bounds

Combinatorial cardinality formulas, Hamming-ball volume bounds, greedy Gilbert–Varshamov
packings, sharp binomial and alphabet ratio inequalities (with sharpness counterexamples), and
non-asymptotic logarithmic packing-number lower bounds for $s$-sparse vectors over the finite
$(N + 1)$-letter alphabet $\{0, 1, \dots, N\}^d$.

## Main declarations

- `ProbabilityTheory.sparseVectors`, `sparseVectors_def`, `mem_sparseVectors`,
  `sparseVectors_zero_middle`, `sparseVectors_eq_empty_of_lt`, `card_sparseVectors`,
  `sparseVectors_nonempty_iff`: $s$-sparse alphabet vectors in `Fin d → Fin (N + 1)` and exact
  cardinality $\binom{d}{s} N^s$.
- `ProbabilityTheory.sparseHammingBall`, `sparseHammingBall_def`, `mem_sparseHammingBall`,
  `self_mem_sparseHammingBall`, `sparseHammingBall_subset_sparseVectors`,
  `card_sparseHammingBall_le`: sparse Hamming balls and the volume bound $\binom{d}{r}(N + 1)^r$.
- `ProbabilityTheory.exists_maximal_separated_subset_card_ge`,
  `exists_sparsePacking_card_mul_ge`, `exists_sparsePacking_card_ge_div`: abstract greedy
  Gilbert–Varshamov packing theorem and sparse alphabet specializations.
- `ProbabilityTheory.choose_le_exp_mul_div_pow`,
  `choose_mul_pow_le_choose_mul_pow_add_one`,
  `choose_div_choose_ge_pow_add_one`, `choose_div_choose_ge_pow`, `choose_div_choose_half_ge`,
  `choose_div_choose_half_ge_of_two_mul_le`, `not_choose_div_choose_half_ge_two_mul_witness`,
  `not_div_succ_pow_ge_one`, `pow_div_succ_pow_ge`: sharp binomial/alphabet ratio inequalities and
  sharpness counterexamples.
- `ProbabilityTheory.exists_sparsePacking_log_card_ge_of_le`, `exists_sparsePacking_log_card_ge`,
  `exists_sparsePacking_log_card_ge_of_ge_four`: logarithmic cardinality lower bounds.
- `ProbabilityTheory.card_sparseVectors_witness_four_two_two`,
  `exists_sparsePacking_witness_four_two_two`, `not_exists_sparsePacking_witness_two_one_one`:
  nontrivial positive and impossibility witnesses.
-/

public section

open Finset

namespace ProbabilityTheory

/-! ### 1. Sparse alphabet vectors and exact cardinality -/

section SparseVectors

/-- The finite set of $s$-sparse vectors in `Fin d → Fin (N + 1)`, i.e., words over
$\{0, 1, \dots, N\}$ of exact Hamming weight `s`. -/
def sparseVectors (d s N : ℕ) : Finset (Fin d → Fin (N + 1)) :=
  Finset.univ.filter fun u ↦ hammingNorm u = s

/-- Definitional expansion of `ProbabilityTheory.sparseVectors`. -/
theorem sparseVectors_def (d s N : ℕ) :
    sparseVectors d s N = Finset.univ.filter fun u ↦ hammingNorm u = s := by rfl

/-- Membership characterization of `ProbabilityTheory.sparseVectors`. -/
@[simp, grind =]
theorem mem_sparseVectors {d s N : ℕ} {u : Fin d → Fin (N + 1)} :
    u ∈ sparseVectors d s N ↔ hammingNorm u = s := by
  simp [sparseVectors_def]

/-- The $0$-sparse vectors consist solely of the zero vector. -/
@[simp]
theorem sparseVectors_zero_middle (d N : ℕ) : sparseVectors d 0 N = {0} := by
  ext u; simp [hammingNorm_eq_zero]

/-- No vector in `Fin d → Fin (N + 1)` has Hamming weight strictly exceeding `d`. -/
theorem sparseVectors_eq_empty_of_lt {d s N : ℕ} (h : d < s) : sparseVectors d s N = ∅ := by
  ext u
  simp only [mem_sparseVectors, notMem_empty, iff_false]
  intro hu
  have hle : hammingNorm u ≤ d := by
    simpa [Fintype.card_fin] using (hammingNorm_le_card_fintype (x := u))
  omega

/-- Exact cardinality of the set of $s$-sparse vectors over `Fin (N + 1)`:
`(sparseVectors d s N).card = d.choose s * N ^ s`. -/
theorem card_sparseVectors (d s N : ℕ) : (sparseVectors d s N).card = d.choose s * N ^ s := by
  let supp : (Fin d → Fin (N + 1)) → Finset (Fin d) := fun u ↦ univ.filter fun j ↦ u j ≠ 0
  have hmaps : ∀ u ∈ sparseVectors d s N, supp u ∈ powersetCard s (univ : Finset (Fin d)) :=
    fun u hu ↦ mem_powersetCard.mpr
      ⟨subset_univ _, by simpa [supp, hammingNorm] using (mem_sparseVectors.mp hu)⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ S ∈ powersetCard s (univ : Finset (Fin d)),
      ((sparseVectors d s N).filter fun u ↦ supp u = S).card = N ^ s := by
    intro S hS
    rw [mem_powersetCard] at hS
    have hbij : ((sparseVectors d s N).filter fun u ↦ supp u = S).card =
        (univ : Finset (S → Fin N)).card := by
      symm
      refine card_bij
        (fun (g : S → Fin N) _ j ↦ if hj : j ∈ S then (g ⟨j, hj⟩).succ else 0) ?_ ?_ ?_
      · intro g _
        have hsupp : supp (fun j ↦ if hj : j ∈ S then (g ⟨j, hj⟩).succ else 0) = S := by
          ext j; by_cases hj : j ∈ S <;> simp [supp, hj]
        rw [mem_filter, mem_sparseVectors]
        exact ⟨by simpa [hammingNorm, supp, hsupp] using hS.2, hsupp⟩
      · intro g₁ _ g₂ _ heq
        funext ⟨j, hj⟩
        have hval := congrFun heq j
        simp only [hj, ↓reduceDIte] at hval
        exact Fin.succ_injective _ hval
      · intro u hu
        have hu_supp : ∀ j, u j ≠ 0 ↔ j ∈ S := fun j ↦ by
          simpa [supp] using Finset.ext_iff.mp (mem_filter.mp hu).2 j
        refine ⟨fun ⟨j, hj⟩ ↦ (u j).pred ((hu_supp j).mpr hj), mem_univ _, ?_⟩
        funext j
        by_cases hj : j ∈ S
        · simp [hj]
        · simp [hj, not_ne_iff.mp fun hne ↦ hj ((hu_supp j).mp hne)]
    rw [hbij, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hS.2]
  rw [sum_congr rfl hfiber, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Characterization of nonemptiness of `ProbabilityTheory.sparseVectors`. -/
theorem sparseVectors_nonempty_iff {d s N : ℕ} :
    (sparseVectors d s N).Nonempty ↔ s ≤ d ∧ (s = 0 ∨ 1 ≤ N) := by
  rw [← card_pos, card_sparseVectors, Nat.pos_iff_ne_zero, mul_ne_zero_iff]
  constructor
  · rintro ⟨hc, hp⟩
    refine ⟨by by_contra hlt; exact hc (Nat.choose_eq_zero_of_lt (by omega)), ?_⟩
    by_cases hs : s = 0
    · exact Or.inl hs
    · right; by_contra hN; exact hp (by rw [show N = 0 by omega, zero_pow hs])
  · rintro ⟨hsd, rfl | hN⟩
    · simp
    · exact ⟨(Nat.choose_pos hsd).ne', (Nat.pow_pos (by omega)).ne'⟩

end SparseVectors

/-! ### 2. Sparse Hamming ball and volume upper bound -/

section SparseHammingBall

/-- The sparse Hamming ball of radius `r` around `u`: all `s`-sparse vectors in
`Fin d → Fin (N + 1)` at Hamming distance at most `r` from `u`. -/
def sparseHammingBall (d s N : ℕ) (u : Fin d → Fin (N + 1)) (r : ℕ) :
    Finset (Fin d → Fin (N + 1)) :=
  (sparseVectors d s N).filter fun v ↦ hammingDist u v ≤ r

/-- Definitional expansion of `ProbabilityTheory.sparseHammingBall`. -/
theorem sparseHammingBall_def (d s N : ℕ) (u : Fin d → Fin (N + 1)) (r : ℕ) :
    sparseHammingBall d s N u r =
      (sparseVectors d s N).filter fun v ↦ hammingDist u v ≤ r := by rfl

/-- Membership characterization of `ProbabilityTheory.sparseHammingBall`. -/
@[simp, grind =]
theorem mem_sparseHammingBall {d s N r : ℕ} {u v : Fin d → Fin (N + 1)} :
    v ∈ sparseHammingBall d s N u r ↔ hammingNorm v = s ∧ hammingDist u v ≤ r := by
  simp [sparseHammingBall_def]

/-- Every `s`-sparse vector lies in its own sparse Hamming ball of any radius `r`. -/
theorem self_mem_sparseHammingBall {d s N r : ℕ} {u : Fin d → Fin (N + 1)}
    (hu : u ∈ sparseVectors d s N) : u ∈ sparseHammingBall d s N u r := by
  rw [mem_sparseHammingBall]
  exact ⟨mem_sparseVectors.mp hu, by simp⟩

/-- A sparse Hamming ball is a subset of `ProbabilityTheory.sparseVectors`. -/
theorem sparseHammingBall_subset_sparseVectors {d s N r : ℕ} {u : Fin d → Fin (N + 1)} :
    sparseHammingBall d s N u r ⊆ sparseVectors d s N := by
  rw [sparseHammingBall_def]; exact filter_subset _ _

/-- Uniform Hamming-ball volume upper bound: for every `r ≤ d` and every center `u`, the sparse
Hamming ball of radius `r` contains at most `d.choose r * (N + 1) ^ r` vectors. -/
theorem card_sparseHammingBall_le {d s N r : ℕ} (hr : r ≤ d) (u : Fin d → Fin (N + 1)) :
    (sparseHammingBall d s N u r).card ≤ d.choose r * (N + 1) ^ r := by
  let fiber : Finset (Fin d) → Finset (Fin d → Fin (N + 1)) :=
    fun E ↦ univ.filter fun v ↦ ∀ j ∉ E, v j = u j
  have hsub : sparseHammingBall d s N u r ⊆
      (powersetCard r (univ : Finset (Fin d))).biUnion fiber := by
    intro v hv
    let D : Finset (Fin d) := univ.filter fun j ↦ u j ≠ v j
    have hD_card : D.card ≤ r := by simpa [D, hammingDist] using (mem_sparseHammingBall.mp hv).2
    obtain ⟨E, hDE, hE_card⟩ := exists_superset_card_eq hD_card (by simpa using hr)
    refine mem_biUnion.mpr ⟨E, mem_powersetCard.mpr ⟨subset_univ _, hE_card⟩,
      mem_filter.mpr ⟨mem_univ _, fun j hj ↦ ?_⟩⟩
    have hne : ¬ u j ≠ v j := by simpa [D] using (fun h ↦ hj (hDE h))
    exact (not_ne_iff.mp hne).symm
  have hcard_fiber : ∀ E ∈ powersetCard r (univ : Finset (Fin d)),
      (fiber E).card = (N + 1) ^ r := by
    intro E hE
    rw [mem_powersetCard] at hE
    have hbij : (fiber E).card = (univ : Finset (E → Fin (N + 1))).card := by
      symm
      refine card_bij
        (fun (g : E → Fin (N + 1)) _ j ↦ if hj : j ∈ E then g ⟨j, hj⟩ else u j) ?_ ?_ ?_
      · exact fun g _ ↦ mem_filter.mpr ⟨mem_univ _, fun j hj ↦ by simp [hj]⟩
      · intro g₁ _ g₂ _ heq; funext ⟨j, hj⟩; simpa [hj] using congrFun heq j
      · intro v hv
        refine ⟨fun ⟨j, hj⟩ ↦ v j, mem_univ _, ?_⟩
        funext j; by_cases hj : j ∈ E
        · simp [hj]
        · simp [hj, (mem_filter.mp hv).2 j hj]
    rw [hbij, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hE.2]
  calc
    (sparseHammingBall d s N u r).card
        ≤ ((powersetCard r (univ : Finset (Fin d))).biUnion fiber).card := card_le_card hsub
    _ ≤ ∑ E ∈ powersetCard r (univ : Finset (Fin d)), (fiber E).card := card_biUnion_le
    _ = ∑ _E ∈ powersetCard r (univ : Finset (Fin d)), (N + 1) ^ r := sum_congr rfl hcard_fiber
    _ = d.choose r * (N + 1) ^ r := by
      rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

end SparseHammingBall

/-! ### 3. General greedy Gilbert–Varshamov packing theorem -/

section GilbertVarshamov

/-- Abstract greedy Gilbert–Varshamov packing bound on a finite set `U` equipped with a reflexive,
symmetric $\mathbb{N}$-valued distance `dist`: if every closed `r`-ball inside `U` has cardinality
at most `B`, then `U` contains an `r`-separated subset `A` satisfying `U.card ≤ A.card * B`. -/
theorem exists_maximal_separated_subset_card_ge {α : Type*} (U : Finset α) (dist : α → α → ℕ)
    (hrefl : ∀ u ∈ U, dist u u = 0) (hsym : ∀ u ∈ U, ∀ v ∈ U, dist u v = dist v u) (r B : ℕ)
    (hball : ∀ u ∈ U, (U.filter fun v ↦ dist u v ≤ r).card ≤ B) :
    ∃ A : Finset α, A ⊆ U ∧ (∀ u ∈ A, ∀ v ∈ A, u ≠ v → r < dist u v) ∧
      U.card ≤ A.card * B := by
  classical
  let sep : Finset (Finset α) :=
    U.powerset.filter fun A ↦ ∀ u ∈ A, ∀ v ∈ A, u ≠ v → r < dist u v
  obtain ⟨A, hA_mem, hA_max⟩ := exists_max_image sep Finset.card ⟨∅, by simp [sep]⟩
  have hA_sub : A ⊆ U := mem_powerset.mp (mem_filter.mp hA_mem).1
  have hA_sep : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → r < dist u v := (mem_filter.mp hA_mem).2
  refine ⟨A, hA_sub, hA_sep, ?_⟩
  have hcov : U ⊆ A.biUnion fun u ↦ U.filter fun v ↦ dist u v ≤ r := by
    intro v hv; rw [mem_biUnion]
    by_cases hvA : v ∈ A
    · exact ⟨v, hvA, mem_filter.mpr ⟨hv, by rw [hrefl v hv]; exact Nat.zero_le r⟩⟩
    · have hnotsep : ¬ (∀ x ∈ insert v A, ∀ y ∈ insert v A, x ≠ y → r < dist x y) := fun hsep' ↦ by
        have hle := hA_max (insert v A)
          (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hv, hA_sub⟩), hsep'⟩)
        rw [card_insert_of_notMem hvA] at hle; omega
      push Not at hnotsep
      obtain ⟨x, hx, y, hy, hxy, hle⟩ := hnotsep
      rw [mem_insert] at hx hy
      rcases hx with rfl | hxA <;> rcases hy with rfl | hyA
      · exact absurd rfl hxy
      · exact ⟨y, hyA, mem_filter.mpr ⟨hv, by rwa [hsym y (hA_sub hyA) x hv]⟩⟩
      · exact ⟨x, hxA, mem_filter.mpr ⟨hv, hle⟩⟩
      · exact absurd hle (not_le_of_gt (hA_sep x hxA y hyA hxy))
  calc U.card ≤ (A.biUnion fun u ↦ U.filter fun v ↦ dist u v ≤ r).card := card_le_card hcov
    _ ≤ ∑ u ∈ A, (U.filter fun v ↦ dist u v ≤ r).card := card_biUnion_le
    _ ≤ ∑ _u ∈ A, B := sum_le_sum fun u hu ↦ hball u (hA_sub hu)
    _ = A.card * B := by rw [sum_const, smul_eq_mul]

/-- Gilbert–Varshamov packing bound for `s`-sparse alphabet vectors (multiplicative `ℕ` form):
for every `r ≤ d`, there exists an `r`-separated subset `A ⊆ sparseVectors d s N` satisfying
`d.choose s * N ^ s ≤ A.card * (d.choose r * (N + 1) ^ r)`. -/
theorem exists_sparsePacking_card_mul_ge {d s N r : ℕ} (hr : r ≤ d) :
    ∃ A : Finset (Fin d → Fin (N + 1)), A ⊆ sparseVectors d s N ∧
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → r < hammingDist u v) ∧
      d.choose s * N ^ s ≤ A.card * (d.choose r * (N + 1) ^ r) := by
  obtain ⟨A, hsub, hsep, hcard⟩ := exists_maximal_separated_subset_card_ge (sparseVectors d s N)
    hammingDist (fun u _ ↦ hammingDist_self u) (fun u _ v _ ↦ hammingDist_comm u v) r
    (d.choose r * (N + 1) ^ r)
    (fun u _ ↦ by simpa only [← sparseHammingBall_def] using card_sparseHammingBall_le hr u)
  rw [card_sparseVectors] at hcard
  exact ⟨A, hsub, hsep, hcard⟩

/-- Gilbert–Varshamov packing bound for `s`-sparse alphabet vectors (real division form):
when `r ≤ d`, `s ≤ d`, and `1 ≤ N`, the packing `A` is nonempty and satisfies
`(d.choose s : ℝ) / (d.choose r : ℝ) * ((N : ℝ) ^ s / (N + 1 : ℝ) ^ r) ≤ A.card`. -/
theorem exists_sparsePacking_card_ge_div {d s N r : ℕ} (hr : r ≤ d) (hs : s ≤ d) (hN : 1 ≤ N) :
    ∃ A : Finset (Fin d → Fin (N + 1)), A ⊆ sparseVectors d s N ∧
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → r < hammingDist u v) ∧ A.Nonempty ∧
      (d.choose s : ℝ) / (d.choose r : ℝ) * ((N : ℝ) ^ s / (N + 1 : ℝ) ^ r) ≤ (A.card : ℝ) := by
  obtain ⟨A, hsub, hsep, hcard⟩ := exists_sparsePacking_card_mul_ge (s := s) (N := N) hr
  have hA_ne : A.Nonempty := card_pos.mp <| by
    by_contra h0
    have hpos : 0 < d.choose s * N ^ s := Nat.mul_pos (Nat.choose_pos hs) (Nat.pow_pos (by omega))
    rw [show A.card = 0 by omega, zero_mul] at hcard; omega
  have hcr_r : (0 : ℝ) < d.choose r := by exact_mod_cast Nat.choose_pos hr
  refine ⟨A, hsub, hsep, hA_ne, ?_⟩
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hcr_r (by positivity))]
  exact_mod_cast hcard

end GilbertVarshamov

/-! ### 4. Binomial and alphabet ratio bounds and sharpness counterexamples -/

section BinomialAndAlphabetBounds

/-- Exponential-ratio binomial upper bound: for every `d : ℕ` and `1 ≤ s`,
`(d.choose s : ℝ) ≤ (Real.exp 1 * d / s) ^ s`. -/
theorem choose_le_exp_mul_div_pow {d s : ℕ} (hs : 1 ≤ s) :
    (d.choose s : ℝ) ≤ ((Real.exp 1 * (d : ℝ)) / (s : ℝ)) ^ s := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hdesc : (s.factorial : ℝ) * (d.choose s : ℝ) ≤ (d : ℝ) ^ s := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose d s ▸ Nat.descFactorial_le_pow d s)
  have hexp : (s : ℝ) ^ s ≤ (Real.exp 1) ^ s * (s.factorial : ℝ) := by
    have h1 := (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos s)).mp
      (Real.pow_div_factorial_le_exp (x := (s : ℝ)) (le_of_lt hs_pos) s)
    rwa [show Real.exp (s : ℝ) = (Real.exp 1) ^ s by
      rw [← mul_one (s : ℝ), Real.exp_natCast_mul]] at h1
  rw [div_pow, le_div_iff₀ (by positivity), mul_pow]
  calc (d.choose s : ℝ) * (s : ℝ) ^ s
      ≤ (d.choose s : ℝ) * ((Real.exp 1) ^ s * (s.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.exp 1) ^ s * ((s.factorial : ℝ) * (d.choose s : ℝ)) := by ring
    _ ≤ (Real.exp 1) ^ s * (d : ℝ) ^ s := mul_le_mul_of_nonneg_left hdesc (by positivity)

/-- Pure-`ℕ` binomial ratio inequality: for `r ≤ s ≤ d`,
`d.choose r * (d - s + 1) ^ (s - r) ≤ d.choose s * s ^ (s - r)`. -/
theorem choose_mul_pow_le_choose_mul_pow_add_one {d s r : ℕ} (hr : r ≤ s) (hs : s ≤ d) :
    d.choose r * (d - s + 1) ^ (s - r) ≤ d.choose s * s ^ (s - r) := by
  have haux : ∀ m : ℕ, r + m ≤ s → d.choose r * (d - s + 1) ^ m ≤ d.choose (r + m) * s ^ m := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hsucc : d.choose (r + m + 1) * (r + m + 1) = d.choose (r + m) * (d - (r + m)) := by
        simpa [add_assoc] using Nat.choose_succ_right_eq d (r + m)
      calc d.choose r * (d - s + 1) ^ (m + 1)
          = d.choose r * (d - s + 1) ^ m * (d - s + 1) := by rw [pow_succ, mul_assoc]
        _ ≤ d.choose (r + m) * s ^ m * (d - s + 1) := Nat.mul_le_mul_right _ (ih (by omega))
        _ = d.choose (r + m) * (d - s + 1) * s ^ m := by ac_rfl
        _ ≤ d.choose (r + m) * (d - (r + m)) * s ^ m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = d.choose (r + m + 1) * (r + m + 1) * s ^ m := by rw [hsucc]
        _ ≤ d.choose (r + m + 1) * s * s ^ m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
        _ = d.choose (r + (m + 1)) * s ^ (m + 1) := by rw [pow_succ, ← add_assoc]; ac_rfl
  simpa [Nat.add_sub_of_le hr] using haux (s - r) (by omega)

/-- Sharp real binomial ratio lower bound with `+ 1`: for `r ≤ s ≤ d` and `0 < s`,
`(((d - s + 1 : ℕ) : ℝ) / s) ^ (s - r) ≤ (d.choose s : ℝ) / (d.choose r : ℝ)`. -/
theorem choose_div_choose_ge_pow_add_one {d s r : ℕ} (hr : r ≤ s) (hs : s ≤ d) (hs_pos : 0 < s) :
    (((d - s + 1 : ℕ) : ℝ) / (s : ℝ)) ^ (s - r) ≤ (d.choose s : ℝ) / (d.choose r : ℝ) := by
  have hcr : (0 : ℝ) < d.choose r := by exact_mod_cast Nat.choose_pos (le_trans hr hs)
  have hnat : (d.choose r : ℝ) * ((d - s + 1 : ℕ) : ℝ) ^ (s - r) ≤
      (d.choose s : ℝ) * (s : ℝ) ^ (s - r) := by
    exact_mod_cast choose_mul_pow_le_choose_mul_pow_add_one hr hs
  rw [div_pow, div_le_div_iff₀ (by positivity) hcr]; linarith

/-- General real binomial ratio lower bound: for `r ≤ s ≤ d` and `0 < s`,
`(((d - s : ℕ) : ℝ) / s) ^ (s - r) ≤ (d.choose s : ℝ) / (d.choose r : ℝ)`. -/
theorem choose_div_choose_ge_pow {d s r : ℕ}
    (hr : r ≤ s) (hs : s ≤ d) (hs_pos : 0 < s) :
    (((d - s : ℕ) : ℝ) / (s : ℝ)) ^ (s - r) ≤ (d.choose s : ℝ) / (d.choose r : ℝ) := by
  have hbase : ((d - s : ℕ) : ℝ) / (s : ℝ) ≤ ((d - s + 1 : ℕ) : ℝ) / (s : ℝ) := by
    gcongr; exact_mod_cast Nat.le_succ (d - s)
  exact le_trans (pow_le_pow_left₀ (by positivity) hbase (s - r))
    (choose_div_choose_ge_pow_add_one hr hs hs_pos)

/-- Half-sparsity binomial ratio lower bound: for `s ≤ d` and `0 < s`,
`(((d - s : ℕ) : ℝ) / s) ^ (s - s / 2) ≤ (d.choose s : ℝ) / (d.choose (s / 2) : ℝ)`. -/
theorem choose_div_choose_half_ge {d s : ℕ} (hs : s ≤ d) (hs_pos : 0 < s) :
    (((d - s : ℕ) : ℝ) / (s : ℝ)) ^ (s - s / 2) ≤
      (d.choose s : ℝ) / (d.choose (s / 2) : ℝ) :=
  choose_div_choose_ge_pow (Nat.div_le_self s 2) hs hs_pos

private lemma div_two_mul_le_sub_div {d s : ℕ} (hd : 2 * s ≤ d) (hs_pos : 0 < s) :
    (d : ℝ) / (2 * (s : ℝ)) ≤ ((d - s : ℕ) : ℝ) / (s : ℝ) := by
  have hs_r : (0 : ℝ) < s := by exact_mod_cast hs_pos
  rw [div_le_div_iff₀ (by positivity) hs_r]
  have hr : (d : ℝ) ≤ 2 * ((d - s : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ 2 * (d - s))
  nlinarith

/-- Half-sparsity binomial ratio lower bound in terms of `d / (2 * s)`: when `2 * s ≤ d` and
`0 < s`, `((d : ℝ) / (2 * s)) ^ (s - s / 2) ≤ (d.choose s : ℝ) / (d.choose (s / 2) : ℝ)`. -/
theorem choose_div_choose_half_ge_of_two_mul_le {d s : ℕ} (hd : 2 * s ≤ d) (hs_pos : 0 < s) :
    ((d : ℝ) / (2 * (s : ℝ))) ^ (s - s / 2) ≤
      (d.choose s : ℝ) / (d.choose (s / 2) : ℝ) :=
  le_trans (pow_le_pow_left₀ (by positivity) (div_two_mul_le_sub_div hd hs_pos) (s - s / 2))
    (choose_div_choose_half_ge (by omega) hs_pos)

/-- Counterexample showing that the denominator `s` in `choose_div_choose_half_ge` cannot be
tightened to `s / 2`: at `d = 8, s = 2`, `((8 - 2) / (2 / 2)) ^ (2 / 2) = 6 > 7 / 2 =
(Nat.choose 8 2) / (Nat.choose 8 1)`. -/
theorem not_choose_div_choose_half_ge_two_mul_witness :
    ¬ ((((8 - 2 : ℝ) / (2 / 2 : ℝ)) ^ (2 / 2 : ℕ)) ≤
      (Nat.choose 8 2 : ℝ) / (Nat.choose 8 1 : ℝ)) := by
  rw [show Nat.choose 8 2 = 28 by decide, show Nat.choose 8 1 = 8 by decide]; norm_num

/-- Counterexample showing that the ratio `(N / (N + 1)) ^ k` is strictly less than `1` for every
`N : ℕ` and every `k ≥ 1`, so one cannot drop the denominator perturbation when bounding
`N ^ s / (N + 1) ^ r`. -/
theorem not_div_succ_pow_ge_one (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ¬ (1 ≤ ((N : ℝ) / (N + 1 : ℝ)) ^ k) := by
  push Not
  exact pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).mpr (by linarith)) (by omega)

/-- Sharp alphabet-ratio lower bound: for `1 ≤ N` and `r ≤ s`,
`N ^ (s - r) / 2 ^ r ≤ N ^ s / (N + 1) ^ r`. -/
theorem pow_div_succ_pow_ge {N s r : ℕ} (hN : 1 ≤ N) (hr : r ≤ s) :
    (N : ℝ) ^ (s - r) / (2 : ℝ) ^ r ≤ (N : ℝ) ^ s / (N + 1 : ℝ) ^ r := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hstep : (N + 1 : ℝ) ^ r ≤ (2 : ℝ) ^ r * (N : ℝ) ^ r := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) r
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    (N : ℝ) ^ (s - r) * (N + 1 : ℝ) ^ r
        ≤ (N : ℝ) ^ (s - r) * ((2 : ℝ) ^ r * (N : ℝ) ^ r) :=
      mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = ((N : ℝ) ^ (s - r) * (N : ℝ) ^ r) * (2 : ℝ) ^ r := by ring
    _ = (N : ℝ) ^ s * (2 : ℝ) ^ r := by rw [← pow_add, Nat.sub_add_cancel hr]

end BinomialAndAlphabetBounds

/-! ### 5. Logarithmic cardinality lower bounds -/

section LogBounds

/-- General logarithmic Gilbert–Varshamov packing lower bound for radius `r ≤ s`: whenever
`1 ≤ s`, `r ≤ s`, `s < d`, and `1 ≤ N`, there exists an `r`-separated nonempty subset
`A ⊆ sparseVectors d s N` with
`(s - r) * log ((d - s) / s) + (s - r) * log N - r * log 2 ≤ log |A|`. -/
theorem exists_sparsePacking_log_card_ge_of_le {d s N r : ℕ}
    (hs : 1 ≤ s) (hr : r ≤ s) (hd : s < d) (hN : 1 ≤ N) :
    ∃ A : Finset (Fin d → Fin (N + 1)),
      A ⊆ sparseVectors d s N ∧
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → r < hammingDist u v) ∧
      1 ≤ A.card ∧
      ((s - r : ℕ) : ℝ) * Real.log (((d - s : ℕ) : ℝ) / (s : ℝ)) +
          ((s - r : ℕ) : ℝ) * Real.log (N : ℝ) - (r : ℝ) * Real.log 2 ≤
        Real.log (A.card : ℝ) := by
  obtain ⟨A, hsub, hsep, hne, hdiv⟩ :=
    exists_sparsePacking_card_ge_div (d := d) (s := s) (N := N) (r := r)
      (le_trans hr hd.le) hd.le hN
  have hds_pos : (0 : ℝ) < ((d - s : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hd
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hprod_le : (((d - s : ℕ) : ℝ) / (s : ℝ)) ^ (s - r) *
      ((N : ℝ) ^ (s - r) / (2 : ℝ) ^ r) ≤ (A.card : ℝ) :=
    le_trans (mul_le_mul (choose_div_choose_ge_pow hr hd.le (by omega))
      (pow_div_succ_pow_ge hN hr) (by positivity) (by positivity)) hdiv
  have hlog := Real.log_le_log (by positivity) hprod_le
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  exact ⟨A, hsub, hsep, Nat.succ_le_of_lt (card_pos.mpr hne), by linarith⟩

/-- Half-sparsity logarithmic Gilbert–Varshamov packing lower bound: whenever `1 ≤ s`, `s < d`,
and `1 ≤ N`, there exists an `(s / 2)`-separated nonempty subset `A ⊆ sparseVectors d s N` with
`(s - s / 2) * log ((d - s) / s) + (s - s / 2) * log N - (s / 2) * log 2 ≤ log |A|`. -/
theorem exists_sparsePacking_log_card_ge {d s N : ℕ}
    (hs : 1 ≤ s) (hd : s < d) (hN : 1 ≤ N) :
    ∃ A : Finset (Fin d → Fin (N + 1)),
      A ⊆ sparseVectors d s N ∧
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → s / 2 < hammingDist u v) ∧
      1 ≤ A.card ∧
      ((s - s / 2 : ℕ) : ℝ) * Real.log (((d - s : ℕ) : ℝ) / (s : ℝ)) +
          ((s - s / 2 : ℕ) : ℝ) * Real.log (N : ℝ) - ((s / 2 : ℕ) : ℝ) * Real.log 2 ≤
        Real.log (A.card : ℝ) :=
  exists_sparsePacking_log_card_ge_of_le hs (Nat.div_le_self s 2) hd hN

/-- Clean asymptotic-rate logarithmic packing lower bound: for `1 ≤ s`, `2 * s ≤ d`, and `4 ≤ N`,
there exists an `(s / 2)`-separated nonempty subset `A ⊆ sparseVectors d s N` satisfying
`(s / 2) * log (d / (2 * s)) + (s / 4) * log N ≤ log |A|`. -/
theorem exists_sparsePacking_log_card_ge_of_ge_four {d s N : ℕ}
    (hs : 1 ≤ s) (hd : 2 * s ≤ d) (hN : 4 ≤ N) :
    ∃ A : Finset (Fin d → Fin (N + 1)),
      A ⊆ sparseVectors d s N ∧
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → s / 2 < hammingDist u v) ∧
      1 ≤ A.card ∧
      ((s : ℝ) / 2) * Real.log ((d : ℝ) / (2 * (s : ℝ))) +
          ((s : ℝ) / 4) * Real.log (N : ℝ) ≤
        Real.log (A.card : ℝ) := by
  obtain ⟨A, hsub, hsep, h1, hlog⟩ :=
    exists_sparsePacking_log_card_ge (d := d) (s := s) (N := N) hs (by omega) (by omega)
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hratio_ge : (1 : ℝ) ≤ (d : ℝ) / (2 * (s : ℝ)) :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast hd)
  have hhalf_le : (s : ℝ) / 2 ≤ ((s - s / 2 : ℕ) : ℝ) := by
    have : (s : ℝ) ≤ 2 * ((s - s / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ 2 * (s - s / 2))
    linarith
  have hdiv_le : ((s / 2 : ℕ) : ℝ) ≤ (s : ℝ) / 2 := by
    have : 2 * ((s / 2 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 2 * (s / 2) ≤ s)
    linarith
  have hlogN_ge : 2 * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (N : ℝ) := by
      have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hle := Real.log_le_log (by positivity) h4
    rwa [Real.log_pow, Nat.cast_ofNat] at hle
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hterm1 : ((s : ℝ) / 2) * Real.log ((d : ℝ) / (2 * (s : ℝ))) ≤
      ((s - s / 2 : ℕ) : ℝ) * Real.log (((d - s : ℕ) : ℝ) / (s : ℝ)) :=
    le_trans (mul_le_mul_of_nonneg_right hhalf_le (Real.log_nonneg hratio_ge))
      (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by linarith) (div_two_mul_le_sub_div hd (by omega))) (by positivity))
  have hterm2 : ((s : ℝ) / 2) * Real.log (N : ℝ) ≤ ((s - s / 2 : ℕ) : ℝ) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hhalf_le (by linarith)
  have hterm3 : ((s / 2 : ℕ) : ℝ) * Real.log 2 ≤ ((s : ℝ) / 4) * Real.log (N : ℝ) :=
    calc ((s / 2 : ℕ) : ℝ) * Real.log 2
        ≤ ((s : ℝ) / 2) * Real.log 2 := mul_le_mul_of_nonneg_right hdiv_le hlog2_nn
      _ ≤ ((s : ℝ) / 2) * (Real.log (N : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((s : ℝ) / 4) * Real.log (N : ℝ) := by ring
  exact ⟨A, hsub, hsep, h1, by linarith⟩

end LogBounds

/-! ### 6. Concrete nontrivial positive and impossibility witnesses -/

section Witnesses

/-- Concrete positive cardinality witness: `sparseVectors 4 2 2` has exact cardinality `24`. -/
theorem card_sparseVectors_witness_four_two_two : (sparseVectors 4 2 2).card = 24 := by
  rw [card_sparseVectors]; decide

/-- Concrete positive packing witness: `sparseVectors 4 2 2` contains an explicit `2`-element
subset of vectors at exact Hamming distance `4 > 1`. -/
theorem exists_sparsePacking_witness_four_two_two :
    ∃ A : Finset (Fin 4 → Fin 3),
      A ⊆ sparseVectors 4 2 2 ∧ A.card = 2 ∧
      ∀ u ∈ A, ∀ v ∈ A, u ≠ v → hammingDist u v = 4 := by
  let u₀ : Fin 4 → Fin 3 := fun j ↦ if j.val < 2 then 1 else 0
  let u₁ : Fin 4 → Fin 3 := fun j ↦ if j.val < 2 then 0 else 2
  have hu₀ : u₀ ∈ sparseVectors 4 2 2 := mem_sparseVectors.mpr (by decide)
  have hu₁ : u₁ ∈ sparseVectors 4 2 2 := mem_sparseVectors.mpr (by decide)
  have hne : u₀ ≠ u₁ := fun h ↦ by have h0 := congrFun h 0; simp [u₀, u₁] at h0
  have hdist : hammingDist u₀ u₁ = 4 := by decide
  refine ⟨{u₀, u₁}, ?_, by simp [hne], ?_⟩
  · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  · intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hdist
    · rwa [hammingDist_comm]
    · exact absurd rfl hxy

/-- Concrete negative / impossibility witness: `sparseVectors 2 1 1` has cardinality `2` and any
two vectors in `Fin 2 → Fin 2` lie at Hamming distance at most `2`, so no subset of size at least
`2` can be strictly `2`-separated. -/
theorem not_exists_sparsePacking_witness_two_one_one :
    (sparseVectors 2 1 1).card = 2 ∧
    ¬ ∃ A : Finset (Fin 2 → Fin 2),
      A ⊆ sparseVectors 2 1 1 ∧ 2 ≤ A.card ∧
      ∀ u ∈ A, ∀ v ∈ A, u ≠ v → 2 < hammingDist u v := by
  refine ⟨by rw [card_sparseVectors]; decide, ?_⟩
  rintro ⟨A, -, hcard, hsep⟩
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < A.card)
  have hgt : 2 < hammingDist u v := hsep u hu v hv huv
  have hle : hammingDist u v ≤ 2 := by
    simpa [Fintype.card_fin] using (hammingDist_le_card_fintype (x := u) (y := v))
  omega

end Witnesses

end ProbabilityTheory

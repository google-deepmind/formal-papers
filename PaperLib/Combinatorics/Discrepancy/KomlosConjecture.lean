module

public import PaperLib.Combinatorics.Discrepancy.Basic

/-!
# The Komlós Conjecture, Finite-Type Equivalence, and Unconditional Special Cases

This module defines the canonical open-conjecture predicate `Discrepancy.KomlosConjecture`
(J. Komlós, 1981; J. Spencer, *Six standard deviations suffice*, Trans. Amer. Math. Soc. 289
(1985), 679–706; W. Banaszczyk, *Balancing vectors and Gaussian measures of $n$-dimensional
convex bodies*, Random Structures Algorithms 12 (1998), 351–360) under standard Lean axioms,
proves its equivalence to the arbitrary finite-type formulation over `[Fintype α] [Fintype ι]`,
and establishes unconditional special cases, lower-bound sharpness at $K \ge 1$, and non-vacuity
and separation witnesses on $\mathrm{Fin}\,2$.

1. **The Komlós Conjecture (`Discrepancy.KomlosConjecture`)**: existence of a universal constant
   $K > 0$ such that every Komlós sequence $u : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$
   has classical discrepancy at most $K$, together with `Discrepancy.komlosConjecture_def`,
   `Discrepancy.komlosConjecture_iff`, the finite-type transport theorem
   `Discrepancy.komlos_fintype_of_forall_fin`, and the type-universe equivalence
   `Discrepancy.komlosConjecture_iff_fintype`.
2. **Unconditional special cases, sharpness, and witnesses**:
   - Horizon $n \le 1$ (`Discrepancy.IsKomlosSeq.hasDiscrepancyAtMost_one_of_card_le_one`):
     every Komlós sequence of length $n \le 1$ has classical discrepancy at most $1$.
   - Dimension $\le 1$ (`Discrepancy.IsKomlosSeq.hasDiscrepancyAtMost_one_of_subsingleton`,
     `Discrepancy.IsKomlosSeq.hasDiscrepancyAtMost_one_dim_one`): every Komlós sequence in a
     subsingleton coordinate space (in particular $\mathrm{Fin}\,1$) has classical discrepancy at
     most $1$ by greedy 1D inductive sign selection.
   - Sharpness of $K \ge 1$ (`Discrepancy.not_forall_isKomlosSeq_hasDiscrepancyAtMost_lt_one`,
     `Discrepancy.komlosConjecture_bound_witness_ge_one`,
     `Discrepancy.KomlosConjecture.one_le_bound`,
     `Discrepancy.KomlosConjecture.exists_isBeckFialaBound`): any witness $K$ for
     `Discrepancy.KomlosConjecture` satisfies $1 \le K$ and implies a universal classical
     Beck--Fiala bound $K \ge 1$.
   - Plane witnesses on $\mathrm{Fin}\,2 \to \mathrm{Fin}\,2 \to \mathbb{R}$
     (`Discrepancy.exists_ne_zero_isKomlosSeq_hasDiscrepancyAtMost_one`,
     `Discrepancy.exists_isKomlosSeq_not_hasDiscrepancyAtMost_one`): the orthogonal standard basis
     pair $(e_0, e_1)$ achieves classical discrepancy at most $1$, whereas the normalized Hadamard
     pair $(1/\sqrt{2}, \pm 1/\sqrt{2})$ shows bound $1$ already fails at $n = m = 2$.

## Main declarations

- `Discrepancy.KomlosConjecture`, `Discrepancy.komlosConjecture_def`,
  `Discrepancy.komlosConjecture_iff`: canonical open-conjecture predicate and unfolding lemmas.
- `Discrepancy.komlos_fintype_of_forall_fin`, `Discrepancy.komlosConjecture_iff_fintype`:
  equivalence between the $\mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$ and arbitrary
  `[Fintype α] [Fintype ι]` formulations.
- `Discrepancy.IsKomlosSeq.hasDiscrepancyAtMost_one_of_card_le_one`,
  `Discrepancy.IsKomlosSeq.hasDiscrepancyAtMost_one_of_subsingleton`,
  `Discrepancy.IsKomlosSeq.hasDiscrepancyAtMost_one_dim_one`: unconditional classical
  discrepancy bound $1$ for $n \le 1$ and $|\iota| \le 1$.
- `Discrepancy.not_forall_isKomlosSeq_hasDiscrepancyAtMost_lt_one`,
  `Discrepancy.komlosConjecture_bound_witness_ge_one`, `Discrepancy.KomlosConjecture.one_le_bound`,
  `Discrepancy.KomlosConjecture.exists_isBeckFialaBound`: sharpness $1 \le K$ and Beck--Fiala
  implication.
- `Discrepancy.exists_ne_zero_isKomlosSeq_hasDiscrepancyAtMost_one`,
  `Discrepancy.exists_isKomlosSeq_not_hasDiscrepancyAtMost_one`: positive and negative witnesses on
  $\mathrm{Fin}\,2 \to \mathrm{Fin}\,2 \to \mathbb{R}$.

## References

* Afonso S. Bandeira, Antoine Maillard, Nikita Zhivotovskiy, *A remark on Kashin's discrepancy
  argument and partial coloring in the Koml\'{o}s conjecture*, arXiv:2206.08734 (2022) (source
  licensed under CC BY 4.0).
-/

namespace Discrepancy

/-! ### Section 1: The Komlós Conjecture and Finite-Type Equivalence -/

section Statement

/-- **The Komlós Conjecture** (J. Komlós, 1981; J. Spencer, *Six standard deviations suffice*,
Trans. Amer. Math. Soc. 289 (1985), 679–706; W. Banaszczyk, *Balancing vectors and Gaussian
measures of $n$-dimensional convex bodies*, Random Structures Algorithms 12 (1998), 351–360):
there exists a universal constant $K > 0$ such that for all $n, m \in \mathbb{N}$ and every
Komlós sequence $u : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$ (with $\|u_j\|_2 \le 1$
for all $j$), there exists a sign vector $\varepsilon \in \{-1, 1\}^n$ such that
$\bigl|\sum_j \varepsilon_j u_{j,i}\bigr| \le K$ for all $i \in \mathrm{Fin}\,m$. -/
@[expose] public def KomlosConjecture : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (n m : ℕ) (u : Fin n → Fin m → ℝ),
    IsKomlosSeq u → HasDiscrepancyAtMost u K

/-- Explicit definitional formula for `Discrepancy.KomlosConjecture`. -/
public lemma komlosConjecture_def :
    KomlosConjecture =
      (∃ K : ℝ, 0 < K ∧ ∀ (n m : ℕ) (u : Fin n → Fin m → ℝ),
        IsKomlosSeq u → HasDiscrepancyAtMost u K) := rfl

/-- Logical characterization of `Discrepancy.KomlosConjecture`. -/
public lemma komlosConjecture_iff :
    KomlosConjecture ↔
      ∃ K : ℝ, 0 < K ∧ ∀ (n m : ℕ) (u : Fin n → Fin m → ℝ),
        IsKomlosSeq u → HasDiscrepancyAtMost u K := Iff.rfl

/-- Transport of a uniform `Fin`-indexed Komlós bound $K$ to arbitrary finite index and
coordinate types `[Fintype α] [Fintype ι]`. -/
public theorem komlos_fintype_of_forall_fin {K : ℝ}
    (h : ∀ (n m : ℕ) (u : Fin n → Fin m → ℝ), IsKomlosSeq u → HasDiscrepancyAtMost u K)
    {α ι : Type*} [Fintype α] [Fintype ι] (u : α → ι → ℝ)
    (hu : ∀ j, u j ∈ komlosBall ι) :
    ∃ ε : α → ℝ, IsSignVector ε ∧ ∀ i : ι, |∑ j : α, ε j * u j i| ≤ K := by
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let v : Fin (Fintype.card α) → Fin (Fintype.card ι) → ℝ := fun j i ↦ u (eα.symm j) (eι.symm i)
  have hv : IsKomlosSeq v := isKomlosSeq_iff.mpr fun j ↦ by
    rw [mem_komlosBall_iff]
    have hsum : ∑ i : Fin (Fintype.card ι), (v j i) ^ 2 = ∑ i : ι, (u (eα.symm j) i) ^ 2 :=
      Fintype.sum_equiv eι.symm (fun i ↦ (v j i) ^ 2) (fun i ↦ (u (eα.symm j) i) ^ 2)
        fun i ↦ by simp [v]
    rw [hsum]
    exact mem_komlosBall_iff.mp (hu (eα.symm j))
  obtain ⟨ε, hε, hbound⟩ := hasDiscrepancyAtMost_iff.mp (h (Fintype.card α) (Fintype.card ι) v hv)
  refine ⟨ε ∘ eα, hε.comp eα, fun i ↦ ?_⟩
  have hsum : ∑ j : α, (ε ∘ eα) j * u j i = ∑ j : Fin (Fintype.card α), ε j * v j (eι i) :=
    Fintype.sum_equiv eα (fun j ↦ (ε ∘ eα) j * u j i) (fun j ↦ ε j * v j (eι i)) fun j ↦ by
      simp [v]
  rw [hsum]
  exact hbound (eι i)

/-- Type-universe equivalence: `Discrepancy.KomlosConjecture` is equivalent to the arbitrary
`[Fintype α] [Fintype ι]` formulation over `Type`. -/
public theorem komlosConjecture_iff_fintype :
    KomlosConjecture ↔
      ∃ K : ℝ, 0 < K ∧ ∀ {α ι : Type} [Fintype α] [Fintype ι] (u : α → ι → ℝ),
        (∀ j, u j ∈ komlosBall ι) →
        ∃ ε : α → ℝ, IsSignVector ε ∧ ∀ i : ι, |∑ j : α, ε j * u j i| ≤ K := by
  constructor
  · rintro ⟨K, hKpos, hK⟩
    exact ⟨K, hKpos, fun {_ _} _ _ u hu ↦ komlos_fintype_of_forall_fin hK u hu⟩
  · rintro ⟨K, hKpos, hK⟩
    refine ⟨K, hKpos, fun n m u hu ↦ ?_⟩
    exact hasDiscrepancyAtMost_iff.mpr (hK u (isKomlosSeq_iff.mp hu))

end Statement

/-! ### Section 2: Unconditional Special Cases, Sharpness, and Plane Witnesses -/

section SpecialCases

/-- Unconditional base case ($n \le 1$): every Komlós sequence of length at most $1$ has classical
discrepancy at most $1$. -/
public theorem IsKomlosSeq.hasDiscrepancyAtMost_one_of_card_le_one {n : ℕ} {ι : Type*}
    [Fintype ι] {u : Fin n → ι → ℝ} (hu : IsKomlosSeq u) (hn : n ≤ 1) :
    HasDiscrepancyAtMost u 1 := by
  refine hasDiscrepancyAtMost_iff.mpr ⟨fun _ ↦ 1, isSignVector_const_one (Fin n), fun i ↦ ?_⟩
  calc
    |∑ j : Fin n, (1 : ℝ) * u j i|
      ≤ ∑ j : Fin n, |(1 : ℝ) * u j i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |u j i| := by simp only [one_mul]
    _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hu.abs_le_one j i
    _ = (n : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast hn

private lemma exists_isSignVector_abs_sum_le_one :
    ∀ (n : ℕ) (a : Fin n → ℝ), (∀ j, |a j| ≤ 1) →
      ∃ ε : Fin n → ℝ, IsSignVector ε ∧ |∑ j : Fin n, ε j * a j| ≤ 1
  | 0, _, _ => ⟨fun _ ↦ 1, isSignVector_const_one (Fin 0), by simp⟩
  | n + 1, a, ha => by
    obtain ⟨ε₀, hε₀, hs⟩ :=
      exists_isSignVector_abs_sum_le_one n (fun j ↦ a j.castSucc) fun j ↦ ha j.castSucc
    let s : ℝ := ∑ j : Fin n, ε₀ j * a j.castSucc
    let sgn : ℝ := if 0 ≤ s * a (Fin.last n) then -1 else 1
    let ε : Fin (n + 1) → ℝ := fun j ↦ if hj : j.val < n then ε₀ ⟨j.val, hj⟩ else sgn
    refine ⟨ε, isSignVector_iff.mpr fun j ↦ ?_, ?_⟩
    · dsimp only [ε]
      split_ifs with hj
      · exact hε₀ ⟨j.val, hj⟩
      · dsimp only [sgn]; split_ifs <;> simp
    · have hcast : ∑ j : Fin n, ε j.castSucc * a j.castSucc = s :=
        Finset.sum_congr rfl fun j _ ↦ by simp [ε, j.isLt]
      have hlast : ε (Fin.last n) = sgn := by simp [ε]
      rw [Fin.sum_univ_castSucc, hcast, hlast]
      obtain ⟨hs1, hs2⟩ := abs_le.mp hs
      obtain ⟨ha1, ha2⟩ := abs_le.mp (ha (Fin.last n))
      rw [abs_le]
      dsimp only [sgn]
      split_ifs with h <;> constructor <;> nlinarith

/-- Unconditional dimension-$\le 1$ case: every Komlós sequence over a subsingleton finite
coordinate type $\iota$ has classical discrepancy at most $1$. -/
public theorem IsKomlosSeq.hasDiscrepancyAtMost_one_of_subsingleton {n : ℕ} {ι : Type*}
    [Fintype ι] [Subsingleton ι] {u : Fin n → ι → ℝ} (hu : IsKomlosSeq u) :
    HasDiscrepancyAtMost u 1 := by
  by_cases hι : Nonempty ι
  · let i₀ : ι := Classical.arbitrary ι
    obtain ⟨ε, hε, hbound⟩ :=
      exists_isSignVector_abs_sum_le_one n (fun j ↦ u j i₀) fun j ↦ hu.abs_le_one j i₀
    exact hasDiscrepancyAtMost_iff.mpr
      ⟨ε, hε, fun i ↦ Subsingleton.elim i i₀ ▸ hbound⟩
  · refine hasDiscrepancyAtMost_iff.mpr ⟨fun _ ↦ 1, isSignVector_const_one (Fin n), fun i ↦ ?_⟩
    exact False.elim (hι ⟨i⟩)

/-- Unconditional dimension-$1$ case: every Komlós sequence $u : \mathrm{Fin}\,n \to \mathrm{Fin}\,1
\to \mathbb{R}$ has classical discrepancy at most $1$. -/
public theorem IsKomlosSeq.hasDiscrepancyAtMost_one_dim_one {n : ℕ} {u : Fin n → Fin 1 → ℝ}
    (hu : IsKomlosSeq u) : HasDiscrepancyAtMost u 1 :=
  hu.hasDiscrepancyAtMost_one_of_subsingleton

/-- Sharpness of $K \ge 1$: for every $C < 1$, the unit sequence $u \equiv 1$ on
$\mathrm{Fin}\,1 \to \mathrm{Fin}\,1 \to \mathbb{R}$ is a Komlós sequence failing to have
classical discrepancy at most $C$. -/
public theorem not_forall_isKomlosSeq_hasDiscrepancyAtMost_lt_one {C : ℝ} (hC : C < 1) :
    ∃ u : Fin 1 → Fin 1 → ℝ, IsKomlosSeq u ∧ ¬ HasDiscrepancyAtMost u C := by
  let u : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  refine ⟨u, isKomlosSeq_iff.mpr fun _ ↦ mem_komlosBall_iff.mpr (by simp [u]), ?_⟩
  intro h
  obtain ⟨ε, hε, hbound⟩ := hasDiscrepancyAtMost_iff.mp h
  have h0 := hbound 0
  simp only [Fin.sum_univ_one, Fin.isValue, u, mul_one, hε.abs_eq_one 0] at h0
  linarith

/-- Any witness $K$ for `Discrepancy.KomlosConjecture` satisfies $1 \le K$. -/
public theorem komlosConjecture_bound_witness_ge_one (K : ℝ)
    (hK : 0 < K ∧ ∀ (n m : ℕ) (u : Fin n → Fin m → ℝ),
      IsKomlosSeq u → HasDiscrepancyAtMost u K) :
    1 ≤ K := by
  by_contra! hlt
  obtain ⟨u, hu, hnot⟩ := not_forall_isKomlosSeq_hasDiscrepancyAtMost_lt_one hlt
  exact hnot (hK.2 1 1 u hu)

/-- Conditional sharpening of `Discrepancy.KomlosConjecture`: any proof of
`Discrepancy.KomlosConjecture` yields a witness $K \ge 1$. -/
public theorem KomlosConjecture.one_le_bound (h : KomlosConjecture) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n m : ℕ) (u : Fin n → Fin m → ℝ),
      IsKomlosSeq u → HasDiscrepancyAtMost u K := by
  obtain ⟨K, hKpos, hK⟩ := komlosConjecture_iff.mp h
  exact ⟨K, komlosConjecture_bound_witness_ge_one K ⟨hKpos, hK⟩, hK⟩

/-- Conditional consequence of `Discrepancy.KomlosConjecture`: there exists a universal constant
$K \ge 1$ which is a classical Beck--Fiala discrepancy bound for all $(n, m)$. -/
public theorem KomlosConjecture.exists_isBeckFialaBound (h : KomlosConjecture) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n m : ℕ, IsBeckFialaBound n m K := by
  obtain ⟨K, hK1, hK⟩ := h.one_le_bound
  exact ⟨K, hK1, fun n m v hv ↦ hK n m v hv.isKomlosSeq⟩

/-- Non-vacuity witness on $(\mathbb{R}^2)^2$: the orthogonal unit vectors $e_0, e_1 \in
\mathbb{R}^2$ form a nonzero Komlós sequence with classical discrepancy at most $1$. -/
public theorem exists_ne_zero_isKomlosSeq_hasDiscrepancyAtMost_one :
    ∃ u : Fin 2 → Fin 2 → ℝ, u ≠ 0 ∧ IsKomlosSeq u ∧ HasDiscrepancyAtMost u 1 := by
  let u : Fin 2 → Fin 2 → ℝ := fun j i ↦ if j = i then 1 else 0
  refine ⟨u, fun h ↦ one_ne_zero (α := ℝ) (by simpa [u] using congr_fun (congr_fun h 0) 0),
    isKomlosSeq_iff.mpr fun j ↦ mem_komlosBall_iff.mpr ?_,
    hasDiscrepancyAtMost_iff.mpr ⟨fun _ ↦ 1, isSignVector_const_one (Fin 2), fun i ↦ ?_⟩⟩
  · fin_cases j <;> norm_num [u, Fin.sum_univ_two]
  · fin_cases i <;> norm_num [u, Fin.sum_univ_two]

/-- Separation witness on $(\mathbb{R}^2)^2$: the orthogonal unit vectors
$(1/\sqrt{2}, 1/\sqrt{2})$ and $(1/\sqrt{2}, -1/\sqrt{2})$ form a Komlós sequence with classical
discrepancy strictly greater than $1$, showing that the bound $1$ already fails for $n = m = 2$. -/
public theorem exists_isKomlosSeq_not_hasDiscrepancyAtMost_one :
    ∃ u : Fin 2 → Fin 2 → ℝ, IsKomlosSeq u ∧ ¬ HasDiscrepancyAtMost u 1 := by
  let c : ℝ := 1 / √2
  let u : Fin 2 → Fin 2 → ℝ := fun j i ↦ if j = 1 ∧ i = 1 then -c else c
  have hcsq : c ^ 2 = 1 / 2 := by
    dsimp only [c]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hlt : (1 : ℝ) < 2 * c := by
    dsimp only [c]
    rw [mul_one_div, lt_div_iff₀ (by positivity), one_mul, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hu00 : u 0 0 = c := by simp [u]
  have hu10 : u 1 0 = c := by simp [u]
  have hu01 : u 0 1 = c := by simp [u]
  have hu11 : u 1 1 = -c := by simp [u]
  have hu : IsKomlosSeq u := isKomlosSeq_iff.mpr fun j ↦ mem_komlosBall_iff.mpr (by
    fin_cases j
    · simp [Fin.sum_univ_two, hu00, hu01, hcsq]; norm_num
    · simp [Fin.sum_univ_two, hu10, hu11, hcsq]; norm_num)
  refine ⟨u, hu, fun h ↦ ?_⟩
  obtain ⟨ε, hε, hbound⟩ := hasDiscrepancyAtMost_iff.mp h
  have hsign : ε 0 = ε 1 ∨ ε 1 = -ε 0 := by
    rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1 <;> simp [h0, h1]
  rcases hsign with h01 | h01
  · have hb := hbound 0
    rw [Fin.sum_univ_two, hu00, hu10, ← h01,
      show ε 0 * c + ε 0 * c = ε 0 * (2 * c) by ring,
      hε.abs_mul 0 (2 * c), abs_of_pos (by positivity)] at hb
    linarith
  · have hb := hbound 1
    rw [Fin.sum_univ_two, hu01, hu11, h01,
      show ε 0 * c + -ε 0 * -c = ε 0 * (2 * c) by ring,
      hε.abs_mul 0 (2 * c), abs_of_pos (by positivity)] at hb
    linarith

end SpecialCases

end Discrepancy

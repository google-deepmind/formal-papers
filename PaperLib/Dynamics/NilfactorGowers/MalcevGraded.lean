module

public import PaperLib.Dynamics.NilfactorGowers.MalcevBounds
public import PaperLib.Dynamics.NilfactorGowers.MalcevEquidistribution
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Coordinate Malcev Structures, Horizontal Characters, and Weighted Degrees

Algebraic graded-Lie infrastructure in coordinate Malcev form:

* `QuotientGroup.IsCoordMalcev`: coordinate Malcev structure axioms (grading, monotonicity,
  strict upper triangularity, skew-symmetry, height bound, and BCH associativity), with
  polynomial-ring lifting of associativity.
* `QuotientGroup.IsCoordHorizChar`: integer vectors orthogonal to all structure constants,
  acting additively on `bchCoord`, `malcevToExp`, `expToMalcev`, `malcevMul`, and `malcevInv`.
* `QuotientGroup.bchCoord_comm_coeff_two`: quadratic Taylor coefficient of coordinate commutators.
* `QuotientGroup.HasWeightedDeg`: weighted polynomial degrees preserved by BCH/Malcev operations
  and dropped by one under `bchCoord c (U + D) (-U)`.
-/

@[expose] public section

open MeasureTheory Set Filter AddCircle
open scoped Real ENNReal Topology

namespace QuotientGroup

/-! ### Section 1: Coordinate Malcev Structures and Horizontal Characters -/

/-- Coordinate Malcev structure axioms of step $s$, dimension $d$, complexity bound $Q$,
coordinate degrees `deg : Fin d → ℕ`, and Lie structure constants `c`. -/
def IsCoordMalcev (s d : ℕ) (Q : ℝ) (deg : Fin d → ℕ)
    (c : Fin d → Fin d → Fin d → ℝ) : Prop :=
  1 ≤ s ∧ 1 ≤ d ∧ 2 ≤ Q ∧ (d : ℝ) ≤ Q ∧
    (∀ r : Fin d, 1 ≤ deg r ∧ deg r ≤ s) ∧
    Monotone deg ∧
    (∀ i j r : Fin d, r ≤ max i j → c i j r = 0) ∧
    (∀ i j r : Fin d, c i j r = -c j i r) ∧
    (∀ i j r : Fin d, c i j r ≠ 0 → deg i + deg j ≤ deg r) ∧
    (∀ i j r : Fin d, ∃ q : ℚ, c i j r = (q : ℝ) ∧ |(q.num : ℝ)| ≤ Q ∧ (q.den : ℝ) ≤ Q) ∧
    (∀ x y z : Fin d → ℝ, bchCoord c (bchCoord c x y) z = bchCoord c x (bchCoord c y z))

@[simp] theorem isCoordMalcev_iff (s d : ℕ) (Q : ℝ) (deg : Fin d → ℕ)
    (c : Fin d → Fin d → Fin d → ℝ) :
    IsCoordMalcev s d Q deg c ↔
      1 ≤ s ∧ 1 ≤ d ∧ 2 ≤ Q ∧ (d : ℝ) ≤ Q ∧
        (∀ r : Fin d, 1 ≤ deg r ∧ deg r ≤ s) ∧
        Monotone deg ∧
        (∀ i j r : Fin d, r ≤ max i j → c i j r = 0) ∧
        (∀ i j r : Fin d, c i j r = -c j i r) ∧
        (∀ i j r : Fin d, c i j r ≠ 0 → deg i + deg j ≤ deg r) ∧
        (∀ i j r : Fin d, ∃ q : ℚ, c i j r = (q : ℝ) ∧ |(q.num : ℝ)| ≤ Q ∧ (q.den : ℝ) ≤ Q) ∧
        (∀ x y z : Fin d → ℝ, bchCoord c (bchCoord c x y) z = bchCoord c x (bchCoord c y z)) :=
  Iff.rfl

theorem IsCoordMalcev.mono {s d : ℕ} {Q Q' : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (h : IsCoordMalcev s d Q deg c) (hle : Q ≤ Q') :
    IsCoordMalcev s d Q' deg c :=
  ⟨h.1, h.2.1, h.2.2.1.trans hle, h.2.2.2.1.trans hle, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, fun i j r ↦
      let ⟨q, hq, hn, hd⟩ := h.2.2.2.2.2.2.2.2.2.1 i j r
      ⟨q, hq, hn.trans hle, hd.trans hle⟩,
    h.2.2.2.2.2.2.2.2.2.2⟩

theorem IsCoordMalcev.strict {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (h : IsCoordMalcev s d Q deg c) :
    ∀ i j r : Fin d, r ≤ max i j → c i j r = 0 := h.2.2.2.2.2.2.1

theorem IsCoordMalcev.skew {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (h : IsCoordMalcev s d Q deg c) :
    ∀ i j r : Fin d, c i j r = -c j i r := h.2.2.2.2.2.2.2.1

theorem IsCoordMalcev.graded {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (h : IsCoordMalcev s d Q deg c) :
    ∀ i j r : Fin d, c i j r ≠ 0 → deg i + deg j ≤ deg r := h.2.2.2.2.2.2.2.2.1

theorem IsCoordMalcev.abs_c_le {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (h : IsCoordMalcev s d Q deg c) (i j r : Fin d) :
    |c i j r| ≤ Q := by
  obtain ⟨q, hq, hn, _⟩ := h.2.2.2.2.2.2.2.2.2.1 i j r
  rw [hq, Rat.cast_def, abs_div, Nat.abs_cast]
  have hd1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.pos
  exact (div_le_self (abs_nonneg _) hd1).trans hn

theorem IsCoordMalcev.bchCoord_assoc_real {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (h : IsCoordMalcev s d Q deg c)
    (x y z : Fin d → ℝ) :
    bchCoord c (bchCoord c x y) z = bchCoord c x (bchCoord c y z) :=
  h.2.2.2.2.2.2.2.2.2.2 x y z

/-- Associativity of `bchCoord c` over `ℝ` automatically lifts to `Polynomial ℝ`. -/
theorem IsCoordMalcev.bchCoord_assoc_poly {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (h : IsCoordMalcev s d Q deg c)
    (U V W : Fin d → Polynomial ℝ) :
    bchCoord c (bchCoord c U V) W = bchCoord c U (bchCoord c V W) := by
  funext r
  refine Polynomial.funext fun a ↦ ?_
  have heval (p : Polynomial ℝ) : Polynomial.aeval a p = p.eval a := by
    rw [Polynomial.aeval_def, Algebra.algebraMap_self]; rfl
  rw [← heval, ← heval]
  have h1 := map_bchCoord (Polynomial.aeval a) h.strict (bchCoord c U V) W r
  have h2 := map_bchCoord (Polynomial.aeval a) h.strict U (bchCoord c V W) r
  simp only [Function.comp_def] at h1 h2
  rw [h1, h2]
  have hUV : (fun i ↦ (Polynomial.aeval a) (bchCoord c U V i)) =
      bchCoord c (fun i ↦ Polynomial.aeval a (U i)) (fun i ↦ Polynomial.aeval a (V i)) :=
    funext fun i ↦ map_bchCoord (Polynomial.aeval a) h.strict U V i
  have hVW : (fun i ↦ (Polynomial.aeval a) (bchCoord c V W i)) =
      bchCoord c (fun i ↦ Polynomial.aeval a (V i)) (fun i ↦ Polynomial.aeval a (W i)) :=
    funext fun i ↦ map_bchCoord (Polynomial.aeval a) h.strict V W i
  rw [hUV, hVW, h.bchCoord_assoc_real]

theorem IsCoordMalcev.malcevMul_assoc_real {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (h : IsCoordMalcev s d Q deg c) (t u v : Fin d → ℝ) :
    malcevMul c (malcevMul c t u) v = malcevMul c t (malcevMul c u v) :=
  malcevMul_assoc h.strict h.bchCoord_assoc_real t u v

theorem IsCoordMalcev.malcevMul_assoc_poly {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (h : IsCoordMalcev s d Q deg c)
    (U V W : Fin d → Polynomial ℝ) :
    malcevMul c (malcevMul c U V) W = malcevMul c U (malcevMul c V W) :=
  malcevMul_assoc h.strict h.bchCoord_assoc_poly U V W

/-- Coordinate horizontal character frequency vector: an integer vector $k \in \mathbb{Z}^d$
annihilating all Lie brackets $[X_i, X_j]$. -/
def IsCoordHorizChar {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) (k : Fin d → ℤ) : Prop :=
  ∀ i j : Fin d, ∑ r : Fin d, (k r : ℝ) * c i j r = 0

@[simp] theorem isCoordHorizChar_iff {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) (k : Fin d → ℤ) :
    IsCoordHorizChar c k ↔ ∀ i j : Fin d, ∑ r : Fin d, (k r : ℝ) * c i j r = 0 := Iff.rfl

theorem isCoordHorizChar_zero {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) :
    IsCoordHorizChar c 0 := fun _ _ ↦ by simp

theorem IsCoordHorizChar.add {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ} {k₁ k₂ : Fin d → ℤ}
    (h₁ : IsCoordHorizChar c k₁) (h₂ : IsCoordHorizChar c k₂) :
    IsCoordHorizChar c (k₁ + k₂) := fun i j ↦ by
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, h₁ i j, h₂ i j, add_zero]

theorem IsCoordHorizChar.neg {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ} {k : Fin d → ℤ}
    (h : IsCoordHorizChar c k) : IsCoordHorizChar c (-k) := fun i j ↦ by
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, h i j, neg_zero]

theorem IsCoordHorizChar.smul {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ} {k : Fin d → ℤ}
    (m : ℤ) (h : IsCoordHorizChar c k) : IsCoordHorizChar c (fun r ↦ m * k r) := fun i j ↦ by
  have : ∑ r : Fin d, ((m * k r : ℤ) : ℝ) * c i j r =
      (m : ℝ) * ∑ r : Fin d, (k r : ℝ) * c i j r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by push_cast; ring
  rw [this, h i j, mul_zero]

theorem isCoordHorizChar_of_deg_eq_one {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (h : IsCoordMalcev s d Q deg c)
    {k : Fin d → ℤ} (hk : ∀ r : Fin d, k r ≠ 0 → deg r = 1) :
    IsCoordHorizChar c k := fun i j ↦ Finset.sum_eq_zero fun r _ ↦ by
  by_cases hkr : k r = 0
  · simp [hkr]
  · by_cases hcr : c i j r = 0
    · simp [hcr]
    · have h1 := h.graded i j r hcr
      have h2 := (h.2.2.2.2.1 i).1
      have h3 := (h.2.2.2.2.1 j).1
      have h4 := hk r hkr
      omega

theorem bchCoord_zero_struct {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A] (x y : Fin d → A) :
    bchCoord (0 : Fin d → Fin d → Fin d → ℝ) x y = x + y := by
  have hstrict : ∀ i j r : Fin d, r ≤ max i j → (0 : Fin d → Fin d → Fin d → ℝ) i j r = 0 :=
    fun _ _ _ _ ↦ rfl
  let W : Fin d → Polynomial A := fun r ↦ Polynomial.C (x r) + Polynomial.C (y r) * Polynomial.X
  have hW : W = bchPoly (0 : Fin d → Fin d → Fin d → ℝ) x y := by
    refine bchPoly_unique hstrict (fun r ↦ by simp [W]) fun r ↦ ?_
    have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) r.isLt
    have hsplit : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail : ∑ k ∈ Finset.Ico 1 d,
        Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
          iterAdPoly (0 : Fin d → Fin d → Fin d → ℝ) W k (fun j ↦ (W j).derivative) r = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rcases Nat.exists_eq_succ_of_ne_zero
        (by have := (Finset.mem_Ico.mp hk).1; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [iterAdPoly_succ, adPoly_def]
      simp
    rw [htail, add_zero]
    simp [W]
  funext r
  rw [bchCoord_def, ← hW]; simp [W]

/-- Every coordinate horizontal character is exactly additive on `bchCoord`. -/
theorem sum_mul_bchCoord_of_isCoordHorizChar {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ} (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {k : Fin d → ℤ} (hk : IsCoordHorizChar c k) (x y : Fin d → A) :
    ∑ r : Fin d, algebraMap ℝ A (k r : ℝ) * bchCoord c x y r =
      (∑ r : Fin d, algebraMap ℝ A (k r : ℝ) * x r) +
        (∑ r : Fin d, algebraMap ℝ A (k r : ℝ) * y r) := by
  let L : Fin 1 → Fin d → ℝ := fun _ r ↦ (k r : ℝ)
  have hL := bchCoord_linear_map (c₁ := c) (c₂ := (0 : Fin 1 → Fin 1 → Fin 1 → ℝ))
    hstrict (fun _ _ _ _ ↦ rfl) L (fun i j _ ↦ by simpa [L] using hk i j) x y 0
  rw [bchCoord_zero_struct] at hL
  simpa [L, Pi.add_apply] using hL

theorem sum_mul_malcevToExp_of_isCoordHorizChar {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ} (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {k : Fin d → ℤ} (hk : IsCoordHorizChar c k) (t : Fin d → A) :
    ∑ r : Fin d, algebraMap ℝ A (k r : ℝ) * malcevToExp c t r =
      ∑ r : Fin d, algebraMap ℝ A (k r : ℝ) * t r := by
  have haux : ∀ m : ℕ, ∑ r : Fin d, algebraMap ℝ A (k r : ℝ) * malcevToExpAux c t m r =
      ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.val < m), algebraMap ℝ A (k r : ℝ) * t r := by
    intro m
    induction m with
    | zero => simp [malcevToExpAux_zero]
    | succ m ih =>
      rw [malcevToExpAux_succ]
      split_ifs with hm
      · rw [sum_mul_bchCoord_of_isCoordHorizChar hstrict hk, ih]
        have hsingle : ∑ r : Fin d, algebraMap ℝ A (k r : ℝ) *
            Pi.single (M := fun _ : Fin d ↦ A) ⟨m, hm⟩ (t ⟨m, hm⟩) r =
            algebraMap ℝ A (k ⟨m, hm⟩ : ℝ) * t ⟨m, hm⟩ := by
          rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsingle]
        have hfilt : Finset.univ.filter (fun r : Fin d ↦ r.val < m + 1) =
            insert ⟨m, hm⟩ (Finset.univ.filter (fun r : Fin d ↦ r.val < m)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_insert (by simp), add_comm]
      · rw [ih]
        congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := r.isLt; omega
  rw [malcevToExp_def, haux d]
  congr 1; ext r; simp

theorem sum_mul_expToMalcev_of_isCoordHorizChar {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ} (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {k : Fin d → ℤ} (hk : IsCoordHorizChar c k) (x : Fin d → A) :
    ∑ r : Fin d, algebraMap ℝ A (k r : ℝ) * expToMalcev c x r =
      ∑ r : Fin d, algebraMap ℝ A (k r : ℝ) * x r := by
  have h := sum_mul_malcevToExp_of_isCoordHorizChar hstrict hk (expToMalcev c x)
  rw [malcevToExp_expToMalcev hstrict] at h
  exact h.symm

theorem sum_mul_malcevMul_of_isCoordHorizChar {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ} (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {k : Fin d → ℤ} (hk : IsCoordHorizChar c k) (t u : Fin d → A) :
    ∑ r : Fin d, algebraMap ℝ A (k r : ℝ) * malcevMul c t u r =
      (∑ r : Fin d, algebraMap ℝ A (k r : ℝ) * t r) +
        (∑ r : Fin d, algebraMap ℝ A (k r : ℝ) * u r) := by
  rw [malcevMul_def, sum_mul_expToMalcev_of_isCoordHorizChar hstrict hk,
    sum_mul_bchCoord_of_isCoordHorizChar hstrict hk,
    sum_mul_malcevToExp_of_isCoordHorizChar hstrict hk,
    sum_mul_malcevToExp_of_isCoordHorizChar hstrict hk]

theorem sum_mul_malcevInv_of_isCoordHorizChar {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ} (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {k : Fin d → ℤ} (hk : IsCoordHorizChar c k) (t : Fin d → A) :
    ∑ r : Fin d, algebraMap ℝ A (k r : ℝ) * malcevInv c t r =
      -(∑ r : Fin d, algebraMap ℝ A (k r : ℝ) * t r) := by
  rw [malcevInv_def, sum_mul_expToMalcev_of_isCoordHorizChar hstrict hk]
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
    sum_mul_malcevToExp_of_isCoordHorizChar hstrict hk]

/-! ### Section 2: Low-Degree BCH Expansion and Quadratic Commutator Coefficient -/

private lemma coeff_finset_sum_poly {ι A : Type*} [CommRing A] (s : Finset ι)
    (f : ι → Polynomial A) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]; rfl

private lemma coeff_mul_zero_of_zero {p q : Polynomial ℝ}
    (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0) :
    (p * q).coeff 0 = 0 ∧ (p * q).coeff 1 = 0 ∧ (p * q).coeff 2 = p.coeff 1 * q.coeff 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hp, zero_mul]
  · rw [Polynomial.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, hp, hq]
  · rw [Polynomial.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, hp, hq]

private lemma coeff_zero_one_two_adPoly {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    {P Q : Fin d → Polynomial (Polynomial ℝ)}
    (hP0 : ∀ i n, ((P i).coeff n).coeff 0 = 0) (hQ0 : ∀ j n, ((Q j).coeff n).coeff 0 = 0)
    (r : Fin d) (n : ℕ) :
    ((adPoly c P Q r).coeff n).coeff 0 = 0 ∧
      ((adPoly c P Q r).coeff n).coeff 1 = 0 ∧
      ((adPoly c P Q r).coeff n).coeff 2 =
        ∑ ij ∈ Finset.antidiagonal n,
          adCoord c (fun i ↦ ((P i).coeff ij.1).coeff 1)
            (fun j ↦ ((Q j).coeff ij.2).coeff 1) r := by
  have hexp : ∀ k : ℕ, ((adPoly c P Q r).coeff n).coeff k =
      ∑ i : Fin d, ∑ j : Fin d, c i j r *
        ∑ ij ∈ Finset.antidiagonal n, (((P i).coeff ij.1) * ((Q j).coeff ij.2)).coeff k := by
    intro k
    rw [adPoly_def, coeff_finset_sum_poly, coeff_finset_sum_poly]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_finset_sum_poly, coeff_finset_sum_poly]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul,
      Polynomial.coeff_mul, coeff_finset_sum_poly]
  refine ⟨?_, ?_, ?_⟩
  · rw [hexp 0]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [Finset.sum_eq_zero fun ij _ ↦ (coeff_mul_zero_of_zero (hP0 i ij.1) (hQ0 j ij.2)).1,
        mul_zero]
  · rw [hexp 1]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [Finset.sum_eq_zero fun ij _ ↦ (coeff_mul_zero_of_zero (hP0 i ij.1) (hQ0 j ij.2)).2.1,
        mul_zero]
  · rw [hexp 2]
    have h1 : ∑ i : Fin d, ∑ j : Fin d, c i j r *
        ∑ ij ∈ Finset.antidiagonal n, (((P i).coeff ij.1) * ((Q j).coeff ij.2)).coeff 2 =
        ∑ i : Fin d, ∑ j : Fin d, ∑ ij ∈ Finset.antidiagonal n,
          c i j r * (((P i).coeff ij.1).coeff 1 * ((Q j).coeff ij.2).coeff 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij _ ↦ by
        rw [(coeff_mul_zero_of_zero (hP0 i ij.1) (hQ0 j ij.2)).2.2]
    rw [h1]
    trans ∑ ij ∈ Finset.antidiagonal n, ∑ i : Fin d, ∑ j : Fin d,
        c i j r * (((P i).coeff ij.1).coeff 1 * ((Q j).coeff ij.2).coeff 1)
    · calc ∑ i : Fin d, ∑ j : Fin d, ∑ ij ∈ Finset.antidiagonal n,
            c i j r * (((P i).coeff ij.1).coeff 1 * ((Q j).coeff ij.2).coeff 1)
        _ = ∑ i : Fin d, ∑ ij ∈ Finset.antidiagonal n, ∑ j : Fin d,
            c i j r * (((P i).coeff ij.1).coeff 1 * ((Q j).coeff ij.2).coeff 1) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ ij ∈ Finset.antidiagonal n, ∑ i : Fin d, ∑ j : Fin d,
            c i j r * (((P i).coeff ij.1).coeff 1 * ((Q j).coeff ij.2).coeff 1) :=
            Finset.sum_comm
    · refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [adCoord_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Algebra.algebraMap_self, RingHom.id_apply, mul_assoc]

private lemma coeff_zero_one_two_iterAdPoly_ge_two {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    {P Q : Fin d → Polynomial (Polynomial ℝ)}
    (hP0 : ∀ i n, ((P i).coeff n).coeff 0 = 0) (hQ0 : ∀ j n, ((Q j).coeff n).coeff 0 = 0) :
    ∀ k : ℕ, 2 ≤ k → ∀ (r : Fin d) (n : ℕ),
      ((iterAdPoly c P k Q r).coeff n).coeff 0 = 0 ∧
        ((iterAdPoly c P k Q r).coeff n).coeff 1 = 0 ∧
        ((iterAdPoly c P k Q r).coeff n).coeff 2 = 0 := by
  intro k hk
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  clear hk
  induction m with
  | zero =>
    intro r n
    rw [add_zero, iterAdPoly_succ, iterAdPoly_succ, iterAdPoly_zero]
    have h1 := coeff_zero_one_two_adPoly c hP0 hQ0
    have h2 := coeff_zero_one_two_adPoly c hP0 (fun j m ↦ (h1 j m).1) r n
    refine ⟨h2.1, h2.2.1, ?_⟩
    rw [h2.2.2]
    exact Finset.sum_eq_zero fun ij _ ↦ by
      rw [adCoord_def]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [(h1 j ij.2).2.1, mul_zero]
  | succ m ih =>
    intro r n
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, iterAdPoly_succ]
    have h2 := coeff_zero_one_two_adPoly c hP0 (fun j l ↦ (ih j l).1) r n
    refine ⟨h2.1, h2.2.1, ?_⟩
    rw [h2.2.2]
    exact Finset.sum_eq_zero fun ij _ ↦ by
      rw [adCoord_def]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [(ih j ij.2).2.1, mul_zero]

/-- Coefficients of degree $0, 1, 2$ of `bchCoord c U V` when $U(0) = V(0) = 0$. -/
theorem bchCoord_coeff_zero_one_two {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r)
    {U V : Fin d → Polynomial ℝ}
    (hU0 : ∀ i, (U i).coeff 0 = 0) (hV0 : ∀ j, (V j).coeff 0 = 0) :
    (∀ r, (bchCoord c U V r).coeff 0 = 0) ∧
    (∀ r, (bchCoord c U V r).coeff 1 = (U r).coeff 1 + (V r).coeff 1) ∧
    (∀ r, (bchCoord c U V r).coeff 2 = (U r).coeff 2 + (V r).coeff 2 +
      (1 / 2 : ℝ) * adCoord c (fun i ↦ (U i).coeff 1) (fun j ↦ (V j).coeff 1) r) := by
  let Z := bchPoly c U V
  have hZ0 : ∀ m : ℕ, ∀ r : Fin d, r.val < m → ∀ n : ℕ, ((Z r).coeff n).coeff 0 = 0 ∧
      ((Z r).coeff n).coeff 1 =
        (if n = 0 then (U r).coeff 1 else if n = 1 then (V r).coeff 1 else 0) := by
    intro m
    induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr n
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | heq
      · exact ih r hlt n
      · have hZlt : ∀ i : Fin d, i.val < r.val → ∀ l : ℕ, ((Z i).coeff l).coeff 0 = 0 :=
          fun i hi l ↦ (ih i (by omega) l).1
        cases n with
        | zero =>
          have hev : (Z r).coeff 0 = U r := by
            rw [Polynomial.coeff_zero_eq_eval_zero]; exact bchPoly_eval_zero c U V r
          rw [hev]; exact ⟨hU0 r, by simp⟩
        | succ n =>
          have hder := congrArg (fun p : Polynomial (Polynomial ℝ) ↦ p.coeff n)
            (bchPoly_derivative hstrict U V r)
          rw [Polynomial.coeff_derivative] at hder
          have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
          have hmul_eq : (((Z r).coeff (n + 1)) * Polynomial.C ((n : ℝ) + 1)) =
              (Polynomial.C (V r) - ∑ k ∈ Finset.Ico 1 d,
                Polynomial.C (algebraMap ℝ (Polynomial ℝ)
                  ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
                  iterAdPoly c Z k (fun j ↦ (Z j).derivative) r).coeff n := by
            simpa [Z, Polynomial.C_add, Polynomial.C_eq_natCast] using hder
          have hcoeff_Z (q : ℕ) : ((Z r).coeff (n + 1)).coeff q =
              ((n : ℝ) + 1)⁻¹ * ((Polynomial.C (V r) - ∑ k ∈ Finset.Ico 1 d,
                Polynomial.C (algebraMap ℝ (Polynomial ℝ)
                  ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
                  iterAdPoly c Z k (fun j ↦ (Z j).derivative) r).coeff n).coeff q := by
            have hq := congrArg (fun p : Polynomial ℝ ↦ p.coeff q) hmul_eq
            rw [Polynomial.coeff_mul_C] at hq
            field_simp [hne]; linarith
          have htail01 (q : ℕ) (hq : q ≤ 1) :
              ((∑ k ∈ Finset.Ico 1 d,
                Polynomial.C (algebraMap ℝ (Polynomial ℝ)
                  ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
                  iterAdPoly c Z k (fun j ↦ (Z j).derivative) r).coeff n).coeff q = 0 := by
            rw [coeff_finset_sum_poly, coeff_finset_sum_poly]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rw [Polynomial.coeff_C_mul, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
            rcases Nat.exists_eq_succ_of_ne_zero
              (by have := (Finset.mem_Ico.mp hk).1; omega : k ≠ 0) with ⟨k', rfl⟩
            have hcongr : iterAdPoly c Z (k' + 1) (fun j ↦ (Z j).derivative) r =
                iterAdPoly c (truncFin r Z) (k' + 1)
                  (fun j ↦ (truncFin r Z j).derivative) r := by
              refine iterAdPoly_congr_lt hstrict (Nat.succ_pos _)
                (fun i hi ↦ (truncFin_apply_of_lt hi Z).symm)
                (fun j hj ↦ by rw [truncFin_apply_of_lt hj Z])
            rw [hcongr, iterAdPoly_succ]
            have hT0 : ∀ i l, ((truncFin r Z i).coeff l).coeff 0 = 0 := fun i l ↦ by
              by_cases hi : i.val < r.val
              · rw [truncFin_apply_of_lt hi Z]; exact hZlt i hi l
              · rw [truncFin_apply_of_le (not_lt.mp hi) Z]; simp
            have hT'0 : ∀ j l, (((truncFin r Z j).derivative).coeff l).coeff 0 = 0 := fun j l ↦ by
              rw [Polynomial.coeff_derivative]
              have hcl : ((truncFin r Z j).coeff (l + 1) * Polynomial.C ((l : ℝ) + 1)).coeff 0 =
                  0 := by rw [Polynomial.coeff_mul_C, hT0 j (l + 1), zero_mul]
              simpa [Polynomial.C_add, Polynomial.C_eq_natCast] using hcl
            have hiter0 : ∀ m' j l,
                ((iterAdPoly c (truncFin r Z) m'
                  (fun a ↦ (truncFin r Z a).derivative) j).coeff l).coeff 0 = 0 := by
              intro m'
              induction m' with
              | zero => exact hT'0
              | succ m' ihm =>
                intro j l; rw [iterAdPoly_succ]
                exact (coeff_zero_one_two_adPoly c hT0 ihm j l).1
            have had := coeff_zero_one_two_adPoly c hT0 (hiter0 k') r n
            have hq0 : ((adPoly c (truncFin r Z)
                (iterAdPoly c (truncFin r Z) k' (fun a ↦ (truncFin r Z a).derivative)) r).coeff
                n).coeff q = 0 := by
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with rfl | rfl
              · exact had.1
              · exact had.2.1
            rw [hq0, mul_zero]
          refine ⟨?_, ?_⟩
          · rw [hcoeff_Z 0, Polynomial.coeff_sub, Polynomial.coeff_sub, htail01 0 (by omega),
              sub_zero]
            cases n with
            | zero => rw [Polynomial.coeff_C_zero, hV0 r, mul_zero]
            | succ n => rw [Polynomial.coeff_C_succ, Polynomial.coeff_zero, mul_zero]
          · rw [hcoeff_Z 1, Polynomial.coeff_sub, Polynomial.coeff_sub, htail01 1 le_rfl, sub_zero]
            cases n with
            | zero => simp
            | succ n => simp
  have hZall0 : ∀ i n, ((Z i).coeff n).coeff 0 = 0 := fun i n ↦ (hZ0 d i i.isLt n).1
  have hZall1 : ∀ i n, ((Z i).coeff n).coeff 1 =
      (if n = 0 then (U i).coeff 1 else if n = 1 then (V i).coeff 1 else 0) :=
    fun i n ↦ (hZ0 d i i.isLt n).2
  have hZ'all0 : ∀ j n, (((Z j).derivative).coeff n).coeff 0 = 0 := fun j n ↦ by
    rw [Polynomial.coeff_derivative]
    have : ((Z j).coeff (n + 1) * Polynomial.C ((n : ℝ) + 1)).coeff 0 = 0 := by
      rw [Polynomial.coeff_mul_C, hZall0 j (n + 1), zero_mul]
    simpa [Polynomial.C_add, Polynomial.C_eq_natCast] using this
  have hZ'all1 : ∀ j n, (((Z j).derivative).coeff n).coeff 1 =
      (if n = 0 then (V j).coeff 1 else 0) := fun j n ↦ by
    rw [Polynomial.coeff_derivative]
    have h1 : (((Z j).coeff (n + 1)) * Polynomial.C ((n : ℝ) + 1)).coeff 1 =
        ((Z j).coeff (n + 1)).coeff 1 * ((n : ℝ) + 1) := by rw [Polynomial.coeff_mul_C]
    have h2 : (((Z j).coeff (n + 1)) * ((n : Polynomial ℝ) + 1)).coeff 1 =
        ((Z j).coeff (n + 1)).coeff 1 * ((n : ℝ) + 1) := by
      simpa [Polynomial.C_add, Polynomial.C_eq_natCast] using h1
    rw [h2, hZall1 j (n + 1)]
    cases n with
    | zero => simp
    | succ n => simp
  have hZ2 (r : Fin d) (n : ℕ) : ((Z r).coeff n).coeff 2 =
      if n = 0 then (U r).coeff 2
      else if n = 1 then (V r).coeff 2 +
        (1 / 2 : ℝ) * adCoord c (fun i ↦ (U i).coeff 1) (fun j ↦ (V j).coeff 1) r
      else 0 := by
    cases n with
    | zero =>
      have hev : (Z r).coeff 0 = U r := by
        rw [Polynomial.coeff_zero_eq_eval_zero]; exact bchPoly_eval_zero c U V r
      simp [hev]
    | succ n =>
      have hder := congrArg (fun p : Polynomial (Polynomial ℝ) ↦ p.coeff n)
        (bchPoly_derivative hstrict U V r)
      rw [Polynomial.coeff_derivative] at hder
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hmul_eq : (((Z r).coeff (n + 1)) * Polynomial.C ((n : ℝ) + 1)) =
          (Polynomial.C (V r) - ∑ k ∈ Finset.Ico 1 d,
            Polynomial.C (algebraMap ℝ (Polynomial ℝ)
              ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
              iterAdPoly c Z k (fun j ↦ (Z j).derivative) r).coeff n := by
        simpa [Z, Polynomial.C_add, Polynomial.C_eq_natCast] using hder
      have hq := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) hmul_eq
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_sub, Polynomial.coeff_sub,
        coeff_finset_sum_poly, coeff_finset_sum_poly] at hq
      have hsum2 : ∑ k ∈ Finset.Ico 1 d,
          ((Polynomial.C (algebraMap ℝ (Polynomial ℝ)
            ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
            iterAdPoly c Z k (fun j ↦ (Z j).derivative) r).coeff n).coeff 2 =
          if n = 0 then (-1 / 2 : ℝ) *
            adCoord c (fun i ↦ (U i).coeff 1) (fun j ↦ (V j).coeff 1) r
          else 0 := by
        have hhd : 1 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) r.isLt)
        by_cases hd2 : 1 < d
        · rw [Finset.sum_eq_single 1]
          · rw [Polynomial.coeff_C_mul, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul,
              iterAdPoly_succ, iterAdPoly_zero,
              (coeff_zero_one_two_adPoly c hZall0 hZ'all0 r n).2.2]
            have hanti : ∑ ij ∈ Finset.antidiagonal n,
                adCoord c (fun i ↦ ((Z i).coeff ij.1).coeff 1)
                  (fun j ↦ (((Z j).derivative).coeff ij.2).coeff 1) r =
                if n = 0 then adCoord c (fun i ↦ (U i).coeff 1) (fun j ↦ (V j).coeff 1) r
                else 0 := by
              cases n with
              | zero =>
                simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ↓reduceIte]
                congr 1 <;> funext a <;> simp [hZall1, hZ'all1]
              | succ n =>
                simp only [Nat.succ_ne_zero, ↓reduceIte]
                refine Finset.sum_eq_zero fun ij hij ↦ ?_
                have hsum_ij := Finset.mem_antidiagonal.mp hij
                by_cases h2 : ij.2 = 0
                · have h1 : ij.1 = n + 1 := by omega
                  cases n with
                  | zero =>
                    have hUeq : (fun i ↦ ((Z i).coeff ij.1).coeff 1) = fun i ↦ (V i).coeff 1 := by
                      funext i; rw [h1, hZall1]; simp
                    have hVeq : (fun j ↦ (((Z j).derivative).coeff ij.2).coeff 1) =
                        fun j ↦ (V j).coeff 1 := by funext j; rw [h2, hZ'all1]; simp
                    rw [hUeq, hVeq, adCoord_def]
                    have hneg := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
                      (f := fun i j : Fin d ↦
                        algebraMap ℝ ℝ (c i j r) * (V i).coeff 1 * (V j).coeff 1)
                    have hsk : ∑ i : Fin d, ∑ j : Fin d,
                        c i j r * (V i).coeff 1 * (V j).coeff 1 =
                        -(∑ i : Fin d, ∑ j : Fin d,
                          c i j r * (V i).coeff 1 * (V j).coeff 1) := by
                      calc ∑ i : Fin d, ∑ j : Fin d, c i j r * (V i).coeff 1 * (V j).coeff 1
                        _ = ∑ j : Fin d, ∑ i : Fin d,
                              c i j r * (V i).coeff 1 * (V j).coeff 1 := Finset.sum_comm
                        _ = ∑ j : Fin d, ∑ i : Fin d,
                              -(c j i r * (V j).coeff 1 * (V i).coeff 1) := by
                              refine Finset.sum_congr rfl fun j _ ↦
                                Finset.sum_congr rfl fun i _ ↦ by rw [hskew i j r]; ring
                        _ = -(∑ i : Fin d, ∑ j : Fin d,
                              c i j r * (V i).coeff 1 * (V j).coeff 1) := by
                              simp only [Finset.sum_neg_distrib]
                    simp only [Algebra.algebraMap_self, RingHom.id_apply]; linarith
                  | succ n' =>
                    rw [adCoord_def]
                    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
                      rw [h1, hZall1]; simp
                · rw [adCoord_def]
                  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
                    rw [hZ'all1]; simp [h2]
            rw [hanti]
            split_ifs <;> norm_num
          · intro k hk hkne
            rw [Polynomial.coeff_C_mul, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
            have hk2 : 2 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
            rw [(coeff_zero_one_two_iterAdPoly_ge_two c hZall0 hZ'all0 k hk2 r n).2.2, mul_zero]
          · intro h1; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, hd2⟩) h1
        · have hd1 : d = 1 := by omega
          have hIco : Finset.Ico 1 d = ∅ := by ext k; simp [hd1]
          rw [hIco, Finset.sum_empty]
          have had0 : adCoord c (fun i ↦ (U i).coeff 1) (fun j ↦ (V j).coeff 1) r = 0 := by
            rw [adCoord_def]
            exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
              have hij : r ≤ max i j := by omega
              rw [hstrict i j r hij]; simp
          rw [had0, mul_zero]; split_ifs <;> rfl
      rw [hsum2] at hq
      cases n with
      | zero =>
        simp only [Nat.cast_zero, zero_add, mul_one, Polynomial.coeff_C_zero, ↓reduceIte] at hq
        simp only [Nat.succ_ne_zero, ↓reduceIte]; linarith
      | succ n =>
        simp only [Polynomial.coeff_C_succ, Polynomial.coeff_zero, Nat.succ_ne_zero, ↓reduceIte,
          sub_zero] at hq
        have hz : ((Z r).coeff (n + 1 + 1)).coeff 2 = 0 := by
          have : ((Z r).coeff (n + 1 + 1)).coeff 2 * (((n + 1 : ℕ) : ℝ) + 1) = 0 := by
            simpa using hq
          have hpos : (((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
          exact (mul_eq_zero.mp this).resolve_right hpos
        simp [hz]
  have hev_coeff (r : Fin d) (k : ℕ) :
      (bchCoord c U V r).coeff k =
        ∑ n ∈ Finset.range ((Z r).natDegree + 1), ((Z r).coeff n).coeff k := by
    rw [bchCoord_def, Polynomial.eval_eq_sum_range' (Nat.lt_succ_self (Z r).natDegree),
      coeff_finset_sum_poly]
    refine Finset.sum_congr rfl fun n _ ↦ by simp [Z]
  have hsum_range (f : ℕ → ℝ) (D : ℕ) (h0 : ∀ n, 1 < n → f n = 0) :
      ∑ n ∈ Finset.range (D + 1), f n = f 0 + (if 1 ≤ D then f 1 else 0) := by
    cases D with
    | zero => simp
    | succ D =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : ∑ x ∈ Finset.range D, f (x + 1 + 1) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ h0 _ (by omega)
      rw [hrest, zero_add]; simp [add_comm]
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [hev_coeff]
    exact Finset.sum_eq_zero fun n _ ↦ hZall0 r n
  · rw [hev_coeff]
    have heq : ∑ n ∈ Finset.range ((Z r).natDegree + 1), ((Z r).coeff n).coeff 1 =
        (U r).coeff 1 + (if 1 ≤ (Z r).natDegree then (V r).coeff 1 else 0) := by
      have h := hsum_range (fun n ↦ ((Z r).coeff n).coeff 1) (Z r).natDegree
        (fun n hn ↦ by rw [hZall1]; simp [show n ≠ 0 by omega, show n ≠ 1 by omega])
      rw [h, hZall1, hZall1]; simp
    rw [heq]
    split_ifs with h1
    · rfl
    · have hZdeg : (Z r).natDegree = 0 := by omega
      have h10 : ((Z r).coeff 1).coeff 1 = 0 := by
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Z r).natDegree < 1),
          Polynomial.coeff_zero]
      rw [hZall1] at h10
      simp only [Nat.one_ne_zero, ↓reduceIte] at h10
      rw [h10, add_zero]
  · rw [hev_coeff]
    have heq : ∑ n ∈ Finset.range ((Z r).natDegree + 1), ((Z r).coeff n).coeff 2 =
        (U r).coeff 2 + (if 1 ≤ (Z r).natDegree then (V r).coeff 2 +
          (1 / 2 : ℝ) * adCoord c (fun i ↦ (U i).coeff 1) (fun j ↦ (V j).coeff 1) r else 0) := by
      have h := hsum_range (fun n ↦ ((Z r).coeff n).coeff 2) (Z r).natDegree
        (fun n hn ↦ by rw [hZ2]; simp [show n ≠ 0 by omega, show n ≠ 1 by omega])
      rw [h, hZ2, hZ2]; simp
    rw [heq]
    split_ifs with h1
    · ring
    · have hZdeg : (Z r).natDegree = 0 := by omega
      have h10 : ((Z r).coeff 1).coeff 2 = 0 := by
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Z r).natDegree < 1),
          Polynomial.coeff_zero]
      rw [hZ2] at h10
      simp only [Nat.one_ne_zero, ↓reduceIte] at h10
      linarith

/-- The $t^2$ coefficient of the coordinate commutator
$((t e_i * t e_j) * (-t e_i * -t e_j))_r$ equals the structure constant $c_{i,j}^r$. -/
theorem bchCoord_comm_coeff_two {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r) (i j r : Fin d) :
    (bchCoord c
      (bchCoord c (Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) i Polynomial.X)
        (Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) j Polynomial.X))
      (bchCoord c (-(Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) i Polynomial.X))
        (-(Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) j Polynomial.X))) r).coeff 2 =
      c i j r := by
  let ei : Fin d → Polynomial ℝ := Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) i Polynomial.X
  let ej : Fin d → Polynomial ℝ := Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) j Polynomial.X
  have hei0 : ∀ a, (ei a).coeff 0 = 0 := fun a ↦ by
    by_cases ha : a = i <;> simp [ei, ha]
  have hej0 : ∀ a, (ej a).coeff 0 = 0 := fun a ↦ by
    by_cases ha : a = j <;> simp [ej, ha]
  have hnei0 : ∀ a, ((-ei) a).coeff 0 = 0 := fun a ↦ by simp [hei0 a]
  have hnej0 : ∀ a, ((-ej) a).coeff 0 = 0 := fun a ↦ by simp [hej0 a]
  have h1 := bchCoord_coeff_zero_one_two hstrict hskew hei0 hej0
  have h2 := bchCoord_coeff_zero_one_two hstrict hskew hnei0 hnej0
  have h3 := bchCoord_coeff_zero_one_two hstrict hskew h1.1 h2.1
  rw [h3.2.2 r, h1.2.2 r, h2.2.2 r]
  have hei2 : (ei r).coeff 2 = 0 := by
    by_cases hr : r = i
    · subst hr; simp [ei, Polynomial.coeff_X]
    · simp [ei, hr]
  have hej2 : (ej r).coeff 2 = 0 := by
    by_cases hr : r = j
    · subst hr; simp [ej, Polynomial.coeff_X]
    · simp [ej, hr]
  have hnei2 : ((-ei) r).coeff 2 = 0 := by simp [hei2]
  have hnej2 : ((-ej) r).coeff 2 = 0 := by simp [hej2]
  rw [hei2, hej2, hnei2, hnej2, zero_add, zero_add]
  have hneg_ad : adCoord c (fun a ↦ ((-ei) a).coeff 1) (fun b ↦ ((-ej) b).coeff 1) r =
      adCoord c (fun a ↦ (ei a).coeff 1) (fun b ↦ (ej b).coeff 1) r := by
    simp only [adCoord_def, Pi.neg_apply, Polynomial.coeff_neg]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hzero_ad : adCoord c (fun a ↦ (bchCoord c ei ej a).coeff 1)
      (fun b ↦ (bchCoord c (-ei) (-ej) b).coeff 1) r = 0 := by
    have hv : ∀ a, (bchCoord c (-ei) (-ej) a).coeff 1 = -(bchCoord c ei ej a).coeff 1 := fun a ↦ by
      rw [h1.2.1 a, h2.2.1 a]; simp; ring
    simp only [adCoord_def, hv, Algebra.algebraMap_self, RingHom.id_apply]
    have hsk : ∑ a : Fin d, ∑ b : Fin d,
        c a b r * (bchCoord c ei ej a).coeff 1 * -(bchCoord c ei ej b).coeff 1 =
        -(∑ a : Fin d, ∑ b : Fin d,
          c a b r * (bchCoord c ei ej a).coeff 1 * -(bchCoord c ei ej b).coeff 1) := by
      calc ∑ a : Fin d, ∑ b : Fin d,
            c a b r * (bchCoord c ei ej a).coeff 1 * -(bchCoord c ei ej b).coeff 1
        _ = ∑ b : Fin d, ∑ a : Fin d,
              c a b r * (bchCoord c ei ej a).coeff 1 * -(bchCoord c ei ej b).coeff 1 :=
            Finset.sum_comm
        _ = ∑ b : Fin d, ∑ a : Fin d,
              -(c b a r * (bchCoord c ei ej b).coeff 1 * -(bchCoord c ei ej a).coeff 1) := by
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
              rw [hskew a b r]; ring
        _ = -(∑ a : Fin d, ∑ b : Fin d,
              c a b r * (bchCoord c ei ej a).coeff 1 * -(bchCoord c ei ej b).coeff 1) := by
            simp only [Finset.sum_neg_distrib]
    linarith
  have had_ij : adCoord c (fun a ↦ (ei a).coeff 1) (fun b ↦ (ej b).coeff 1) r = c i j r := by
    rw [adCoord_def, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [ei, ej]
      · intro b _ hb; simp [ej, hb]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ ↦ by simp [ei, ha]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hneg_ad, hzero_ad, had_ij]; ring

/-! ### Section 3: Weighted Polynomial Degrees and Discrete Derivative Drop -/

/-- Weighted degree predicate on polynomial coordinate vectors: every coordinate $r$ vanishes
whenever $\deg(r) < d_0$ and otherwise has polynomial degree at most $\deg(r) - d_0$. -/
def HasWeightedDeg {d : ℕ} (deg : Fin d → ℕ) (d₀ : ℕ) (U : Fin d → Polynomial ℝ) : Prop :=
  ∀ r : Fin d, (deg r < d₀ → U r = 0) ∧ (U r).natDegree ≤ deg r - d₀

@[simp] theorem hasWeightedDeg_iff {d : ℕ} (deg : Fin d → ℕ) (d₀ : ℕ)
    (U : Fin d → Polynomial ℝ) :
    HasWeightedDeg deg d₀ U ↔
      ∀ r : Fin d, (deg r < d₀ → U r = 0) ∧ (U r).natDegree ≤ deg r - d₀ := Iff.rfl

private def HasWeightedDegAt (deg_r d₀ : ℕ) (p : Polynomial ℝ) : Prop :=
  (deg_r < d₀ → p = 0) ∧ p.natDegree ≤ deg_r - d₀

private lemma hasWeightedDegAt_zero (deg_r d₀ : ℕ) : HasWeightedDegAt deg_r d₀ 0 :=
  ⟨fun _ ↦ rfl, by simp⟩

private lemma hasWeightedDegAt_add {deg_r d₀ : ℕ} {p q : Polynomial ℝ}
    (hp : HasWeightedDegAt deg_r d₀ p) (hq : HasWeightedDegAt deg_r d₀ q) :
    HasWeightedDegAt deg_r d₀ (p + q) :=
  ⟨fun h ↦ by rw [hp.1 h, hq.1 h, add_zero],
    (Polynomial.natDegree_add_le p q).trans (max_le hp.2 hq.2)⟩

private lemma hasWeightedDegAt_neg {deg_r d₀ : ℕ} {p : Polynomial ℝ}
    (hp : HasWeightedDegAt deg_r d₀ p) : HasWeightedDegAt deg_r d₀ (-p) :=
  ⟨fun h ↦ by rw [hp.1 h, neg_zero], by simpa using hp.2⟩

private lemma hasWeightedDegAt_sub {deg_r d₀ : ℕ} {p q : Polynomial ℝ}
    (hp : HasWeightedDegAt deg_r d₀ p) (hq : HasWeightedDegAt deg_r d₀ q) :
    HasWeightedDegAt deg_r d₀ (p - q) := by
  rw [sub_eq_add_neg]; exact hasWeightedDegAt_add hp (hasWeightedDegAt_neg hq)

private lemma hasWeightedDegAt_C_mul {deg_r d₀ : ℕ} (a : ℝ) {p : Polynomial ℝ}
    (hp : HasWeightedDegAt deg_r d₀ p) : HasWeightedDegAt deg_r d₀ (Polynomial.C a * p) :=
  ⟨fun h ↦ by rw [hp.1 h, mul_zero],
    (Polynomial.natDegree_C_mul_le a p).trans hp.2⟩

private lemma hasWeightedDegAt_sum {ι : Type*} (s : Finset ι) {deg_r d₀ : ℕ}
    {f : ι → Polynomial ℝ} (hf : ∀ i ∈ s, HasWeightedDegAt deg_r d₀ (f i)) :
    HasWeightedDegAt deg_r d₀ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasWeightedDegAt_zero deg_r d₀
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasWeightedDegAt_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasWeightedDegAt_mono {deg_r d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {p : Polynomial ℝ}
    (hp : HasWeightedDegAt deg_r d₂ p) : HasWeightedDegAt deg_r d₁ p :=
  ⟨fun h ↦ hp.1 (lt_of_lt_of_le h hle), hp.2.trans (Nat.sub_le_sub_left hle deg_r)⟩

private lemma hasWeightedDegAt_mul {deg_i deg_j deg_r d₁ d₂ : ℕ}
    (hgr : deg_i + deg_j ≤ deg_r) {p q : Polynomial ℝ}
    (hp : HasWeightedDegAt deg_i d₁ p) (hq : HasWeightedDegAt deg_j d₂ q) :
    HasWeightedDegAt deg_r (d₁ + d₂) (p * q) := by
  refine ⟨fun hlt ↦ ?_, ?_⟩
  · by_cases hi : deg_i < d₁
    · rw [hp.1 hi, zero_mul]
    · have hj : deg_j < d₂ := by omega
      rw [hq.1 hj, mul_zero]
  · by_cases hi : deg_i < d₁
    · rw [hp.1 hi, zero_mul]; simp
    · by_cases hj : deg_j < d₂
      · rw [hq.1 hj, mul_zero]; simp
      · exact (Polynomial.natDegree_mul_le).trans (by have := hp.2; have := hq.2; omega)

theorem hasWeightedDeg_zero {d : ℕ} (deg : Fin d → ℕ) (d₀ : ℕ) :
    HasWeightedDeg deg d₀ 0 := fun _ ↦ hasWeightedDegAt_zero _ _

theorem HasWeightedDeg.add {d : ℕ} {deg : Fin d → ℕ} {d₀ : ℕ} {U V : Fin d → Polynomial ℝ}
    (hU : HasWeightedDeg deg d₀ U) (hV : HasWeightedDeg deg d₀ V) :
    HasWeightedDeg deg d₀ (U + V) := fun r ↦ hasWeightedDegAt_add (hU r) (hV r)

theorem HasWeightedDeg.neg {d : ℕ} {deg : Fin d → ℕ} {d₀ : ℕ} {U : Fin d → Polynomial ℝ}
    (hU : HasWeightedDeg deg d₀ U) : HasWeightedDeg deg d₀ (-U) :=
  fun r ↦ hasWeightedDegAt_neg (hU r)

theorem HasWeightedDeg.mono {d : ℕ} {deg : Fin d → ℕ} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    {U : Fin d → Polynomial ℝ} (hU : HasWeightedDeg deg d₂ U) :
    HasWeightedDeg deg d₁ U := fun r ↦ hasWeightedDegAt_mono hle (hU r)

private lemma hasWeightedDegAt_adPoly {d : ℕ} {deg : Fin d → ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hgr : ∀ i j r : Fin d, c i j r ≠ 0 → deg i + deg j ≤ deg r)
    {d₁ d₂ : ℕ} {P Q : Fin d → Polynomial (Polynomial ℝ)} {r : Fin d}
    (hP' : ∀ i, (∃ j, c i j r ≠ 0) → ∀ k, HasWeightedDegAt (deg i) d₁ ((P i).coeff k))
    (hQ' : ∀ j, (∃ i, c i j r ≠ 0) → ∀ k, HasWeightedDegAt (deg j) d₂ ((Q j).coeff k))
    (n : ℕ) :
    HasWeightedDegAt (deg r) (d₁ + d₂) ((adPoly c P Q r).coeff n) := by
  rw [adPoly_def, coeff_finset_sum_poly]
  refine hasWeightedDegAt_sum _ fun i _ ↦ ?_
  rw [coeff_finset_sum_poly]
  refine hasWeightedDegAt_sum _ fun j _ ↦ ?_
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.algebraMap_eq, Polynomial.coeff_mul]
  by_cases hcij : c i j r = 0
  · simp [hcij, hasWeightedDegAt_zero]
  · refine hasWeightedDegAt_C_mul (c i j r) (hasWeightedDegAt_sum _ fun ij _ ↦ ?_)
    exact hasWeightedDegAt_mul (hgr i j r hcij)
      (hP' i ⟨j, hcij⟩ ij.1) (hQ' j ⟨i, hcij⟩ ij.2)

private lemma hasWeightedDegAt_adPoly_all {d : ℕ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ}
    (hgr : ∀ i j r : Fin d, c i j r ≠ 0 → deg i + deg j ≤ deg r)
    {d₁ d₂ : ℕ} {P Q : Fin d → Polynomial (Polynomial ℝ)}
    (hP : ∀ i k, HasWeightedDegAt (deg i) d₁ ((P i).coeff k))
    (hQ : ∀ j k, HasWeightedDegAt (deg j) d₂ ((Q j).coeff k))
    (r : Fin d) (n : ℕ) :
    HasWeightedDegAt (deg r) (d₁ + d₂) ((adPoly c P Q r).coeff n) :=
  hasWeightedDegAt_adPoly hgr (fun i _ k ↦ hP i k) (fun j _ k ↦ hQ j k) n

private lemma hasWeightedDegAt_derivative_coeff {deg_r d₀ : ℕ} {p : Polynomial (Polynomial ℝ)}
    (hp : ∀ k, HasWeightedDegAt deg_r d₀ (p.coeff k)) (n : ℕ) :
    HasWeightedDegAt deg_r d₀ (p.derivative.coeff n) := by
  rw [Polynomial.coeff_derivative]
  have h1 : p.coeff (n + 1) * ((n : Polynomial ℝ) + 1) =
      Polynomial.C ((n : ℝ) + 1) * p.coeff (n + 1) := by
    rw [mul_comm, Polynomial.C_add, Polynomial.C_1, Polynomial.C_eq_natCast]
  rw [h1]
  exact hasWeightedDegAt_C_mul _ (hp (n + 1))

private lemma hasWeightedDegAt_integratePoly_coeff {deg_r d₀ : ℕ}
    {p : Polynomial (Polynomial ℝ)}
    (hp : ∀ k, HasWeightedDegAt deg_r d₀ (p.coeff k)) (n : ℕ) :
    HasWeightedDegAt deg_r d₀ ((integratePoly p).coeff n) := by
  cases n with
  | zero => rw [coeff_integratePoly_zero]; exact hasWeightedDegAt_zero _ _
  | succ n =>
    rw [coeff_integratePoly_succ, Polynomial.algebraMap_eq]
    exact hasWeightedDegAt_C_mul _ (hp n)

private lemma hasWeightedDegAt_eval_one {deg_r d₀ : ℕ} {p : Polynomial (Polynomial ℝ)}
    (hp : ∀ k, HasWeightedDegAt deg_r d₀ (p.coeff k)) :
    HasWeightedDegAt deg_r d₀ (p.eval 1) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self p.natDegree)]
  refine hasWeightedDegAt_sum _ fun k _ ↦ ?_
  simpa using hp k

private lemma hasWeightedDegAt_bchPolyAux {d : ℕ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ}
    (hgr : ∀ i j r : Fin d, c i j r ≠ 0 → deg i + deg j ≤ deg r)
    {d₀ : ℕ} {U V : Fin d → Polynomial ℝ}
    (hU : HasWeightedDeg deg d₀ U) (hV : HasWeightedDeg deg d₀ V) :
    ∀ (m : ℕ) (r : Fin d) (k : ℕ), HasWeightedDegAt (deg r) d₀ ((bchPolyAux c U V m r).coeff k)
  | 0, _, _ => by simp [bchPolyAux, hasWeightedDegAt_zero]
  | m + 1, r, k => by
    have ih := hasWeightedDegAt_bchPolyAux hgr hU hV m
    have ih' : ∀ j l, HasWeightedDegAt (deg j) d₀ (((bchPolyAux c U V m j).derivative).coeff l) :=
      fun j l ↦ hasWeightedDegAt_derivative_coeff (ih j) l
    have hiter : ∀ t j l, HasWeightedDegAt (deg j) d₀
        ((iterAdPoly c (bchPolyAux c U V m) t
          (fun a ↦ (bchPolyAux c U V m a).derivative) j).coeff l) := by
      intro t
      induction t with
      | zero => exact ih'
      | succ t iht =>
        intro j l; rw [iterAdPoly_succ]
        exact hasWeightedDegAt_mono (Nat.le_add_left d₀ d₀)
          (hasWeightedDegAt_adPoly_all hgr ih iht j l)
    rw [bchPolyAux_succ]
    split_ifs with hlt heq
    · exact ih r k
    · rw [Polynomial.coeff_add]
      refine hasWeightedDegAt_add ?_ (hasWeightedDegAt_integratePoly_coeff (fun n ↦ ?_) k)
      · cases k with
        | zero => rw [Polynomial.coeff_C_zero]; exact hU r
        | succ _ => rw [Polynomial.coeff_C_succ]; exact hasWeightedDegAt_zero _ _
      · rw [Polynomial.coeff_sub, coeff_finset_sum_poly]
        refine hasWeightedDegAt_sub ?_ (hasWeightedDegAt_sum _ fun t _ ↦ ?_)
        · cases n with
          | zero => rw [Polynomial.coeff_C_zero]; exact hV r
          | succ _ => rw [Polynomial.coeff_C_succ]; exact hasWeightedDegAt_zero _ _
        · rw [Polynomial.coeff_C_mul, Polynomial.algebraMap_eq]
          exact hasWeightedDegAt_C_mul _ (hiter t r n)
    · simp [hasWeightedDegAt_zero]

/-- `bchCoord c` preserves `HasWeightedDeg deg d₀`. -/
theorem hasWeightedDeg_bchCoord {d : ℕ} {deg : Fin d → ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hgr : ∀ i j r : Fin d, c i j r ≠ 0 → deg i + deg j ≤ deg r)
    {d₀ : ℕ} {U V : Fin d → Polynomial ℝ}
    (hU : HasWeightedDeg deg d₀ U) (hV : HasWeightedDeg deg d₀ V) :
    HasWeightedDeg deg d₀ (bchCoord c U V) :=
  fun r ↦ hasWeightedDegAt_eval_one (hasWeightedDegAt_bchPolyAux hgr hU hV d r)

theorem hasWeightedDeg_malcevToExp {d : ℕ} {deg : Fin d → ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hgr : ∀ i j r : Fin d, c i j r ≠ 0 → deg i + deg j ≤ deg r)
    {d₀ : ℕ} {U : Fin d → Polynomial ℝ} (hU : HasWeightedDeg deg d₀ U) :
    HasWeightedDeg deg d₀ (malcevToExp c U) := by
  have haux : ∀ m : ℕ, HasWeightedDeg deg d₀ (malcevToExpAux c U m) := fun m ↦ by
    induction m with
    | zero => exact hasWeightedDeg_zero deg d₀
    | succ m ih =>
      intro r; rw [malcevToExpAux_succ]
      split_ifs with hm
      · refine hasWeightedDeg_bchCoord hgr ih (fun j ↦ ?_) r
        by_cases hj : j = ⟨m, hm⟩
        · subst hj; rw [Pi.single_eq_same]; exact hU _
        · rw [Pi.single_eq_of_ne hj]; exact hasWeightedDegAt_zero _ _
      · exact ih r
  exact haux d

theorem hasWeightedDeg_expToMalcev {d : ℕ} {deg : Fin d → ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hgr : ∀ i j r : Fin d, c i j r ≠ 0 → deg i + deg j ≤ deg r)
    {d₀ : ℕ} {U : Fin d → Polynomial ℝ} (hU : HasWeightedDeg deg d₀ U) :
    HasWeightedDeg deg d₀ (expToMalcev c U) := by
  have haux : ∀ m : ℕ, HasWeightedDeg deg d₀ (expToMalcevAux c U m) := fun m ↦ by
    induction m with
    | zero => exact hasWeightedDeg_zero deg d₀
    | succ m ih =>
      intro r; rw [expToMalcevAux_succ]
      split_ifs with hlt heq
      · exact ih r
      · have haux2 : ∀ n : ℕ, HasWeightedDeg deg d₀
            (malcevToExpAux c (expToMalcevAux c U m) n) := fun n ↦ by
          induction n with
          | zero => exact hasWeightedDeg_zero deg d₀
          | succ n ihn =>
            intro j; rw [malcevToExpAux_succ]
            split_ifs with hn
            · refine hasWeightedDeg_bchCoord hgr ihn (fun a ↦ ?_) j
              by_cases ha : a = ⟨n, hn⟩
              · subst ha; rw [Pi.single_eq_same]; exact ih _
              · rw [Pi.single_eq_of_ne ha]; exact hasWeightedDegAt_zero _ _
            · exact ihn j
        exact hasWeightedDegAt_sub (hU r) (haux2 m r)
      · exact hasWeightedDegAt_zero _ _
  exact haux d

theorem hasWeightedDeg_malcevMul {d : ℕ} {deg : Fin d → ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hgr : ∀ i j r : Fin d, c i j r ≠ 0 → deg i + deg j ≤ deg r)
    {d₀ : ℕ} {U V : Fin d → Polynomial ℝ}
    (hU : HasWeightedDeg deg d₀ U) (hV : HasWeightedDeg deg d₀ V) :
    HasWeightedDeg deg d₀ (malcevMul c U V) :=
  hasWeightedDeg_expToMalcev hgr
    (hasWeightedDeg_bchCoord hgr (hasWeightedDeg_malcevToExp hgr hU)
      (hasWeightedDeg_malcevToExp hgr hV))

theorem hasWeightedDeg_malcevInv {d : ℕ} {deg : Fin d → ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hgr : ∀ i j r : Fin d, c i j r ≠ 0 → deg i + deg j ≤ deg r)
    {d₀ : ℕ} {U : Fin d → Polynomial ℝ} (hU : HasWeightedDeg deg d₀ U) :
    HasWeightedDeg deg d₀ (malcevInv c U) :=
  hasWeightedDeg_expToMalcev hgr (hasWeightedDeg_malcevToExp hgr hU).neg

/-- Discrete-derivative weighted degree drop: if `U` has weighted degree `d₀` and `D` has
weighted degree `d₀ + 1`, then `bchCoord c (U + D) (-U)` has weighted degree `d₀ + 1`. -/
theorem hasWeightedDeg_bchCoord_add_neg {d : ℕ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r)
    (hgr : ∀ i j r : Fin d, c i j r ≠ 0 → deg i + deg j ≤ deg r)
    {d₀ : ℕ} {U D : Fin d → Polynomial ℝ}
    (hU : HasWeightedDeg deg d₀ U) (hD : HasWeightedDeg deg (d₀ + 1) D) :
    HasWeightedDeg deg (d₀ + 1) (bchCoord c (U + D) (-U)) := by
  let Z := bchPoly c (U + D) (-U)
  let L : Fin d → Polynomial (Polynomial ℝ) :=
    fun r ↦ (1 - Polynomial.X) * Polynomial.C (U r)
  let E : Fin d → Polynomial (Polynomial ℝ) := fun r ↦ Z r - L r
  have hUD : HasWeightedDeg deg d₀ (U + D) := hU.add (hD.mono (Nat.le_succ d₀))
  have hZ : ∀ i k, HasWeightedDegAt (deg i) d₀ ((Z i).coeff k) :=
    hasWeightedDegAt_bchPolyAux hgr hUD hU.neg d
  have hZ' : ∀ i k, HasWeightedDegAt (deg i) d₀ (((Z i).derivative).coeff k) :=
    fun i k ↦ hasWeightedDegAt_derivative_coeff (hZ i) k
  have hL : ∀ i k, HasWeightedDegAt (deg i) d₀ ((L i).coeff k) := fun i k ↦ by
    have hcoeff : (L i).coeff k = if k = 0 then U i else if k = 1 then -U i else 0 := by
      dsimp only [L]
      rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.X_mul]
      cases k with
      | zero => simp
      | succ k =>
        rw [Polynomial.coeff_C_succ, zero_sub, Polynomial.coeff_mul_X]
        cases k with
        | zero => simp
        | succ _ => simp
    rw [hcoeff]; split_ifs
    · exact hU i
    · exact hasWeightedDegAt_neg (hU i)
    · exact hasWeightedDegAt_zero _ _
  have hL_deriv (i : Fin d) : (L i).derivative = Polynomial.C (-U i) := by
    dsimp only [L]
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, Polynomial.derivative_C, mul_zero, add_zero, zero_sub,
      neg_one_mul, map_neg]
  have hE_step : ∀ m : ℕ, ∀ r : Fin d, r.val < m → ∀ k : ℕ,
      HasWeightedDegAt (deg r) (d₀ + 1) ((E r).coeff k) := by
    intro m
    induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | heq
      · exact ih r hlt
      · have hE_lt : ∀ i : Fin d, i.val < r.val → ∀ k,
            HasWeightedDegAt (deg i) (d₀ + 1) ((E i).coeff k) :=
          fun i hi k ↦ ih i (by omega) k
        have hE'_lt : ∀ i : Fin d, i.val < r.val → ∀ k,
            HasWeightedDegAt (deg i) (d₀ + 1) (((E i).derivative).coeff k) :=
          fun i hi k ↦ hasWeightedDegAt_derivative_coeff (hE_lt i hi) k
        have hW1 : ∀ r' : Fin d, r'.val ≤ r.val → ∀ k,
            HasWeightedDegAt (deg r') (d₀ + 1)
              ((adPoly c Z (fun j ↦ (Z j).derivative) r').coeff k) := by
          intro r' hr' k
          have hdecomp : adPoly c Z (fun j ↦ (Z j).derivative) r' =
              adPoly c L (fun j ↦ (E j).derivative) r' +
              adPoly c E (fun j ↦ (Z j).derivative) r' := by
            have hLL : adPoly c L (fun j ↦ Polynomial.C (-U j)) r' = 0 := by
              have h1 := adPoly_smul_self_eq_zero hskew (1 - Polynomial.X) 1 U
              have h2 : adPoly c L (fun j ↦ Polynomial.C (-U j)) r' =
                  -adPoly c (fun j ↦ (1 - Polynomial.X) * Polynomial.C (U j))
                    (fun j ↦ (1 : Polynomial (Polynomial ℝ)) * Polynomial.C (U j)) r' := by
                simp only [adPoly_def, L, map_neg, mul_neg, one_mul, Finset.sum_neg_distrib]
              rw [h2, congrFun h1 r', Pi.zero_apply, neg_zero]
            have hZe : ∀ j, Z j = L j + E j := fun j ↦ by dsimp only [E]; ring
            have hZ'e : ∀ j, (Z j).derivative = Polynomial.C (-U j) + (E j).derivative := fun j ↦ by
              dsimp only [E]; rw [Polynomial.derivative_sub, hL_deriv]; ring
            have hexp : adPoly c Z (fun j ↦ (Z j).derivative) r' =
                adPoly c L (fun j ↦ Polynomial.C (-U j)) r' +
                adPoly c L (fun j ↦ (E j).derivative) r' +
                adPoly c E (fun j ↦ (Z j).derivative) r' := by
              simp only [adPoly_def, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hZe i, hZ'e j]; ring
            rw [hexp, hLL, zero_add]
          rw [hdecomp, Polynomial.coeff_add]
          refine hasWeightedDegAt_add ?_ ?_
          · refine hasWeightedDegAt_mono (Nat.le_add_left (d₀ + 1) d₀) ?_
            refine hasWeightedDegAt_adPoly hgr
              (fun i _ l ↦ hL i l) (fun j ⟨i, hcij⟩ l ↦ ?_) k
            have hjlt : j.val < r'.val := by
              by_contra hge
              have hle : r' ≤ max i j := le_trans (not_lt.mp hge) (le_max_right i j)
              exact hcij (hstrict i j r' hle)
            exact hE'_lt j (lt_of_lt_of_le hjlt hr') l
          · refine hasWeightedDegAt_mono (Nat.le_add_right (d₀ + 1) d₀) ?_
            refine hasWeightedDegAt_adPoly hgr
              (fun i ⟨j, hcij⟩ l ↦ ?_) (fun j _ l ↦ hZ' j l) k
            have hilt : i.val < r'.val := by
              by_contra hge
              have hle : r' ≤ max i j := le_trans (not_lt.mp hge) (le_max_left i j)
              exact hcij (hstrict i j r' hle)
            exact hE_lt i (lt_of_lt_of_le hilt hr') l
        have hWk : ∀ t : ℕ, 1 ≤ t → ∀ r' : Fin d, r'.val ≤ r.val → ∀ k,
            HasWeightedDegAt (deg r') (d₀ + 1)
              ((iterAdPoly c Z t (fun j ↦ (Z j).derivative) r').coeff k) := by
          intro t ht
          rcases Nat.exists_eq_add_of_le ht with ⟨t', rfl⟩
          clear ht
          induction t' with
          | zero =>
            intro r' hr' k
            rw [add_zero, iterAdPoly_succ, iterAdPoly_zero]
            exact hW1 r' hr' k
          | succ t' iht =>
            intro r' hr' k
            rw [show 1 + (t' + 1) = (1 + t') + 1 by omega, iterAdPoly_succ]
            refine hasWeightedDegAt_mono (Nat.le_add_left (d₀ + 1) d₀) ?_
            refine hasWeightedDegAt_adPoly hgr
              (fun i _ l ↦ hZ i l) (fun j ⟨i, hcij⟩ l ↦ ?_) k
            have hjlt : j.val < r'.val := by
              by_contra hge
              have hle : r' ≤ max i j := le_trans (not_lt.mp hge) (le_max_right i j)
              exact hcij (hstrict i j r' hle)
            exact iht j (by omega) l
        have hEr_eq : E r = Polynomial.C (D r) + integratePoly ((E r).derivative) := by
          refine poly_eq_of_eval_zero_eq_of_derivative_eq ?_ ?_
          · simp only [E, Z, L, Polynomial.eval_sub, bchPoly_eval_zero, Pi.add_apply,
              Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X, sub_zero,
              Polynomial.eval_C, one_mul, add_sub_cancel_left, Polynomial.eval_add,
              integratePoly_eval_zero, add_zero]
          · simp
        have hE'_r : (E r).derivative = -∑ t ∈ Finset.Ico 1 d,
            Polynomial.C (algebraMap ℝ (Polynomial ℝ)
              ((-1 : ℝ) ^ t / ((t + 1).factorial : ℝ))) *
              iterAdPoly c Z t (fun j ↦ (Z j).derivative) r := by
          dsimp only [E]
          rw [Polynomial.derivative_sub, hL_deriv]
          dsimp only [Z]
          rw [bchPoly_derivative hstrict (U + D) (-U) r, Pi.neg_apply, map_neg]
          ring
        intro k
        rw [hEr_eq, Polynomial.coeff_add]
        refine hasWeightedDegAt_add ?_ (hasWeightedDegAt_integratePoly_coeff (fun n ↦ ?_) k)
        · cases k with
          | zero => rw [Polynomial.coeff_C_zero]; exact hD r
          | succ _ => rw [Polynomial.coeff_C_succ]; exact hasWeightedDegAt_zero _ _
        · rw [hE'_r, Polynomial.coeff_neg, coeff_finset_sum_poly]
          refine hasWeightedDegAt_neg (hasWeightedDegAt_sum _ fun t ht ↦ ?_)
          rw [Polynomial.coeff_C_mul, Polynomial.algebraMap_eq]
          exact hasWeightedDegAt_C_mul _ (hWk t (Finset.mem_Ico.mp ht).1 r le_rfl n)
  intro r
  have hev : bchCoord c (U + D) (-U) r = (E r).eval 1 := by
    simp [bchCoord_def, E, Z, L]
  rw [hev]
  exact hasWeightedDegAt_eval_one (hE_step d r r.isLt)

/-- Shifting a polynomial $p(X)$ by $a$ drops the degree of $p(X + a) - p(X)$ by at least $1$. -/
theorem natDegree_comp_X_add_C_sub_le (p : Polynomial ℝ) (a : ℝ) :
    (p.natDegree = 0 → p.comp (Polynomial.X + Polynomial.C a) - p = 0) ∧
      (p.comp (Polynomial.X + Polynomial.C a) - p).natDegree ≤ p.natDegree - 1 := by
  have hmono (k : ℕ) :
      ((Polynomial.X + Polynomial.C a) ^ k - Polynomial.X ^ k).natDegree ≤ k - 1 ∧
      (k = 0 → (Polynomial.X + Polynomial.C a) ^ k - Polynomial.X ^ k = 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨?_, fun h ↦ absurd h (Nat.succ_ne_zero k)⟩
      have hexp : (Polynomial.X + Polynomial.C a) ^ (k + 1) - Polynomial.X ^ (k + 1) =
          Polynomial.X * ((Polynomial.X + Polynomial.C a) ^ k - Polynomial.X ^ k) +
            Polynomial.C a * (Polynomial.X + Polynomial.C a) ^ k := by ring
      rw [hexp]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · cases k with
        | zero => simp
        | succ k' =>
          have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X)
            (q := (Polynomial.X + Polynomial.C a) ^ (k' + 1) - Polynomial.X ^ (k' + 1))
          have h2 := ih.1
          rw [Polynomial.natDegree_X] at h1
          omega
      · refine (Polynomial.natDegree_C_mul_le a _).trans ?_
        have hlin : (Polynomial.X + Polynomial.C a).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_) <;> simp
        exact (Polynomial.natDegree_pow_le).trans ((Nat.mul_le_mul_left k hlin).trans (by simp))
  have hdecomp : p.comp (Polynomial.X + Polynomial.C a) - p =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (p.coeff k) *
          ((Polynomial.X + Polynomial.C a) ^ k - Polynomial.X ^ k) := by
    conv_lhs => rw [Polynomial.as_sum_range' p (p.natDegree + 1) (Nat.lt_succ_self _)]
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_sub]
  rw [hdecomp]
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rw [h0, Finset.sum_range_one]; simp
  · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    have hkle : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((hmono k).1.trans (by omega))

theorem hasWeightedDeg_shift_sub {d : ℕ} {deg : Fin d → ℕ} {d₀ : ℕ}
    {U : Fin d → Polynomial ℝ} (hU : HasWeightedDeg deg d₀ U) (a : ℝ) :
    HasWeightedDeg deg (d₀ + 1) (fun r ↦ (U r).comp (Polynomial.X + Polynomial.C a) - U r) := by
  intro r
  have h1 := natDegree_comp_X_add_C_sub_le (U r) a
  have hUr := hU r
  refine ⟨fun hlt ↦ ?_, ?_⟩
  · dsimp only
    by_cases hlt0 : deg r < d₀
    · rw [hUr.1 hlt0]; simp
    · have hdeg0 : (U r).natDegree = 0 := by have := hUr.2; omega
      exact h1.1 hdeg0
  · exact h1.2.trans (by have := hUr.2; omega)


end QuotientGroup

module

public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayCascade
public import PaperLib.Combinatorics.SimplePolytope.FaceVector
public import PaperLib.Combinatorics.SimplePolytope.Homeomorph
import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayBound.Basic
import PaperLib.Combinatorics.Polytope.SimplePolytope.CyclicRealization
import PaperLib.Combinatorics.Polytope.SimplePolytope.HardLefschetz

/-!
# McMullen's $g$-Theorem for Simple Convex Polytopes

This module defines Brøndsted's $g$-vector $g_i(f) = \sum_{j = 0}^d (-1)^{i + j} \binom{j}{i} f_j$
and McMullen's numerical conditions (`CombPolytope.IsMcMullenFVector`), proves Barnette's lower
bound inequality $f_0 \ge (d - 1) f_{d - 1} - (d + 1)(d - 2)$ and the vertex bound $f_0 \ge d + 1$
strictly under standard Lean axioms, establishes base-case witnesses on standard simplices and
hypercubes together with hypothesis-sharpness counterexamples under standard Lean axioms, and
records the Billera–Lee–Stanley $g$-theorem pillar (`GeomHPolytope.billera_lee_stanley_g_theorem`)
characterizing the $f$-vectors of compact simple $H$-polytopes in $\mathbb{R}^d$ ($d \ge 1$).

## Main declarations

- **Pure under standard Lean axioms definitions & consequences**:
  - `CombPolytope.mcmullenG`, `CombPolytope.mcmullenG_def`,
    `CombPolytope.mcmullenG_fVector_eq_hVector`, `CombPolytope.mcmullenG_self`,
    `CombPolytope.mcmullenG_sub_one`, `CombPolytope.f_eq_sum_mcmullenG`,
    `CombPolytope.f0_eq_sum_mcmullenG`.
  - `CombPolytope.IsMcMullenFVector`, `CombPolytope.isMcMullenFVector_def`,
    `CombPolytope.isMcMullenFVector_iff`, `CombPolytope.IsMcMullenFVector.symm_all`,
    `CombPolytope.IsMcMullenFVector.g_zero_eq_one`, `CombPolytope.IsMcMullenFVector.g_one_eq`,
    `CombPolytope.IsMcMullenFVector.g_one_le`, `CombPolytope.IsMcMullenFVector.g_one_le_interior`,
    `CombPolytope.lowerBound_f0_of_isMcMullenFVector`,
    `CombPolytope.dim_add_one_le_f0_of_isMcMullenFVector`.
  - `GeomHPolytope.fVector`, `GeomHPolytope.fVector_def`, `GeomHPolytope.fVector_stdSimplex`.
- **Base cases and sharpness witnesses (under standard Lean axioms)**:
  - `CombPolytope.isMcMullenFVector_simplexCombPolytope`: every standard combinatorial
    $d$-simplex ($d \ge 1$) satisfies `IsMcMullenFVector d`.
  - `CombPolytope.isMcMullenFVector_cubeCombPolytope_four`: the 4-cube satisfies
    `IsMcMullenFVector 4` with strict Barnette inequality (`not_f0_eq_lowerBound_cube_four`).
  - `GeomHPolytope.isMcMullenFVector_stdSimplex`: geometric base case on `stdSimplex d` ($d \ge 1$).
  - `CombPolytope.not_isMcMullenFVector_macaulay_violation`: sharpness witness refuting
    `IsMcMullenFVector 4` when symmetry and unimodality hold but the Macaulay condition fails.
- **Canonical Billera–Lee–Stanley $g$-theorem and corollaries**:
  - `GeomHPolytope.billera_lee_stanley_g_theorem`: a function `f : ℕ → ℤ` (with `f k = 0` for
    `d < k`) satisfies `CombPolytope.IsMcMullenFVector d f` ($d \ge 1$) if and only if there
    exists a compact simple $H$-polytope `P : GeomHPolytope (Fin m) d` with `∀ k ≤ d,
    (P.fVector k : ℤ) = f k`.
  - `GeomHPolytope.IsCompactSimpleHPolytope.isMcMullenFVector`,
    `GeomHPolytope.IsCompactSimpleHPolytope.lowerBound_fVector_zero`,
    `GeomHPolytope.IsCompactSimpleHPolytope.dim_add_one_le_fVector_zero`,
    `GeomHPolytope.exists_isCompactSimpleHPolytope_of_isMcMullenFVector`.

## References

* David Allen, José J. La Luz, Guarionex Salivia, Jonathan Hardwick, *Non-detectable patterns
  hidden within sequences of bits*, arXiv:2405.03587 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CombPolytope

/-! ### 1. Brøndsted's $g$-vector and McMullen's conditions (standard axioms) -/

section McMullenCore

/-- Brøndsted's $g$-vector entry $g_i(f) = \sum_{j = 0}^d (-1)^{i + j} \binom{j}{i} f_j$
for a $d$-dimensional polytope face vector $f : \mathbb{N} \to \mathbb{Z}$ (with convention
$f_d = 1$ for the polytope itself). -/
def mcmullenG (d : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ (i + j) * (j.choose i : ℤ) * f j

/-- Definitional unfolding of `CombPolytope.mcmullenG`. -/
theorem mcmullenG_def (d : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    mcmullenG d f i =
      ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ (i + j) * (j.choose i : ℤ) * f j := rfl

private lemma coeff_X_sub_one_pow_eq (j i : ℕ) :
    ((Polynomial.X - 1 : Polynomial ℤ) ^ j).coeff i =
      if i ≤ j then (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) else 0 := by
  rw [show (Polynomial.X - 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C (-1) by
    simp [sub_eq_add_neg], (Commute.all (Polynomial.X : Polynomial ℤ) (Polynomial.C (-1))).add_pow,
    Polynomial.finsetSum_coeff]
  have hterm (k : ℕ) :
      ((Polynomial.X : Polynomial ℤ) ^ k * Polynomial.C (-1) ^ (j - k) *
        (j.choose k : Polynomial ℤ)).coeff i =
        if i = k then (-1 : ℤ) ^ (j - k) * (j.choose k : ℤ) else 0 := by
    rw [← map_pow, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
      Polynomial.coeff_X_pow]
    split_ifs <;> ring
  simp_rw [hterm]
  by_cases hi : i ≤ j
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp
    · exact fun _ _ hki ↦ ite_eq_right hki.symm
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hmem
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by have := Finset.mem_range.mp hk; omega)

private lemma neg_one_pow_add_eq_sub {i j : ℕ} (hij : i ≤ j) :
    (-1 : ℤ) ^ (i + j) = (-1 : ℤ) ^ (j - i) := by
  calc (-1 : ℤ) ^ (i + j)
      = (-1 : ℤ) ^ ((j - i) + 2 * i) := by congr 1; omega
    _ = (-1 : ℤ) ^ (j - i) * ((-1 : ℤ) ^ 2) ^ i := by rw [pow_add, pow_mul]
    _ = (-1 : ℤ) ^ (j - i) := by norm_num

/-- On any `CombPolytope P`, Brøndsted's `mcmullenG P.dim (fun j ↦ P.fVector j) i` equals
`P.hVector i`. -/
theorem mcmullenG_fVector_eq_hVector {F : Type*} (P : CombPolytope F) (i : ℕ) :
    mcmullenG P.dim (fun j ↦ (P.fVector j : ℤ)) i = P.hVector i := by
  rw [mcmullenG_def, hVector_def, hPoly_eq_sum_fVector, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coeff_C_mul, coeff_X_sub_one_pow_eq]
  by_cases hij : i ≤ j
  · rw [ite_eq_left hij, neg_one_pow_add_eq_sub hij]; ring
  · rw [ite_eq_right hij, Nat.choose_eq_zero_of_lt (not_le.mp hij)]; simp

/-- Top value `mcmullenG d f d = f d`. -/
@[simp, grind =]
theorem mcmullenG_self (d : ℕ) (f : ℕ → ℤ) : mcmullenG d f d = f d := by
  rw [mcmullenG_def, Finset.sum_eq_single d]
  · have heven : (-1 : ℤ) ^ (d + d) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [heven, Nat.choose_self]; simp
  · intro j hj hjd
    have hlt : j < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjd
    rw [Nat.choose_eq_zero_of_lt hlt]; simp
  · exact fun h ↦ absurd (Finset.self_mem_range_succ d) h

/-- Penultimate value `mcmullenG d f (d - 1) = f (d - 1) - d * f d` for `1 ≤ d`. -/
theorem mcmullenG_sub_one {d : ℕ} (hd : 1 ≤ d) (f : ℕ → ℤ) :
    mcmullenG d f (d - 1) = f (d - 1) - d * f d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Nat.succ_sub_one, mcmullenG_def, Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∑ j ∈ Finset.range m, (-1 : ℤ) ^ (m + j) * (j.choose m : ℤ) * f j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]; simp
  have heven : (-1 : ℤ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
  have hodd : (-1 : ℤ) ^ (m + (m + 1)) = -1 := by
    rw [show m + (m + 1) = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
  rw [hzero, zero_add, heven, hodd, Nat.choose_self, Nat.choose_succ_self_right]
  push_cast; ring

/-- Congruence for `mcmullenG d`: depends only on `f` restricted to `0, ..., d`. -/
theorem mcmullenG_congr {d : ℕ} {f₁ f₂ : ℕ → ℤ} (h : ∀ j ≤ d, f₁ j = f₂ j) (i : ℕ) :
    mcmullenG d f₁ i = mcmullenG d f₂ i := by
  rw [mcmullenG_def, mcmullenG_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- Polynomial inversion: for any $f : \mathbb{N} \to \mathbb{Z}$ and any $k \le d$,
$f_k = \sum_{i = 0}^d \binom{i}{k} g_i(f)$. -/
theorem f_eq_sum_mcmullenG (d : ℕ) (f : ℕ → ℤ) {k : ℕ} (hk : k ≤ d) :
    f k = ∑ i ∈ Finset.range (d + 1), (i.choose k : ℤ) * mcmullenG d f i := by
  let p : Polynomial ℤ := ∑ j ∈ Finset.range (d + 1), Polynomial.C (f j) * Polynomial.X ^ j
  let q : Polynomial ℤ := p.comp (Polynomial.X - 1)
  have hq_coeff : ∀ i, q.coeff i = mcmullenG d f i := fun i ↦ by
    have hq_exp : q = ∑ j ∈ Finset.range (d + 1), Polynomial.C (f j) * (Polynomial.X - 1) ^ j := by
      simp only [q, p, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
    rw [hq_exp, Polynomial.finsetSum_coeff, mcmullenG_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_C_mul, coeff_X_sub_one_pow_eq]
    by_cases hij : i ≤ j
    · rw [ite_eq_left hij, neg_one_pow_add_eq_sub hij]; ring
    · rw [ite_eq_right hij, Nat.choose_eq_zero_of_lt (not_le.mp hij)]; simp
  have hp_deg : p.natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hm
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (ne_of_gt hjle)]
  have hq_deg : q.natDegree ≤ d := by
    have h1 : (Polynomial.X - 1 : Polynomial ℤ).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le Polynomial.X 1).trans (by simp)
    exact Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul_left _ h1).trans (by simpa using hp_deg))
  have hq_sum : q = ∑ i ∈ Finset.range (d + 1),
      Polynomial.C (mcmullenG d f i) * Polynomial.X ^ i := by
    ext m
    rw [hq_coeff, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m ≤ d
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm; simp [hjm.symm]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) h
    · rw [Finset.sum_eq_zero, ← hq_coeff,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_deg (not_le.mp hm))]
      intro j hj; simp [show m ≠ j by have := Finset.mem_range.mp hj; omega]
  have hp_inv : p = q.comp (Polynomial.X + 1) := by
    simp only [q, Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.one_comp, add_sub_cancel_right, Polynomial.comp_X]
  have hp_coeff_k : p.coeff k = f k := by
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
  have hq_comp_k : (q.comp (Polynomial.X + 1)).coeff k =
      ∑ i ∈ Finset.range (d + 1), (i.choose k : ℤ) * mcmullenG d f i := by
    rw [hq_sum, Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul]
    rw [add_comm (Polynomial.X : Polynomial ℤ) 1, Polynomial.coeff_one_add_X_pow, mul_comm]
  rw [← hp_coeff_k, hp_inv, hq_comp_k]

/-- Vertex-sum identity: $f_0 = \sum_{i = 0}^d g_i(f)$. -/
theorem f0_eq_sum_mcmullenG (d : ℕ) (f : ℕ → ℤ) :
    f 0 = ∑ i ∈ Finset.range (d + 1), mcmullenG d f i := by
  simpa using f_eq_sum_mcmullenG d f (Nat.zero_le d)

/-- **McMullen's conditions** for a $d$-dimensional face vector `f : ℕ → ℤ` (normalized by
$f_d = 1$ and $f_k > 0$ for $0 \le k < d$):
1. Dehn–Sommerville symmetry: $g_i(f) = g_{d - i}(f)$ for $0 \le i \le \lfloor (d - 1)/2 \rfloor$,
2. Lower-half monotonicity: $g_i(f) \le g_{i + 1}(f)$ for $0 \le i < \lfloor d / 2 \rfloor$,
3. Macaulay growth: $g_{i + 1}(f) - g_i(f) \le (g_i(f) - g_{i - 1}(f))^{\langle i \rangle}$ for
   $1 \le i < \lfloor d / 2 \rfloor$. -/
structure IsMcMullenFVector (d : ℕ) (f : ℕ → ℤ) : Prop where
  /-- Top-dimensional face count normalization $f_d = 1$. -/
  top_eq_one : f d = 1
  /-- Positivity of proper face counts $f_k > 0$ for $k < d$. -/
  pos : ∀ k < d, 0 < f k
  /-- Dehn–Sommerville symmetry $g_i(f) = g_{d - i}(f)$ for
  $0 \le i \le \lfloor (d - 1) / 2 \rfloor$. -/
  symm : ∀ i, i ≤ (d - 1) / 2 → mcmullenG d f i = mcmullenG d f (d - i)
  /-- Lower-half monotonicity $g_i(f) \le g_{i + 1}(f)$ for
  $0 \le i < \lfloor d / 2 \rfloor$. -/
  mono : ∀ i, i < d / 2 → mcmullenG d f i ≤ mcmullenG d f (i + 1)
  /-- Macaulay upper growth $g_{i + 1}(f) - g_i(f) \le (g_i(f) - g_{i - 1}(f))^{\langle i \rangle}$
  for $1 \le i < \lfloor d / 2 \rfloor$. -/
  macaulay : ∀ i, 1 ≤ i → i < d / 2 →
    mcmullenG d f (i + 1) - mcmullenG d f i ≤
      (Nat.macaulayUpper i (mcmullenG d f i - mcmullenG d f (i - 1)).toNat : ℤ)

/-- Definitional characterization of `CombPolytope.IsMcMullenFVector`. -/
theorem isMcMullenFVector_def (d : ℕ) (f : ℕ → ℤ) :
    IsMcMullenFVector d f ↔
      f d = 1 ∧
      (∀ k < d, 0 < f k) ∧
      (∀ i, i ≤ (d - 1) / 2 → mcmullenG d f i = mcmullenG d f (d - i)) ∧
      (∀ i, i < d / 2 → mcmullenG d f i ≤ mcmullenG d f (i + 1)) ∧
      (∀ i, 1 ≤ i → i < d / 2 →
        mcmullenG d f (i + 1) - mcmullenG d f i ≤
          (Nat.macaulayUpper i (mcmullenG d f i - mcmullenG d f (i - 1)).toNat : ℤ)) :=
  ⟨fun h ↦ ⟨h.top_eq_one, h.pos, h.symm, h.mono, h.macaulay⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Unfolding equivalence for `CombPolytope.IsMcMullenFVector`. -/
@[simp, grind =]
theorem isMcMullenFVector_iff {d : ℕ} {f : ℕ → ℤ} :
    IsMcMullenFVector d f ↔
      f d = 1 ∧
      (∀ k < d, 0 < f k) ∧
      (∀ i, i ≤ (d - 1) / 2 → mcmullenG d f i = mcmullenG d f (d - i)) ∧
      (∀ i, i < d / 2 → mcmullenG d f i ≤ mcmullenG d f (i + 1)) ∧
      (∀ i, 1 ≤ i → i < d / 2 →
        mcmullenG d f (i + 1) - mcmullenG d f i ≤
          (Nat.macaulayUpper i (mcmullenG d f i - mcmullenG d f (i - 1)).toNat : ℤ)) :=
  isMcMullenFVector_def d f

/-- `IsMcMullenFVector d` depends only on `f` restricted to `0, ..., d`. -/
theorem isMcMullenFVector_congr {d : ℕ} {f₁ f₂ : ℕ → ℤ} (h : ∀ j ≤ d, f₁ j = f₂ j) :
    IsMcMullenFVector d f₁ ↔ IsMcMullenFVector d f₂ := by
  have hg : ∀ i, mcmullenG d f₁ i = mcmullenG d f₂ i := mcmullenG_congr h
  simp only [isMcMullenFVector_iff, hg, h d le_rfl]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact forall₂_congr fun k hk ↦ by rw [h k hk.le]

/-- Symmetry extends to all `i ≤ d` under `IsMcMullenFVector`. -/
theorem IsMcMullenFVector.symm_all {d : ℕ} {f : ℕ → ℤ} (h : IsMcMullenFVector d f)
    {i : ℕ} (hi : i ≤ d) : mcmullenG d f i = mcmullenG d f (d - i) := by
  by_cases hle : i ≤ (d - 1) / 2
  · exact h.symm i hle
  · by_cases hmid : d - i = i
    · rw [hmid]
    · have hle' : d - i ≤ (d - 1) / 2 := by omega
      have hsym := h.symm (d - i) hle'
      rw [Nat.sub_sub_self hi] at hsym
      exact hsym.symm

/-- Under `IsMcMullenFVector d f`, $g_0(f) = g_d(f) = 1$. -/
theorem IsMcMullenFVector.g_zero_eq_one {d : ℕ} {f : ℕ → ℤ} (h : IsMcMullenFVector d f) :
    mcmullenG d f 0 = 1 := by
  rw [h.symm_all (Nat.zero_le d), Nat.sub_zero, mcmullenG_self, h.top_eq_one]

/-- Under `IsMcMullenFVector d f` with $1 \le d$, $g_1(f) = g_{d - 1}(f) = f_{d - 1} - d$. -/
theorem IsMcMullenFVector.g_one_eq {d : ℕ} {f : ℕ → ℤ} (h : IsMcMullenFVector d f) (hd : 1 ≤ d) :
    mcmullenG d f 1 = f (d - 1) - d := by
  rw [h.symm_all hd, mcmullenG_sub_one hd, h.top_eq_one, mul_one]

/-- Monotonicity propagates: for $1 \le i \le \lfloor d / 2 \rfloor$, $g_1(f) \le g_i(f)$. -/
theorem IsMcMullenFVector.g_one_le {d : ℕ} {f : ℕ → ℤ} (h : IsMcMullenFVector d f)
    {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ d / 2) : mcmullenG d f 1 ≤ mcmullenG d f i := by
  induction i with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < k + 1)) with rfl | hk
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (h.mono k (by omega))

/-- For every interior index $1 \le i \le d - 1$, $g_1(f) \le g_i(f)$ under
`IsMcMullenFVector`. -/
theorem IsMcMullenFVector.g_one_le_interior {d : ℕ} {f : ℕ → ℤ} (h : IsMcMullenFVector d f)
    {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ d - 1) : mcmullenG d f 1 ≤ mcmullenG d f i := by
  by_cases hhalf : i ≤ d / 2
  · exact h.g_one_le h1 hhalf
  · rw [h.symm_all (by omega : i ≤ d)]
    exact h.g_one_le (by omega) (by omega)

/-- **Barnette's lower bound inequality** derived unconditionally from McMullen's conditions:
for every $d \ge 2$ and every $f$ satisfying `IsMcMullenFVector d f`,
$$f_0 \ge (d - 1) f_{d - 1} - (d + 1)(d - 2).$$ -/
theorem lowerBound_f0_of_isMcMullenFVector {d : ℕ} {f : ℕ → ℤ}
    (hd : 2 ≤ d) (h : IsMcMullenFVector d f) :
    ((d : ℤ) - 1) * f (d - 1) - ((d : ℤ) + 1) * ((d : ℤ) - 2) ≤ f 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rw [f0_eq_sum_mcmullenG (m + 2) f, Finset.sum_range_succ, Finset.sum_range_succ',
    mcmullenG_self, h.top_eq_one, h.g_zero_eq_one]
  have hsum : ∑ k ∈ Finset.range (m + 1), mcmullenG (m + 2) f 1 ≤
      ∑ k ∈ Finset.range (m + 1), mcmullenG (m + 2) f (k + 1) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hklt : k < m + 1 := Finset.mem_range.mp hk
    exact h.g_one_le_interior (by omega) (by omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h.g_one_eq (by omega)] at hsum
  push_cast at hsum ⊢
  linarith

/-- Lower bound on the vertex count: for every $d : \mathbb{N}$ and every `f` satisfying
`IsMcMullenFVector d f`, $f_0 \ge d + 1$. -/
theorem dim_add_one_le_f0_of_isMcMullenFVector {d : ℕ} {f : ℕ → ℤ}
    (h : IsMcMullenFVector d f) : (d : ℤ) + 1 ≤ f 0 := by
  have hg_ge_one : ∀ i ≤ d, 1 ≤ mcmullenG d f i := fun i hi ↦ by
    by_cases h0 : i = 0
    · rw [h0, h.g_zero_eq_one]
    · by_cases hd : i = d
      · rw [hd, mcmullenG_self, h.top_eq_one]
      · have hd2 : 2 ≤ d := by omega
        have h1 : 1 ≤ mcmullenG d f 1 := by
          have hm := h.mono 0 (by omega)
          rwa [h.g_zero_eq_one] at hm
        exact h1.trans (h.g_one_le_interior (by omega) (by omega))
  rw [f0_eq_sum_mcmullenG d f]
  have hsum : ∑ i ∈ Finset.range (d + 1), (1 : ℤ) ≤
      ∑ i ∈ Finset.range (d + 1), mcmullenG d f i :=
    Finset.sum_le_sum fun i hi ↦ hg_ge_one i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  simpa [Finset.sum_const] using hsum

/-! ### 2. Base cases and sharpness witnesses (under standard Lean axioms) -/

/-- Base-case witness: the $f$-vector of the combinatorial $d$-simplex `simplexCombPolytope d`
satisfies `IsMcMullenFVector d` for every $d \ge 1$. -/
theorem isMcMullenFVector_simplexCombPolytope {d : ℕ} (hd : 1 ≤ d) :
    IsMcMullenFVector d (fun k ↦ ((simplexCombPolytope d).fVector k : ℤ)) := by
  have hg : ∀ i, mcmullenG d (fun k ↦ ((simplexCombPolytope d).fVector k : ℤ)) i =
      (simplexCombPolytope d).hVector i := fun i ↦ by
    simpa [dim_simplexCombPolytope] using mcmullenG_fVector_eq_hVector (simplexCombPolytope d) i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := fVector_dim_eq_one (isSimpleCombPolytope_simplexCombPolytope d).empty_mem
    simpa [dim_simplexCombPolytope] using congrArg (Nat.cast (R := ℤ)) this
  · intro k hk
    have hcoeff : ((simplexCombPolytope d).fVector k : ℤ) = ((d + 1).choose (k + 1) : ℤ) := by
      have hX := congrArg (fun p ↦ p.coeff (k + 1)) (X_mul_fPoly_simplexCombPolytope d)
      rw [Polynomial.coeff_X_mul, coeff_fPoly, Polynomial.coeff_sub,
        add_comm (Polynomial.X : Polynomial ℤ) 1, Polynomial.coeff_one_add_X_pow,
        Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero k), sub_zero] at hX
      exact hX
    rw [hcoeff]
    exact_mod_cast Nat.choose_pos (by omega : k + 1 ≤ d + 1)
  · intro i hi
    rw [hg, hg, hVector_simplexCombPolytope, hVector_simplexCombPolytope,
      ite_eq_left (by omega), ite_eq_left (Nat.sub_le d i)]
  · intro i hi
    rw [hg, hg, hVector_simplexCombPolytope, hVector_simplexCombPolytope,
      ite_eq_left (by omega), ite_eq_left (by omega)]
  · intro i h1 hi
    rw [hg, hg, hg, hVector_simplexCombPolytope, hVector_simplexCombPolytope,
      hVector_simplexCombPolytope, ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega)]
    simp

/-- Base-case witness: the $f$-vector of the 4-dimensional hypercube `cubeCombPolytope 4`
satisfies `IsMcMullenFVector 4`. -/
theorem isMcMullenFVector_cubeCombPolytope_four :
    IsMcMullenFVector 4 (fun k ↦ ((cubeCombPolytope 4).fVector k : ℤ)) := by
  have hfPoly : (cubeCombPolytope 4).fPoly =
      Polynomial.X ^ 4 + 8 * Polynomial.X ^ 3 + 24 * Polynomial.X ^ 2 +
        32 * Polynomial.X + 16 := by
    rw [fPoly_cubeCombPolytope]; ring
  have hhPoly : (cubeCombPolytope 4).hPoly =
      Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 +
        4 * Polynomial.X + 1 := by
    rw [hPoly_cubeCombPolytope]; ring
  have hg : ∀ i, mcmullenG 4 (fun k ↦ ((cubeCombPolytope 4).fVector k : ℤ)) i =
      (cubeCombPolytope 4).hVector i := fun i ↦ by
    simpa [dim_cubeCombPolytope] using mcmullenG_fVector_eq_hVector (cubeCombPolytope 4) i
  have hh0 : (cubeCombPolytope 4).hVector 0 = 1 := by rw [hVector_def, hhPoly]; simp
  have hh1 : (cubeCombPolytope 4).hVector 1 = 4 := by
    rw [hVector_def, hhPoly]
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hh2 : (cubeCombPolytope 4).hVector 2 = 6 := by
    rw [hVector_def, hhPoly]
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hh3 : (cubeCombPolytope 4).hVector 3 = 4 := by
    rw [hVector_def, hhPoly]
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hh4 : (cubeCombPolytope 4).hVector 4 = 1 := by
    rw [hVector_def, hhPoly]
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := fVector_dim_eq_one (isSimpleCombPolytope_cubeCombPolytope 4).empty_mem
    simpa [dim_cubeCombPolytope] using congrArg (Nat.cast (R := ℤ)) this
  · intro k hk
    rw [← coeff_fPoly, hfPoly]
    interval_cases k <;> simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
  · intro i hi
    simp only [hg]
    interval_cases i
    · rw [hh0, hh4]
    · rw [hh1, hh3]
  · intro i hi
    simp only [hg]
    interval_cases i
    · rw [hh0, hh1]; omega
    · rw [hh1, hh2]; omega
  · intro i h1 hi
    simp only [hg]
    have hi1 : i = 1 := by omega
    subst hi1
    rw [hh0, hh1, hh2, Nat.macaulayUpper_one]
    decide

/-- Strict inequality witness for Barnette's lower bound on the 4-cube: $f_0(I^4) = 16$ strictly
exceeds $(4 - 1) f_3(I^4) - (4 + 1)(4 - 2) = 14$. -/
theorem not_f0_eq_lowerBound_cube_four :
    ((cubeCombPolytope 4).fVector 0 : ℤ) ≠
      ((4 : ℤ) - 1) * ((cubeCombPolytope 4).fVector 3 : ℤ) - ((4 : ℤ) + 1) * ((4 : ℤ) - 2) := by
  have hexp : (cubeCombPolytope 4).fPoly =
      Polynomial.X ^ 4 + 8 * Polynomial.X ^ 3 + 24 * Polynomial.X ^ 2 +
        32 * Polynomial.X + 16 := by
    rw [fPoly_cubeCombPolytope]; ring
  have hf0 : ((cubeCombPolytope 4).fVector 0 : ℤ) = 16 := by rw [← coeff_fPoly, hexp]; simp
  have hf3 : ((cubeCombPolytope 4).fVector 3 : ℤ) = 8 := by
    rw [← coeff_fPoly, hexp]; simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
  rw [hf0, hf3]
  norm_num

/-- Sharpness witness for the Macaulay condition in `IsMcMullenFVector`: the 4-dimensional
face-vector candidate `(10, 20, 16, 6, 1)` has symmetric, unimodal $g$-vector `(1, 2, 4, 2, 1)`
yet violates the Macaulay upper bound at $i = 1$ since $g_2 - g_1 = 2 > 1^{\langle 1 \rangle} = 1$.
-/
theorem not_isMcMullenFVector_macaulay_violation :
    let f : ℕ → ℤ := fun k ↦ match k with | 0 => 10 | 1 => 20 | 2 => 16 | 3 => 6 | 4 => 1 | _ => 0
    (∀ i, i ≤ 1 → mcmullenG 4 f i = mcmullenG 4 f (4 - i)) ∧
    (∀ i, i < 2 → mcmullenG 4 f i ≤ mcmullenG 4 f (i + 1)) ∧
    ¬ IsMcMullenFVector 4 f := by
  intro f
  have hg0 : mcmullenG 4 f 0 = 1 := by decide
  have hg1 : mcmullenG 4 f 1 = 2 := by decide
  have hg2 : mcmullenG 4 f 2 = 4 := by decide
  have hg3 : mcmullenG 4 f 3 = 2 := by decide
  have hg4 : mcmullenG 4 f 4 = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; interval_cases i <;> [exact hg0.trans hg4.symm; exact hg1.trans hg3.symm]
  · intro i hi
    interval_cases i
    · rw [hg0, zero_add, hg1]; omega
    · rw [hg1, show (1 : ℕ) + 1 = 2 by rfl, hg2]; omega
  · intro hMM
    have hmac := hMM.macaulay 1 le_rfl (by decide)
    rw [hg2, hg1, hg0, Nat.macaulayUpper_one] at hmac
    norm_num at hmac

end McMullenCore

end CombPolytope

/-! ### 3. Geometric $f$-vector of `GeomHPolytope` and the Billera–Lee–Stanley $g$-theorem -/

namespace GeomHPolytope

section GeomFVector

/-- The $k$-dimensional face count $f_k(P)$ of a geometric facet $H$-polytope `P` in
$\mathbb{R}^d$: counts nonempty face intersections of codimension $d - k$ in `P.geomNerve` for
$k \le d$, and equals `0` for $k > d$. -/
noncomputable def fVector {F : Type*} [Fintype F] {d : ℕ} (P : GeomHPolytope F d) (k : ℕ) : ℕ :=
  if k ≤ d then (P.geomNerve.filter fun σ ↦ σ.card = d - k).card else 0

/-- Definitional unfolding of `GeomHPolytope.fVector`. -/
theorem fVector_def {F : Type*} [Fintype F] {d : ℕ} (P : GeomHPolytope F d) (k : ℕ) :
    P.fVector k = if k ≤ d then (P.geomNerve.filter fun σ ↦ σ.card = d - k).card else 0 := rfl

/-- Out-of-range vanishing `P.fVector k = 0` for `d < k`. -/
theorem fVector_eq_zero_of_gt {F : Type*} [Fintype F] {d : ℕ} (P : GeomHPolytope F d)
    {k : ℕ} (hk : d < k) : P.fVector k = 0 := by
  rw [fVector_def, ite_eq_right (not_le.mpr hk)]

/-- The geometric $f$-vector of `P` coincides with `CombPolytope.fVector` of its combinatorial
facet nerve `⟨d, P.geomNerve⟩`. -/
theorem fVector_eq_combPolytope {F : Type*} [Fintype F] {d : ℕ} (P : GeomHPolytope F d) (k : ℕ) :
    P.fVector k = (CombPolytope.mk d P.geomNerve).fVector k := by
  rw [fVector_def, CombPolytope.fVector_def]

/-- For every positive dimension `d ≥ 1`, the geometric $f$-vector of `stdSimplex d` equals that
of `CombPolytope.simplexCombPolytope d`. -/
theorem fVector_stdSimplex {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (stdSimplex d).fVector k = (CombPolytope.simplexCombPolytope d).fVector k := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [fVector_def, CombPolytope.fVector_def, CombPolytope.dim_simplexCombPolytope]
  by_cases hk : k ≤ m + 1
  · rw [ite_eq_left hk, ite_eq_left hk, geomNerve_stdSimplex m]
    rfl
  · rw [ite_eq_right hk, ite_eq_right hk]

/-- Under standard Lean axioms geometric base case: for every $d \ge 1$, the geometric standard
  $d$-simplex
`stdSimplex d` is a compact simple $H$-polytope whose geometric $f$-vector satisfies
`CombPolytope.IsMcMullenFVector d`. -/
theorem isMcMullenFVector_stdSimplex {d : ℕ} (hd : 1 ≤ d) :
    (stdSimplex d).IsCompactSimpleHPolytope ∧
      CombPolytope.IsMcMullenFVector d (fun k ↦ ((stdSimplex d).fVector k : ℤ)) := by
  refine ⟨isCompactSimpleHPolytope_stdSimplex d hd, ?_⟩
  have hcongr : ∀ k ≤ d, ((stdSimplex d).fVector k : ℤ) =
      ((CombPolytope.simplexCombPolytope d).fVector k : ℤ) :=
    fun k _ ↦ congrArg (Nat.cast (R := ℤ)) (fVector_stdSimplex hd k)
  exact (CombPolytope.isMcMullenFVector_congr hcongr).mpr
    (CombPolytope.isMcMullenFVector_simplexCombPolytope hd)

end GeomFVector

section GTheoremPillar

private lemma injective_lefschetzMulMap_of_hardLefschetz_aux {d m : ℕ}
    (T : Convex.SimplePolytopeType d (m + 1)) {h : Fin (m + 1) → ℝ}
    (hHL : (PaperLib.Convex.SimplePolytopeType.SatisfiesHardLefschetz T) h)
    {k : ℕ} (hk : k < d / 2) :
    Function.Injective ((PaperLib.Convex.SimplePolytopeType.lefschetzMulMap T) h k) := by
  open PaperLib.Convex PaperLib.Convex.SimplePolytopeType in
  intro x y hxy
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [(lefschetzMulMap_apply T), (lefschetzMulMap_apply T), Submodule.Quotient.eq] at hxy
  have hmem : supportLinearForm h * P.val -
      supportLinearForm h * Q.val ∈ (polytopeAnnIdeal T) := hxy
  have hL_eq : supportLinearForm h = supportLinearFormN h := by
    rw [supportLinearForm_def, supportLinearFormN_def]
  have hpow_mem : (supportLinearFormN h) ^ (d - 2 * k) * P.val -
      (supportLinearFormN h) ^ (d - 2 * k) * Q.val ∈ (polytopeAnnIdeal T) := by
    have h1 : (supportLinearFormN h) ^ (d - 2 * k - 1) *
        (supportLinearForm h * P.val - supportLinearForm h * Q.val) ∈ (polytopeAnnIdeal T) :=
      Ideal.mul_mem_left _ _ hmem
    have hexp : (supportLinearFormN h) ^ (d - 2 * k - 1) *
        (supportLinearForm h * P.val - supportLinearForm h * Q.val) =
        (supportLinearFormN h) ^ (d - 2 * k) * P.val -
          (supportLinearFormN h) ^ (d - 2 * k) * Q.val := by
      rw [hL_eq, mul_sub, ← mul_assoc, ← mul_assoc, ← pow_succ,
        show d - 2 * k - 1 + 1 = d - 2 * k by omega]
    rwa [← hexp]
  have hpow_eq : (lefschetzPowMap T) h k (d - 2 * k) (Submodule.Quotient.mk P) =
      (lefschetzPowMap T) h k (d - 2 * k) (Submodule.Quotient.mk Q) := by
    rw [(lefschetzPowMap_apply T), (lefschetzPowMap_apply T), Submodule.Quotient.eq]
    exact hpow_mem
  have hmk_eq := ((satisfiesHardLefschetz_iff T h).mp hHL) k (by omega) hpow_eq
  rw [Submodule.Quotient.eq] at hmk_eq ⊢
  exact hmk_eq

private lemma isMcMullenFVector_fin_aux {N d : ℕ} (hd : 1 ≤ d)
    {P : GeomHPolytope (Fin N) d} (hP : P.IsCompactSimpleHPolytope) :
    CombPolytope.IsMcMullenFVector d (fun k ↦ (P.fVector k : ℤ)) := by
  classical
  let T := (PaperLib.GeomHPolytope.toSimplePolytopeType P) hP
  let h := (PaperLib.GeomHPolytope.toSimplePolytopeSupport P) hP
  have hh : h ∈ T.cone := (PaperLib.GeomHPolytope.toSimplePolytopeSupport_mem_cone P) hP
  have hNpos : 0 < N := by
    obtain ⟨I, hI⟩ := T.vertices_nonempty
    obtain ⟨i, _⟩ := Finset.card_pos.mp (by rw [T.card_vertex I hI]; omega : 0 < I.card)
    exact Fin.pos i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
  have hHL := PaperLib.SimplePolytope.satisfiesHardLefschetz_of_cone hd T hh
  have hmcm : ∀ i, CombPolytope.mcmullenG d (fun k ↦ (P.fVector k : ℤ)) i =
      (CombPolytope.mk d P.geomNerve).hVector i := fun i ↦ by
    have hf : (fun k ↦ (P.fVector k : ℤ)) =
        fun k ↦ ((CombPolytope.mk d P.geomNerve).fVector k : ℤ) :=
      funext fun k ↦ by rw [P.fVector_eq_combPolytope k]
    rw [hf]; exact CombPolytope.mcmullenG_fVector_eq_hVector (CombPolytope.mk d P.geomNerve) i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [P.fVector_def d]; simp only [le_rfl, ↓reduceIte, Nat.sub_self]
    have hfilt : (P.geomNerve.filter fun σ : Finset (Fin (m + 1)) ↦ σ.card = 0) = {∅} := by
      ext σ; simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.mem_singleton]
      refine ⟨fun ⟨_, h0⟩ ↦ h0, fun h0 ↦ ⟨?_, h0⟩⟩
      subst h0
      rw [(PaperLib.GeomHPolytope.mem_geomNerve_iff_exists_subset_toSimplePolytopeType_vertices P)
        hP]
      obtain ⟨I, hI⟩ := T.vertices_nonempty
      exact ⟨I, hI, Finset.empty_subset I⟩
    rw [hfilt, Finset.card_singleton]; rfl
  · intro k hk
    rw [P.fVector_def k]; simp only [hk.le, ↓reduceIte]
    obtain ⟨I, hI⟩ := T.vertices_nonempty
    obtain ⟨σ, hσI, hσcard⟩ := Finset.exists_subset_card_eq
      (show d - k ≤ I.card by rw [T.card_vertex I hI]; omega)
    have hσ_mem : σ ∈ P.geomNerve.filter fun τ ↦ τ.card = d - k :=
      Finset.mem_filter.mpr
        ⟨((PaperLib.GeomHPolytope.mem_geomNerve_iff_exists_subset_toSimplePolytopeType_vertices P)
          hP σ).mpr ⟨I, hI, hσI⟩, hσcard⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ, hσ_mem⟩)
  · intro i hi
    rw [hmcm i, hmcm (d - i)]
    exact ((PaperLib.GeomHPolytope.IsCompactSimpleHPolytope.hVector_sub_eq hP) (by omega)).symm
  · intro i hi
    have hd2 : 2 ≤ d := by omega
    have := PaperLib.Convex.SimplePolytopeType.finiteDimensional_gradedQuotient
      (m + 1) (PaperLib.Convex.SimplePolytopeType.polytopeAnnIdeal T) (i + 1)
    rw [hmcm i, hmcm (i + 1),
      ← (PaperLib.GeomHPolytope.IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_eq_hVector
        hP) hd2 (by omega),
      ← (PaperLib.GeomHPolytope.IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_eq_hVector
        hP) hd2 (by omega)]
    exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective
      (injective_lefschetzMulMap_of_hardLefschetz_aux T hHL hi))
  · intro i hi1 hi2
    have hd2 : 2 ≤ d := by omega
    let annI := PaperLib.Convex.SimplePolytopeType.polytopeAnnIdeal T
    let redI := (PaperLib.Convex.SimplePolytopeType.reducedPolytopeIdeal T) h
    have := PaperLib.Convex.SimplePolytopeType.finiteDimensional_gradedQuotient
      (m + 1) annI (i - 1 + 1)
    have := PaperLib.Convex.SimplePolytopeType.finiteDimensional_gradedQuotient
      (m + 1) annI (i + 1)
    have hinj_i := injective_lefschetzMulMap_of_hardLefschetz_aux T hHL hi2
    have hinj_pred := injective_lefschetzMulMap_of_hardLefschetz_aux T hHL
      (show i - 1 < d / 2 by omega)
    have hred_i1 : MvPolynomial.hilbertFun ℝ m redI (i + 1) =
        MvPolynomial.hilbertFun ℝ m annI (i + 1) - MvPolynomial.hilbertFun ℝ m annI i :=
      (PaperLib.Convex.SimplePolytopeType.hilbertFun_reducedPolytopeIdeal_eq_sub_of_injective T)
        h hinj_i
    have hred_i : MvPolynomial.hilbertFun ℝ m redI i =
        MvPolynomial.hilbertFun ℝ m annI i - MvPolynomial.hilbertFun ℝ m annI (i - 1) := by
      have h1 :=
        (PaperLib.Convex.SimplePolytopeType.hilbertFun_reducedPolytopeIdeal_eq_sub_of_injective T)
          h hinj_pred
      rwa [show i - 1 + 1 = i by omega] at h1
    have hmac :=
      (PaperLib.Convex.SimplePolytopeType.hilbertFun_reducedPolytopeIdeal_add_one_le_macaulayUpper
        T) h hi1
    rw [hred_i1, hred_i] at hmac
    have hle2 : MvPolynomial.hilbertFun ℝ m annI i ≤ MvPolynomial.hilbertFun ℝ m annI (i + 1) :=
      LinearMap.finrank_le_finrank_of_injective hinj_i
    rw [hmcm (i + 1), hmcm i, hmcm (i - 1),
      ← (PaperLib.GeomHPolytope.IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_eq_hVector
        hP) hd2 (by omega),
      ← (PaperLib.GeomHPolytope.IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_eq_hVector
        hP) hd2 (by omega),
      ← (PaperLib.GeomHPolytope.IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_eq_hVector
        hP) hd2 (by omega)]
    have hsub_toNat : ((MvPolynomial.hilbertFun ℝ m annI i : ℤ) -
        (MvPolynomial.hilbertFun ℝ m annI (i - 1) : ℤ)).toNat =
        MvPolynomial.hilbertFun ℝ m annI i - MvPolynomial.hilbertFun ℝ m annI (i - 1) := by omega
    rw [hsub_toNat]
    have hcast : ((MvPolynomial.hilbertFun ℝ m annI (i + 1) -
        MvPolynomial.hilbertFun ℝ m annI i : ℕ) : ℤ) =
        (MvPolynomial.hilbertFun ℝ m annI (i + 1) : ℤ) -
          (MvPolynomial.hilbertFun ℝ m annI i : ℤ) := Nat.cast_sub hle2
    rw [← hcast]
    exact Nat.cast_le.mpr hmac

private lemma exists_of_dim_eq_aux {F : Type*} [Fintype F] {d₁ d₂ : ℕ} (h : d₁ = d₂)
    {P : GeomHPolytope F d₁} (hP : P.IsCompactSimpleHPolytope) {f : ℕ → ℤ}
    (hf : ∀ i ≤ d₁ / 2,
      (CombPolytope.mk d₁ P.geomNerve).hVector i = CombPolytope.mcmullenG d₂ f i) :
    ∃ Q : GeomHPolytope F d₂, Q.IsCompactSimpleHPolytope ∧
      ∀ i ≤ d₂ / 2,
        (CombPolytope.mk d₂ Q.geomNerve).hVector i = CombPolytope.mcmullenG d₂ f i := by
  subst h
  exact ⟨P, hP, hf⟩

private lemma exists_isCompactSimpleHPolytope_of_isMcMullenFVector_aux {d : ℕ} (hd : 1 ≤ d)
    {f : ℕ → ℤ} (hf : CombPolytope.IsMcMullenFVector d f) :
    ∃ (m : ℕ) (P : GeomHPolytope (Fin m) d),
      P.IsCompactSimpleHPolytope ∧ ∀ k ≤ d, (P.fVector k : ℤ) = f k := by
  let g : ℕ → ℕ := fun i ↦
    if i = 0 then 1 else (CombPolytope.mcmullenG d f i - CombPolytope.mcmullenG d f (i - 1)).toNat
  have hg_seq : PaperLib.SimplePolytope.IsMacaulaySeq (d / 2) g := by
    refine ⟨rfl, fun i h1 hi ↦ ?_⟩
    have hm := hf.macaulay i h1 hi
    have hmono := hf.mono i hi
    have hi0 : i ≠ 0 := by omega
    have hi1 : i + 1 ≠ 0 := by omega
    simp only [g, hi0, hi1, ↓reduceIte, Nat.add_sub_cancel]
    omega
  have hsum_g : ∀ i ≤ d / 2,
      (∑ r ∈ Finset.range (i + 1), (g r : ℤ)) = CombPolytope.mcmullenG d f i := by
    intro i hi
    induction i with
    | zero => simp [g, hf.g_zero_eq_one]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hmono := hf.mono j (by omega)
      simp only [g, Nat.succ_ne_zero j, ↓reduceIte, Nat.add_sub_cancel]
      omega
  by_cases hg1 : g 1 = 0
  · refine ⟨d + 1, stdSimplex d, isCompactSimpleHPolytope_stdSimplex d hd, fun k hk ↦ ?_⟩
    have hm_one : ∀ i ≤ d, CombPolytope.mcmullenG d f i = 1 := fun i hi ↦ by
      have hhalf : ∀ j ≤ d / 2, CombPolytope.mcmullenG d f j = 1 := fun j hj ↦ by
        rw [← hsum_g j hj, Finset.sum_eq_single 0]
        · simp [g]
        · intro r hr hr0
          have hr_le : r ≤ d / 2 := by have := Finset.mem_range.mp hr; omega
          simp [hg_seq.eq_zero_of_one_eq_zero hg1 (by omega) hr_le]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h
      by_cases hle : i ≤ d / 2
      · exact hhalf i hle
      · rw [hf.symm_all hi]; exact hhalf (d - i) (by omega)
    rw [fVector_stdSimplex hd k, CombPolytope.f_eq_sum_mcmullenG d f hk,
      CombPolytope.f_eq_sum_mcmullenG d
        (fun j ↦ ((CombPolytope.simplexCombPolytope d).fVector j : ℤ)) hk]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hm_s := CombPolytope.mcmullenG_fVector_eq_hVector (CombPolytope.simplexCombPolytope d) i
    rw [CombPolytope.dim_simplexCombPolytope, CombPolytope.hVector_simplexCombPolytope,
      ite_eq_left hi_le] at hm_s
    rw [hm_s, hm_one i hi_le]
  · have hm : 1 ≤ g 1 := Nat.pos_of_ne_zero hg1
    have hd2 : 2 ≤ d := by
      by_contra hlt
      have hd1 : d = 1 := by omega
      subst hd1
      have h1 : CombPolytope.mcmullenG 1 f 1 = 1 := by
        rw [CombPolytope.mcmullenG_self, hf.top_eq_one]
      have h0 : CombPolytope.mcmullenG 1 f 0 = 1 := hf.g_zero_eq_one
      have hg0 : g 1 = 0 := by dsimp only [g]; rw [h1, h0]; simp
      omega
    obtain ⟨P_even, P_odd, hPe, hPo, hh_even, hh_odd⟩ :=
      PaperLib.SimplePolytope.exists_slice_and_cap_of_isMacaulaySeq (by omega : 1 ≤ d / 2) hg_seq hm
    have h_fVec_of_hVec : ∀ {N : ℕ} (P : GeomHPolytope (Fin N) d),
        P.IsCompactSimpleHPolytope →
        (∀ i ≤ d / 2, (CombPolytope.mk d P.geomNerve).hVector i = CombPolytope.mcmullenG d f i) →
        ∀ j ≤ d, (P.fVector j : ℤ) = f j := by
      intro N P hP hh j hj
      have hh_all : ∀ i ≤ d,
          (CombPolytope.mk d P.geomNerve).hVector i = CombPolytope.mcmullenG d f i := by
        intro i hi
        by_cases hle : i ≤ d / 2
        · exact hh i hle
        · rw [← (PaperLib.GeomHPolytope.IsCompactSimpleHPolytope.hVector_sub_eq hP) hi,
            hf.symm_all hi]
          exact hh (d - i) (by omega)
      rw [CombPolytope.f_eq_sum_mcmullenG d (fun r ↦ (P.fVector r : ℤ)) hj,
        CombPolytope.f_eq_sum_mcmullenG d f hj]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hm_P : CombPolytope.mcmullenG d (fun r ↦ (P.fVector r : ℤ)) i =
          (CombPolytope.mk d P.geomNerve).hVector i := by
        have h1 := CombPolytope.mcmullenG_fVector_eq_hVector (CombPolytope.mk d P.geomNerve) i
        simpa [GeomHPolytope.fVector_eq_combPolytope] using h1
      rw [hm_P, hh_all i hi_le]
    rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hdeq : 2 * (d / 2) = d := by omega
      obtain ⟨Q, hQ, hQh⟩ := exists_of_dim_eq_aux hdeq hPe
        (fun i hi ↦ (hh_even i (by omega)).trans (hsum_g i (by omega)))
      exact ⟨g 1 + 2 * (d / 2) + 1, Q, hQ, h_fVec_of_hVec Q hQ hQh⟩
    · have hdeq : 2 * (d / 2) + 1 = d := by omega
      obtain ⟨Q, hQ, hQh⟩ := exists_of_dim_eq_aux hdeq hPo
        (fun i hi ↦ (hh_odd i (by omega)).trans (hsum_g i (by omega)))
      exact ⟨g 1 + 2 * (d / 2) + 1 + 1, Q, hQ, h_fVec_of_hVec Q hQ hQh⟩

/-- **The Billera–Lee–Stanley $g$-theorem** (Stanley 1980, *Adv. Math.* 35, 236–238;
Billera–Lee 1981, *J. Combin. Theory Ser. A* 31, 237–255; Brøndsted 1983, *An Introduction to
Convex Polytopes*, Theorem 19.3): for every positive dimension $d \ge 1$, a function
$f : \mathbb{N} \to \mathbb{Z}$ satisfies McMullen's conditions `CombPolytope.IsMcMullenFVector d f`
if and only if there exists a compact simple $H$-polytope $P \subset \mathbb{R}^d$ (with
$m$ irredundant facets) whose $f$-vector agrees with $f$ on $0 \le k \le d$. -/
theorem billera_lee_stanley_g_theorem {d : ℕ} (hd : 1 ≤ d) (f : ℕ → ℤ) :
    CombPolytope.IsMcMullenFVector d f ↔
      ∃ (m : ℕ) (P : GeomHPolytope (Fin m) d),
        P.IsCompactSimpleHPolytope ∧ ∀ k ≤ d, (P.fVector k : ℤ) = f k :=
  ⟨exists_isCompactSimpleHPolytope_of_isMcMullenFVector_aux hd,
   fun ⟨_, _, hP, hf⟩ ↦ (CombPolytope.isMcMullenFVector_congr hf).mp
     (isMcMullenFVector_fin_aux hd hP)⟩

/-- Necessity direction of the $g$-theorem: the $f$-vector of every compact simple $H$-polytope
`P` in $\mathbb{R}^d$ ($d \ge 1$) on a finite facet set `F` satisfies McMullen's conditions. -/
theorem IsCompactSimpleHPolytope.isMcMullenFVector {F : Type*} [Fintype F] {d : ℕ}
    (hd : 1 ≤ d) {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope) :
    CombPolytope.IsMcMullenFVector d (fun k ↦ (P.fVector k : ℤ)) := by
  let e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let Q : GeomHPolytope (Fin (Fintype.card F)) d :=
    { normal := fun i ↦ P.normal (e i), bound := fun i ↦ P.bound (e i) }
  have hQ_carrier : Q.carrier = P.carrier := by
    ext x; simp only [mem_carrier_iff, Q]
    exact ⟨fun h f ↦ by simpa using h (e.symm f), fun h i ↦ h (e i)⟩
  have hQ_strict : Q.strictInterior = P.strictInterior := by
    ext x; simp only [mem_strictInterior_iff, Q]
    exact ⟨fun h f ↦ by simpa using h (e.symm f), fun h i ↦ h (e i)⟩
  have hQ_faceSet : ∀ σ : Finset (Fin (Fintype.card F)),
      Q.faceSet σ = P.faceSet (σ.map e.toEmbedding) := fun σ ↦ by
    ext x
    simp only [mem_faceSet_iff, hQ_carrier, Finset.mem_map, Equiv.coe_toEmbedding, Q]
    refine and_congr_right fun _ ↦ ⟨fun h f ⟨i, hi, hif⟩ ↦ hif ▸ h i hi,
      fun h i hi ↦ h (e i) ⟨i, hi, rfl⟩⟩
  have hQ_simple : Q.IsCompactSimpleHPolytope := by
    refine ⟨hQ_carrier ▸ hP.isBounded, hQ_strict ▸ hP.interior_nonempty, fun i ↦ ?_, fun σ hσ ↦ ?_⟩
    · obtain ⟨x, hxP, hact⟩ := hP.irredundant (e i)
      refine ⟨x, hQ_carrier.symm ▸ hxP, Finset.ext fun j ↦ ?_⟩
      simp only [mem_activeFacets_iff, Finset.mem_singleton, Q]
      have hj : e j ∈ P.activeFacets x ↔ e j = e i := by rw [hact]; simp
      simpa [e.injective.eq_iff] using hj
    · rw [hQ_faceSet] at hσ
      have hli := hP.geomSimple (σ.map e.toEmbedding) hσ
      let φ : σ → σ.map e.toEmbedding :=
          fun x ↦ ⟨e x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
      have hφ : Function.Injective φ := fun a b h ↦
        Subtype.ext (e.injective (congrArg Subtype.val h))
      exact hli.comp φ hφ
  have hQ_fVec : ∀ k ≤ d, (Q.fVector k : ℤ) = (P.fVector k : ℤ) := fun k hk ↦ by
    congr 1
    rw [fVector_def, fVector_def, ite_eq_left hk, ite_eq_left hk]
    refine Finset.card_bij (fun σ _ ↦ σ.map e.toEmbedding)
      (fun σ hσ ↦ ?_)
      (fun _ _ _ _ heq ↦ Finset.map_injective e.toEmbedding heq)
      (fun τ hτ ↦ ?_)
    · obtain ⟨hσQ, hcard⟩ := Finset.mem_filter.mp hσ
      rw [mem_geomNerve_iff, hQ_faceSet] at hσQ
      exact Finset.mem_filter.mpr ⟨mem_geomNerve_iff.mpr hσQ, by rwa [Finset.card_map]⟩
    · obtain ⟨hτP, hcard⟩ := Finset.mem_filter.mp hτ
      rw [mem_geomNerve_iff] at hτP
      refine ⟨τ.map e.symm.toEmbedding, Finset.mem_filter.mpr ⟨?_, by rwa [Finset.card_map]⟩,
        by ext x; simp⟩
      rw [mem_geomNerve_iff, hQ_faceSet]
      have hmap : (τ.map e.symm.toEmbedding).map e.toEmbedding = τ := by ext x; simp
      rwa [hmap]
  exact (billera_lee_stanley_g_theorem hd _).mpr ⟨Fintype.card F, Q, hQ_simple, hQ_fVec⟩

/-- Sufficiency direction of the $g$-theorem: every sequence satisfying McMullen's conditions
in dimension $d \ge 1$ is realized as the $f$-vector of a compact simple $H$-polytope in
$\mathbb{R}^d$. -/
theorem exists_isCompactSimpleHPolytope_of_isMcMullenFVector {d : ℕ} (hd : 1 ≤ d) {f : ℕ → ℤ}
    (hf : CombPolytope.IsMcMullenFVector d f) :
    ∃ (m : ℕ) (P : GeomHPolytope (Fin m) d),
      P.IsCompactSimpleHPolytope ∧ ∀ k ≤ d, (P.fVector k : ℤ) = f k :=
  (billera_lee_stanley_g_theorem hd f).mp hf

/-- Barnette's lower bound theorem for every compact simple $H$-polytope in $\mathbb{R}^d$
($d \ge 2$): $f_0(P) \ge (d - 1) f_{d - 1}(P) - (d + 1)(d - 2)$. -/
theorem IsCompactSimpleHPolytope.lowerBound_fVector_zero {F : Type*} [Fintype F] {d : ℕ}
    (hd : 2 ≤ d) {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope) :
    ((d : ℤ) - 1) * (P.fVector (d - 1) : ℤ) - ((d : ℤ) + 1) * ((d : ℤ) - 2) ≤
      (P.fVector 0 : ℤ) :=
  CombPolytope.lowerBound_f0_of_isMcMullenFVector hd (hP.isMcMullenFVector (by omega))

/-- Every compact simple $H$-polytope in $\mathbb{R}^d$ ($d \ge 1$) has at least $d + 1$
vertices. -/
theorem IsCompactSimpleHPolytope.dim_add_one_le_fVector_zero {F : Type*} [Fintype F] {d : ℕ}
    (hd : 1 ≤ d) {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope) :
    (d : ℤ) + 1 ≤ (P.fVector 0 : ℤ) :=
  CombPolytope.dim_add_one_le_f0_of_isMcMullenFVector (hP.isMcMullenFVector hd)

end GTheoremPillar

end GeomHPolytope

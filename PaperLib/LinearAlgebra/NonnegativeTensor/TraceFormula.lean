module

public import PaperLib.LinearAlgebra.NonnegativeTensor.TraceSum
public import Mathlib.Algebra.Polynomial.Splits

import PaperLib.LinearAlgebra.NonnegativeTensor.MorozovShakirov
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Shao–Qi–Hu Combinatorial Trace Formula and `r`-Symmetric Characteristic Polynomials

Formalizes the Shao–Qi–Hu combinatorial trace formula for complex order-`r` hypermatrices
(`Hypermatrix r V ℂ`, `2 ≤ r`, `[Fintype V] [DecidableEq V] [Nonempty V]`) unconditionally under
standard Lean axioms via the Morozov–Shakirov differential resultant trace formula, together with
its eigenvalue, multiplicity, zero-hypermatrix, ordered-`Fin n`, and `r`-symmetric characteristic
polynomial factorization corollaries:

1. **Shao–Qi–Hu Combinatorial Trace Formula (`Hypermatrix.spectralMoment_eq_shaoQiHuTraceSum`)**:
   for every nonempty finite index set `V`, order `r ≥ 2`, complex hypermatrix
   `A : Hypermatrix r V ℂ`, and integer `d ≥ 1`,
   `A.spectralMoment d = ((r - 1 : ℂ) ^ (Fintype.card V - 1)) * A.shaoQiHuTraceSum d`
   (J.-Y. Shao, L. Qi, and S. Hu, *Linear Multilinear Algebra* 63(5) (2015), 971–992,
   Theorem 3.1 / eq. (3.5)).
2. **Eigenvalue, multiplicity, reindexing, zero-tensor, and ordered-trace corollaries**:
   `Hypermatrix.card_roots_charpoly`, `Hypermatrix.algMultiplicity_reindex`,
   `Hypermatrix.orbitMultiplicity_reindex`, `Hypermatrix.spectralMoment_reindex`,
   `Hypermatrix.isRoot_charpoly_iff_isEigenvalue`,
   `Hypermatrix.mem_roots_charpoly_iff_isEigenvalue`,
   `Hypermatrix.algMultiplicity_pos_iff_isEigenvalue`,
   `Hypermatrix.algMultiplicity_eq_zero_iff_not_isEigenvalue`, `Hypermatrix.exists_isEigenvalue`,
   `Hypermatrix.spectralMoment_eq_sum_algMultiplicity`, `Hypermatrix.charpoly_zero`,
   `Hypermatrix.spectralMoment_zero_zero`, `Hypermatrix.spectralMoment_zero_ne_shaoQiHuTraceSum`,
   `Hypermatrix.spectralMoment_zero_fin_two_order_three`, and
   `Hypermatrix.shao_qi_hu_trace_formula`.
3. **`r`-symmetric characteristic polynomial factorization**:
   when `A.spectralMoment d = 0` for all `d ≥ 1` with `¬ (r ∣ d)`, algebraic multiplicities are
   constant along `r`-th root orbits (`Hypermatrix.algMultiplicity_eq_of_pow_eq`,
   `Hypermatrix.algMultiplicity_eq_orbitMultiplicity`), giving
   `A.charpoly = X ^ A.algMultiplicity 0 * ∏ s ∈ S, (X ^ r - C s) ^ A.orbitMultiplicity s`
   (`Hypermatrix.charpoly_eq_pow_mul_prod_X_pow_sub_C`), the degree decomposition
   (`Hypermatrix.algMultiplicity_zero_add_mul_sum_orbitMultiplicity`), the `ℓ * r`-th spectral
   moment expansion (`Hypermatrix.spectralMoment_mul_eq_sum_orbitMultiplicity`), and Vandermonde
   uniqueness of orbit multiplicities
   (`Hypermatrix.orbitMultiplicity_eq_of_forall_spectralMoment_mul`).

## Main declarations

* `Hypermatrix.spectralMoment_eq_shaoQiHuTraceSum`.
* `Hypermatrix.card_roots_charpoly`, `Hypermatrix.algMultiplicity_reindex`,
  `Hypermatrix.orbitMultiplicity_reindex`, `Hypermatrix.spectralMoment_reindex`,
  `Hypermatrix.isRoot_charpoly_iff_isEigenvalue`, `Hypermatrix.mem_roots_charpoly_iff_isEigenvalue`,
  `Hypermatrix.algMultiplicity_pos_iff_isEigenvalue`,
  `Hypermatrix.algMultiplicity_eq_zero_iff_not_isEigenvalue`, `Hypermatrix.exists_isEigenvalue`,
  `Hypermatrix.spectralMoment_eq_sum_algMultiplicity`, `Hypermatrix.charpoly_zero`,
  `Hypermatrix.spectralMoment_zero_zero`, `Hypermatrix.spectralMoment_zero_ne_shaoQiHuTraceSum`,
  `Hypermatrix.spectralMoment_zero_fin_two_order_three`, `Hypermatrix.shao_qi_hu_trace_formula`.
* `Hypermatrix.algMultiplicity_eq_of_pow_eq`, `Hypermatrix.algMultiplicity_eq_orbitMultiplicity`,
  `Hypermatrix.charpoly_eq_pow_mul_prod_X_pow_sub_C`,
  `Hypermatrix.algMultiplicity_zero_add_mul_sum_orbitMultiplicity`,
  `Hypermatrix.spectralMoment_mul_eq_sum_orbitMultiplicity`,
  `Hypermatrix.orbitMultiplicity_eq_of_forall_spectralMoment_mul`.

## References

* Lixiang Chen, Edwin R. van Dam, Changjiang Bu, *Spectra of power hypergraphs and signed graphs
  via parity-closed walks*, arXiv:2302.10496 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Polynomial

namespace Hypermatrix

/-! ### Section 1: Polynomial helpers for `r`-symmetric factorizations -/

private lemma rootMultiplicity_finset_prod {α : Type*} (T : Finset α)
    (f : α → ℂ[X]) (hf : ∀ a ∈ T, f a ≠ 0) (μ : ℂ) :
    (∏ a ∈ T, f a).rootMultiplicity μ = ∑ a ∈ T, (f a).rootMultiplicity μ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert b s hbs ih =>
    have hb0 : f b ≠ 0 := hf b (Finset.mem_insert_self b s)
    have hs0 : (∏ a ∈ s, f a) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a ha ↦ hf a (Finset.mem_insert_of_mem ha)
    rw [Finset.prod_insert hbs, Polynomial.rootMultiplicity_mul (mul_ne_zero hb0 hs0),
      Finset.sum_insert hbs, ih (fun a ha ↦ hf a (Finset.mem_insert_of_mem ha))]

private lemma rootMultiplicity_pow_nat (p : ℂ[X]) (hp : p ≠ 0) (k : ℕ) (μ : ℂ) :
    (p ^ k).rootMultiplicity μ = k * p.rootMultiplicity μ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Polynomial.rootMultiplicity_mul (mul_ne_zero hp (pow_ne_zero m hp)),
      ih, Nat.succ_mul, add_comm]

private lemma sum_roots_map_finset_prod {α : Type*} (T : Finset α)
    (f : α → ℂ[X]) (hf : ∀ a ∈ T, f a ≠ 0) (g : ℂ → ℂ) :
    ((∏ a ∈ T, f a).roots.map g).sum = ∑ a ∈ T, ((f a).roots.map g).sum := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert b s hbs ih =>
    have hb0 : f b ≠ 0 := hf b (Finset.mem_insert_self b s)
    have hs0 : (∏ a ∈ s, f a) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a ha ↦ hf a (Finset.mem_insert_of_mem ha)
    rw [Finset.prod_insert hbs, Polynomial.roots_mul (mul_ne_zero hb0 hs0),
      Multiset.map_add, Multiset.sum_add, Finset.sum_insert hbs,
      ih (fun a ha ↦ hf a (Finset.mem_insert_of_mem ha))]

private lemma multiset_sum_mul_pow (s : Multiset ℂ) (ζ : ℂ) (d : ℕ) :
    ((s.map (ζ * ·)).map (· ^ d)).sum = ζ ^ d * (s.map (· ^ d)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, mul_pow, ih,
      Multiset.map_cons, Multiset.sum_cons, mul_add]

private lemma multiset_sum_of_forall_eq (m : Multiset ℂ) (c : ℂ) (hc : ∀ z ∈ m, z = c) :
    m.sum = (Multiset.card m : ℂ) * c := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      hc a (Multiset.mem_cons_self a s), ih (fun z hz ↦ hc z (Multiset.mem_cons_of_mem hz)),
      add_comm]

private lemma rootMultiplicity_X_pow_sub_C {r : ℕ} (hr : 2 ≤ r) {s : ℂ} (hs : s ≠ 0) (μ : ℂ) :
    (Polynomial.X ^ r - Polynomial.C s).rootMultiplicity μ = if μ ^ r = s then 1 else 0 := by
  set q : ℂ[X] := Polynomial.X ^ r - Polynomial.C s
  have hq_monic : q.Monic := Polynomial.monic_X_pow_sub_C s (by omega)
  split_ifs with hμs
  · have hroot : q.IsRoot μ := by simp [q, Polynomial.IsRoot.def, hμs]
    have hμ0 : μ ≠ 0 := fun h0 ↦ hs (by rw [← hμs, h0, zero_pow (by omega)])
    have hderiv_not_root : ¬ q.derivative.IsRoot μ := by
      rw [Polynomial.IsRoot.def]
      simp only [q, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_C, sub_zero, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero (r - 1) hμ0)
    have hd0 : q.derivative.rootMultiplicity μ = 0 :=
      Polynomial.rootMultiplicity_eq_zero hderiv_not_root
    have hpos : 0 < q.rootMultiplicity μ :=
      (Polynomial.rootMultiplicity_pos hq_monic.ne_zero).mpr hroot
    have hsub := Polynomial.derivative_rootMultiplicity_of_root hroot
    omega
  · refine Polynomial.rootMultiplicity_eq_zero ?_
    rw [Polynomial.IsRoot.def]; simp [q, sub_eq_zero, hμs]

private lemma rootMultiplicity_eq_of_pow_eq_poly {P : ℂ[X]} (hP : P.Monic) {r : ℕ} (hr : 2 ≤ r)
    (hsym : ∀ d : ℕ, 1 ≤ d → ¬ (r ∣ d) → (P.roots.map (· ^ d)).sum = 0)
    {μ₁ μ₂ : ℂ} (hμ : μ₁ ^ r = μ₂ ^ r) :
    P.rootMultiplicity μ₁ = P.rootMultiplicity μ₂ := by
  by_cases hμ₁ : μ₁ = 0
  · subst hμ₁
    rw [zero_pow (by omega)] at hμ
    have hμ₂ : μ₂ = 0 := eq_zero_of_pow_eq_zero hμ.symm
    subst hμ₂; rfl
  · let ζ : ℂ := μ₂ / μ₁
    have hζr : ζ ^ r = 1 := by rw [div_pow, ← hμ, div_self (pow_ne_zero r hμ₁)]
    have hζ0 : ζ ≠ 0 := fun h0 ↦ by
      have : (0 : ℂ) ^ r = 1 := h0 ▸ hζr
      rw [zero_pow (by omega)] at this; exact zero_ne_one this
    set M : Multiset ℂ := P.roots.map (ζ * ·)
    let Q : ℂ[X] := (M.map fun a ↦ Polynomial.X - Polynomial.C a).prod
    have hQ_monic : Q.Monic := Polynomial.monic_multiset_prod_of_monic _ _ fun f hf ↦ by
      obtain ⟨_, -, rfl⟩ := Multiset.mem_map.mp hf
      exact Polynomial.monic_X_sub_C _
    have hQ_roots : Q.roots = M := Polynomial.roots_multiset_prod_X_sub_C M
    have hQ_deg : Q.natDegree = P.natDegree := by
      rw [(IsAlgClosed.splits Q).natDegree_eq_card_roots, hQ_roots,
        Multiset.card_map, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
    have hQP : Q = P := by
      refine Polynomial.eq_of_monic_of_natDegree_eq_of_sum_roots_pow_eq hQ_monic hP hQ_deg
        fun d hd ↦ ?_
      rw [hQ_roots, multiset_sum_mul_pow]
      by_cases hdvd : r ∣ d
      · obtain ⟨k, rfl⟩ := hdvd; rw [pow_mul, hζr, one_pow, one_mul]
      · rw [hsym d hd hdvd, mul_zero]
    have hroots_eq : M = P.roots := hQ_roots.symm.trans (congrArg _ hQP)
    have hζμ₁ : ζ * μ₁ = μ₂ := div_mul_cancel₀ μ₂ hμ₁
    rw [← hζμ₁, ← Polynomial.count_roots, ← Polynomial.count_roots]
    conv_rhs => rw [← hroots_eq]
    exact (Multiset.count_map_eq_count' (ζ * ·) P.roots (mul_right_injective₀ hζ0) μ₁).symm

/-! ### Section 2: The Shao–Qi–Hu Combinatorial Trace Formula -/

/-- **Shao–Qi–Hu Combinatorial Trace Formula**
(J.-Y. Shao, L. Qi, and S. Hu, *Some new trace formulas of tensors with applications in spectral
hypergraph theory*, Linear Multilinear Algebra 63(5) (2015), 971–992, Theorem 3.1 / eq. (3.5);
building on S. Hu, Z. Huang, C. Ling, and L. Qi, *J. Symbolic Comput.* 50 (2013), 508–531, §6, and
A. Morozov and S. Shakirov, *J. Phys. A* 43 (2010), 295201):
for any nonempty finite index set `V`, order `r ≥ 2`, complex hypermatrix `A : Hypermatrix r V ℂ`,
and integer `d ≥ 1`, the `d`-th spectral moment equals
`((r - 1 : ℂ) ^ (Fintype.card V - 1)) * A.shaoQiHuTraceSum d`. -/
theorem spectralMoment_eq_shaoQiHuTraceSum
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {r : ℕ} (hr : 2 ≤ r)
    (A : Hypermatrix r V ℂ) {d : ℕ} (hd : 1 ≤ d) :
    A.spectralMoment d = ((r - 1 : ℂ) ^ (Fintype.card V - 1)) * A.shaoQiHuTraceSum d :=
  spectralMoment_eq_shaoQiHuTraceSum_proved hr A hd

/-! ### Section 3: Eigenvalue, multiplicity, zero-tensor, and ordered-trace corollaries -/

section BasicCorollaries
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {r : ℕ}

/-- The root multiset `A.charpoly.roots` has cardinality `|V| * (r - 1) ^ (|V| - 1)`. -/
theorem card_roots_charpoly (hr : 2 ≤ r) (A : Hypermatrix r V ℂ) :
    Multiset.card A.charpoly.roots = Fintype.card V * (r - 1) ^ (Fintype.card V - 1) := by
  rw [← (splits_charpoly A).natDegree_eq_card_roots, natDegree_charpoly hr A]

/-- Reindexing `A` along `e : W ≃ V` preserves algebraic multiplicities. -/
theorem algMultiplicity_reindex (hr : 2 ≤ r) (e : W ≃ V) (A : Hypermatrix r V ℂ) (μ : ℂ) :
    (A.reindex e).algMultiplicity μ = A.algMultiplicity μ := by
  rw [algMultiplicity_def, algMultiplicity_def, reindex_def, charpoly_reindex hr e A]

/-- Reindexing `A` along `e : W ≃ V` preserves `r`-th root orbit multiplicities. -/
theorem orbitMultiplicity_reindex (hr : 2 ≤ r) (e : W ≃ V) (A : Hypermatrix r V ℂ) (s : ℂ) :
    (A.reindex e).orbitMultiplicity s = A.orbitMultiplicity s := by
  rw [orbitMultiplicity_def, orbitMultiplicity_def, algMultiplicity_reindex hr e A]

/-- Reindexing `A` along `e : W ≃ V` preserves all spectral moments. -/
theorem spectralMoment_reindex (hr : 2 ≤ r) (e : W ≃ V) (A : Hypermatrix r V ℂ) (d : ℕ) :
    (A.reindex e).spectralMoment d = A.spectralMoment d := by
  rw [spectralMoment_def, spectralMoment_def, reindex_def, charpoly_reindex hr e A]

/-- `μ : ℂ` is a root of `A.charpoly` if and only if `μ` is an eigenvalue of `A`. -/
theorem isRoot_charpoly_iff_isEigenvalue [Nonempty V] (hr : 2 ≤ r) (A : Hypermatrix r V ℂ)
    (μ : ℂ) :
    A.charpoly.IsRoot μ ↔ A.IsEigenvalue μ := by
  rw [← Polynomial.mem_roots (charpoly_ne_zero hr A)]
  exact mem_spectrumMultiset_iff_isEigenvalue hr A μ

/-- `μ : ℂ` belongs to `A.charpoly.roots` if and only if `μ` is an eigenvalue of `A`. -/
theorem mem_roots_charpoly_iff_isEigenvalue [Nonempty V] (hr : 2 ≤ r) (A : Hypermatrix r V ℂ)
    (μ : ℂ) :
    μ ∈ A.charpoly.roots ↔ A.IsEigenvalue μ :=
  mem_spectrumMultiset_iff_isEigenvalue hr A μ

/-- The algebraic multiplicity `A.algMultiplicity μ` is positive if and only if `μ` is an
eigenvalue of `A`. -/
theorem algMultiplicity_pos_iff_isEigenvalue [Nonempty V] (hr : 2 ≤ r) (A : Hypermatrix r V ℂ)
    (μ : ℂ) :
    0 < A.algMultiplicity μ ↔ A.IsEigenvalue μ := by
  rw [algMultiplicity_def, Polynomial.rootMultiplicity_pos (charpoly_ne_zero hr A),
    isRoot_charpoly_iff_isEigenvalue hr A μ]

/-- `A.algMultiplicity μ = 0` if and only if `μ` is not an eigenvalue of `A`. -/
theorem algMultiplicity_eq_zero_iff_not_isEigenvalue [Nonempty V] (hr : 2 ≤ r)
    (A : Hypermatrix r V ℂ) (μ : ℂ) :
    A.algMultiplicity μ = 0 ↔ ¬ A.IsEigenvalue μ := by
  rw [← algMultiplicity_pos_iff_isEigenvalue hr A]; omega

omit [DecidableEq V] in
/-- Every complex hypermatrix of order `r ≥ 2` on a nonempty finite index set admits at least one
complex eigenvalue. -/
theorem exists_isEigenvalue [Nonempty V] (hr : 2 ≤ r) (A : Hypermatrix r V ℂ) :
    ∃ μ : ℂ, A.IsEigenvalue μ := by
  classical
  have hpos : 0 < Multiset.card A.charpoly.roots := by
    rw [card_roots_charpoly hr A]
    exact Nat.mul_pos Fintype.card_pos (Nat.pow_pos (by omega))
  obtain ⟨μ, hμ⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  exact ⟨μ, (mem_roots_charpoly_iff_isEigenvalue hr A μ).mp hμ⟩

/-- Expansion of `A.spectralMoment d` over distinct roots weighted by `A.algMultiplicity`. -/
theorem spectralMoment_eq_sum_algMultiplicity (hr : 2 ≤ r) (A : Hypermatrix r V ℂ) (d : ℕ) :
    A.spectralMoment d =
      ∑ μ ∈ A.charpoly.roots.toFinset, (A.algMultiplicity μ : ℂ) * μ ^ d := by
  classical
  have _ := monic_charpoly hr A
  rw [spectralMoment_def, Finset.sum_multiset_map_count]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Polynomial.count_roots, ← algMultiplicity_def, nsmul_eq_mul]

/-- **Zero-hypermatrix characteristic polynomial**: for `2 ≤ r`,
`(0 : Hypermatrix r V ℂ).charpoly = X ^ (Fintype.card V * (r - 1) ^ (Fintype.card V - 1))`. -/
theorem charpoly_zero (hr : 2 ≤ r) :
    (0 : Hypermatrix r V ℂ).charpoly =
      Polynomial.X ^ (Fintype.card V * (r - 1) ^ (Fintype.card V - 1)) := by
  refine Polynomial.funext fun μ ↦ ?_
  rw [charpoly_eval, sub_zero, det_smul hr, det_unitTensor hr, mul_one,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- **Order-`0` spectral moment of the zero hypermatrix**: for `2 ≤ r`,
`(0 : Hypermatrix r V ℂ).spectralMoment 0 = Fintype.card V * (r - 1) ^ (Fintype.card V - 1)`. -/
theorem spectralMoment_zero_zero (hr : 2 ≤ r) :
    (0 : Hypermatrix r V ℂ).spectralMoment 0 =
      (Fintype.card V * (r - 1) ^ (Fintype.card V - 1) : ℕ) := by
  rw [spectralMoment_def, charpoly_zero hr, Polynomial.roots_X_pow]; simp

/-- **General `d = 0` hypothesis-sharpness**: for every nonempty `V` and `2 ≤ r`, the Shao–Qi–Hu
trace formula fails at `d = 0` on `0 : Hypermatrix r V ℂ`. -/
theorem spectralMoment_zero_ne_shaoQiHuTraceSum [Nonempty V] (hr : 2 ≤ r) :
    (0 : Hypermatrix r V ℂ).spectralMoment 0 ≠
      ((r - 1 : ℂ) ^ (Fintype.card V - 1)) * (0 : Hypermatrix r V ℂ).shaoQiHuTraceSum 0 := by
  rw [spectralMoment_zero_zero hr, shaoQiHuTraceSum_zero, mul_zero]
  have hpos : 0 < Fintype.card V * (r - 1) ^ (Fintype.card V - 1) :=
    Nat.mul_pos Fintype.card_pos (Nat.pow_pos (by omega))
  exact Nat.cast_ne_zero.mpr hpos.ne'

/-- **Concrete `d = 0` sharpness witness on `V = Fin 2`, `r = 3`, `A = 0`**:
`A.spectralMoment 0 = 4`, whereas `((3 - 1 : ℂ) ^ (2 - 1)) * A.shaoQiHuTraceSum 0 = 0`. -/
theorem spectralMoment_zero_fin_two_order_three :
    let A : Hypermatrix 3 (Fin 2) ℂ := 0
    A.spectralMoment 0 = 4 ∧
      ((3 - 1 : ℂ) ^ (Fintype.card (Fin 2) - 1)) * A.shaoQiHuTraceSum 0 = 0 ∧
      A.spectralMoment 0 ≠
        ((3 - 1 : ℂ) ^ (Fintype.card (Fin 2) - 1)) * A.shaoQiHuTraceSum 0 := by
  dsimp only
  refine ⟨?_, by simp, spectralMoment_zero_ne_shaoQiHuTraceSum (by decide)⟩
  rw [spectralMoment_zero_zero (by decide)]; norm_num

end BasicCorollaries

/-- **Shao–Qi–Hu trace formula on `Fin n`** (Shao–Qi–Hu 2015, eq. (3.5)): for `1 ≤ n`, `2 ≤ r`,
`A : Hypermatrix r (Fin n) ℂ`, and `1 ≤ d`,
`A.spectralMoment d = (r - 1) ^ (n - 1) * orderedShaoQiHuSum A d`. -/
theorem shao_qi_hu_trace_formula {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r)
    (A : Hypermatrix r (Fin n) ℂ) {d : ℕ} (hd : 1 ≤ d) :
    A.spectralMoment d = ((r - 1 : ℂ) ^ (n - 1)) * orderedShaoQiHuSum A d := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [spectralMoment_eq_shaoQiHuTraceSum hr A hd, Fintype.card_fin,
    shaoQiHuTraceSum_fin_eq_orderedShaoQiHuSum]

/-! ### Section 4: `r`-symmetric characteristic polynomial factorization -/

section KSymmetric
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

/-- **Rotational invariance of algebraic multiplicity**: if `A.spectralMoment d = 0` whenever
`1 ≤ d` and `¬ (r ∣ d)`, then any `μ₁, μ₂ : ℂ` with `μ₁ ^ r = μ₂ ^ r` have equal algebraic
multiplicity `A.algMultiplicity μ₁ = A.algMultiplicity μ₂`. -/
theorem algMultiplicity_eq_of_pow_eq (hr : 2 ≤ r) (A : Hypermatrix r V ℂ)
    (hsym : ∀ d : ℕ, 1 ≤ d → ¬ (r ∣ d) → A.spectralMoment d = 0)
    {μ₁ μ₂ : ℂ} (hμ : μ₁ ^ r = μ₂ ^ r) :
    A.algMultiplicity μ₁ = A.algMultiplicity μ₂ := by
  rw [algMultiplicity_def, algMultiplicity_def]
  refine rootMultiplicity_eq_of_pow_eq_poly (monic_charpoly hr A) hr ?_ hμ
  intro d hd hndvd
  rw [← spectralMoment_def]
  exact hsym d hd hndvd

/-- Under `r`-symmetry of positive spectral moments, every `r`-th root `μ` of `s` (`μ ^ r = s`) has
algebraic multiplicity equal to `A.orbitMultiplicity s`. -/
theorem algMultiplicity_eq_orbitMultiplicity (hr : 2 ≤ r) (A : Hypermatrix r V ℂ)
    (hsym : ∀ d : ℕ, 1 ≤ d → ¬ (r ∣ d) → A.spectralMoment d = 0)
    {μ s : ℂ} (hμ : μ ^ r = s) :
    A.algMultiplicity μ = A.orbitMultiplicity s := by
  rw [orbitMultiplicity_def]
  refine algMultiplicity_eq_of_pow_eq hr A hsym ?_
  rw [hμ, Complex.cpow_nat_inv_pow s (by omega)]

/-- **`r`-symmetric characteristic polynomial factorization**: if `2 ≤ r`,
`∀ d ≥ 1, ¬ (r ∣ d) → A.spectralMoment d = 0`, and `S : Finset ℂ` (`0 ∉ S`) contains `μ ^ r` for
every nonzero eigenvalue `μ` of `A`, then
`A.charpoly = X ^ A.algMultiplicity 0 * ∏ s ∈ S, (X ^ r - C s) ^ A.orbitMultiplicity s`. -/
theorem charpoly_eq_pow_mul_prod_X_pow_sub_C [Nonempty V] (hr : 2 ≤ r) (A : Hypermatrix r V ℂ)
    (hsym : ∀ d : ℕ, 1 ≤ d → ¬ (r ∣ d) → A.spectralMoment d = 0)
    {S : Finset ℂ} (hS0 : (0 : ℂ) ∉ S)
    (hS : ∀ μ : ℂ, μ ≠ 0 → A.IsEigenvalue μ → μ ^ r ∈ S) :
    A.charpoly =
      Polynomial.X ^ A.algMultiplicity 0 *
        ∏ s ∈ S, (Polynomial.X ^ r - Polynomial.C s) ^ A.orbitMultiplicity s := by
  set Q : ℂ[X] := Polynomial.X ^ A.algMultiplicity 0 *
    ∏ s ∈ S, (Polynomial.X ^ r - Polynomial.C s) ^ A.orbitMultiplicity s
  have hP_mon : A.charpoly.Monic := monic_charpoly hr A
  have hQ_mon : Q.Monic :=
    (Polynomial.monic_X_pow _).mul (Polynomial.monic_prod_of_monic _ _ fun s _ ↦
      (Polynomial.monic_X_pow_sub_C s (by omega)).pow _)
  have hroots : A.charpoly.roots = Q.roots := Multiset.ext.mpr fun μ ↦ by
    rw [Polynomial.count_roots, Polynomial.count_roots, ← algMultiplicity_def]
    have hQ_mult : Q.rootMultiplicity μ =
        (Polynomial.X ^ A.algMultiplicity 0 : ℂ[X]).rootMultiplicity μ +
          ∑ s ∈ S, A.orbitMultiplicity s *
            (Polynomial.X ^ r - Polynomial.C s).rootMultiplicity μ := by
      rw [Polynomial.rootMultiplicity_mul hQ_mon.ne_zero,
        rootMultiplicity_finset_prod S _ (fun s _ ↦
          ((Polynomial.monic_X_pow_sub_C s (by omega)).pow _).ne_zero)]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      exact rootMultiplicity_pow_nat _ (Polynomial.monic_X_pow_sub_C s (by omega)).ne_zero _ μ
    rw [hQ_mult]
    by_cases hμ0 : μ = 0
    · subst hμ0
      have hX0 : (Polynomial.X ^ A.algMultiplicity 0 : ℂ[X]).rootMultiplicity 0 =
          A.algMultiplicity 0 := by
        rw [← Polynomial.count_roots, Polynomial.roots_X_pow]; simp
      have hsum0 : ∑ s ∈ S, A.orbitMultiplicity s *
          (Polynomial.X ^ r - Polynomial.C s).rootMultiplicity 0 = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hs_ne : s ≠ 0 := fun h0 ↦ hS0 (h0 ▸ hs)
        rw [rootMultiplicity_X_pow_sub_C hr hs_ne 0, zero_pow (by omega)]
        simp [hs_ne.symm]
      rw [hX0, hsum0, add_zero]
    · have hXμ : (Polynomial.X ^ A.algMultiplicity 0 : ℂ[X]).rootMultiplicity μ = 0 := by
        refine Polynomial.rootMultiplicity_eq_zero ?_
        rw [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_X]
        exact pow_ne_zero _ hμ0
      rw [hXμ, zero_add]
      by_cases hmem : μ ^ r ∈ S
      · rw [Finset.sum_eq_single (μ ^ r)]
        · have hs_ne : μ ^ r ≠ 0 := pow_ne_zero r hμ0
          rw [rootMultiplicity_X_pow_sub_C hr hs_ne μ]
          simp [algMultiplicity_eq_orbitMultiplicity hr A hsym rfl]
        · intro s hs hne
          have hs_ne : s ≠ 0 := fun h0 ↦ hS0 (h0 ▸ hs)
          rw [rootMultiplicity_X_pow_sub_C hr hs_ne μ]; simp [hne.symm]
        · exact fun h ↦ absurd hmem h
      · have hsum0 : ∑ s ∈ S, A.orbitMultiplicity s *
            (Polynomial.X ^ r - Polynomial.C s).rootMultiplicity μ = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hs_ne : s ≠ 0 := fun h0 ↦ hS0 (h0 ▸ hs)
          have hne : μ ^ r ≠ s := fun heq ↦ hmem (heq ▸ hs)
          rw [rootMultiplicity_X_pow_sub_C hr hs_ne μ]; simp [hne]
        rw [hsum0, (algMultiplicity_eq_zero_iff_not_isEigenvalue hr A μ).mpr]
        exact fun heig ↦ hmem (hS μ hμ0 heig)
  rw [(splits_charpoly A).eq_prod_roots_of_monic hP_mon,
    (IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ_mon, hroots]

/-- **Total degree decomposition for `r`-symmetric hypermatrices**: under the hypotheses of
`charpoly_eq_pow_mul_prod_X_pow_sub_C`,
`A.algMultiplicity 0 + r * ∑ s ∈ S, A.orbitMultiplicity s = |V| * (r - 1) ^ (|V| - 1)`. -/
theorem algMultiplicity_zero_add_mul_sum_orbitMultiplicity [Nonempty V] (hr : 2 ≤ r)
    (A : Hypermatrix r V ℂ)
    (hsym : ∀ d : ℕ, 1 ≤ d → ¬ (r ∣ d) → A.spectralMoment d = 0)
    {S : Finset ℂ} (hS0 : (0 : ℂ) ∉ S)
    (hS : ∀ μ : ℂ, μ ≠ 0 → A.IsEigenvalue μ → μ ^ r ∈ S) :
    A.algMultiplicity 0 + r * ∑ s ∈ S, A.orbitMultiplicity s =
      Fintype.card V * (r - 1) ^ (Fintype.card V - 1) := by
  have hfac := charpoly_eq_pow_mul_prod_X_pow_sub_C hr A hsym hS0 hS
  have hdeg := congrArg Polynomial.natDegree hfac
  rw [natDegree_charpoly hr A] at hdeg
  have hmon_prod :
      (∏ s ∈ S, (Polynomial.X ^ r - Polynomial.C s) ^ A.orbitMultiplicity s).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun s _ ↦
      (Polynomial.monic_X_pow_sub_C s (by omega)).pow _
  rw [(Polynomial.monic_X_pow _).natDegree_mul hmon_prod, Polynomial.natDegree_X_pow,
    Polynomial.natDegree_prod_of_monic _ _ (fun s _ ↦
      (Polynomial.monic_X_pow_sub_C s (by omega)).pow _)] at hdeg
  have hsum : (∑ s ∈ S, ((Polynomial.X ^ r - Polynomial.C s) ^ A.orbitMultiplicity s).natDegree) =
      r * ∑ s ∈ S, A.orbitMultiplicity s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_pow_sub_C, mul_comm]
  rw [hsum] at hdeg
  exact hdeg.symm

/-- **Spectral moment formula at multiples of `r`**: under the hypotheses of
`charpoly_eq_pow_mul_prod_X_pow_sub_C`, for every `ℓ ≥ 1`,
`A.spectralMoment (ℓ * r) = ∑ s ∈ S, (r : ℂ) * (A.orbitMultiplicity s : ℂ) * s ^ ℓ`. -/
theorem spectralMoment_mul_eq_sum_orbitMultiplicity [Nonempty V] (hr : 2 ≤ r)
    (A : Hypermatrix r V ℂ)
    (hsym : ∀ d : ℕ, 1 ≤ d → ¬ (r ∣ d) → A.spectralMoment d = 0)
    {S : Finset ℂ} (hS0 : (0 : ℂ) ∉ S)
    (hS : ∀ μ : ℂ, μ ≠ 0 → A.IsEigenvalue μ → μ ^ r ∈ S)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    A.spectralMoment (ℓ * r) =
      ∑ s ∈ S, (r : ℂ) * (A.orbitMultiplicity s : ℂ) * s ^ ℓ := by
  have hfac := charpoly_eq_pow_mul_prod_X_pow_sub_C hr A hsym hS0 hS
  rw [spectralMoment_def, hfac]
  have hX_ne : (Polynomial.X ^ A.algMultiplicity 0 : ℂ[X]) ≠ 0 :=
    (Polynomial.monic_X_pow _).ne_zero
  have hprod_ne : (∏ s ∈ S, (Polynomial.X ^ r - Polynomial.C s) ^ A.orbitMultiplicity s) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun s _ ↦
      (Polynomial.monic_X_pow_sub_C s (by omega)).pow _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero hX_ne hprod_ne), Multiset.map_add, Multiset.sum_add]
  have hzero_part : (((Polynomial.X ^ A.algMultiplicity 0 : ℂ[X]).roots).map
      (· ^ (ℓ * r))).sum = 0 := by
    have hlr0 : ℓ * r ≠ 0 := (Nat.mul_pos hℓ (by omega : 0 < r)).ne'
    rw [Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.map_singleton,
      zero_pow hlr0, Multiset.sum_nsmul, Multiset.sum_singleton, smul_zero]
  rw [hzero_part, zero_add, sum_roots_map_finset_prod S _ (fun s _ ↦
    ((Polynomial.monic_X_pow_sub_C s (by omega)).pow _).ne_zero)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Polynomial.roots_pow, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]
  set q : ℂ[X] := Polynomial.X ^ r - Polynomial.C s
  have hq_ne : q ≠ 0 := (Polynomial.monic_X_pow_sub_C s (by omega)).ne_zero
  have hsum_q : (q.roots.map (· ^ (ℓ * r))).sum = (r : ℂ) * s ^ ℓ := by
    rw [multiset_sum_of_forall_eq _ (s ^ ℓ)]
    · rw [Multiset.card_map, ← (IsAlgClosed.splits q).natDegree_eq_card_roots,
        Polynomial.natDegree_X_pow_sub_C]
    · intro z hz
      obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hz
      have hroot : q.IsRoot μ := (Polynomial.mem_roots hq_ne).mp hμ
      rw [Polynomial.IsRoot.def] at hroot
      simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hroot
      rw [mul_comm, pow_mul, hroot]
  rw [hsum_q]; ring

/-- **Vandermonde determination of `orbitMultiplicity`**: under the hypotheses of
`charpoly_eq_pow_mul_prod_X_pow_sub_C`, if `w : ℂ → ℂ` satisfies
`A.spectralMoment (ℓ * r) = ∑ s ∈ S, (r : ℂ) * w s * s ^ ℓ` for `1 ≤ ℓ ≤ #S`, then
`(A.orbitMultiplicity s : ℂ) = w s` for every `s ∈ S`. -/
theorem orbitMultiplicity_eq_of_forall_spectralMoment_mul [Nonempty V] (hr : 2 ≤ r)
    (A : Hypermatrix r V ℂ)
    (hsym : ∀ d : ℕ, 1 ≤ d → ¬ (r ∣ d) → A.spectralMoment d = 0)
    {S : Finset ℂ} (hS0 : (0 : ℂ) ∉ S)
    (hS : ∀ μ : ℂ, μ ≠ 0 → A.IsEigenvalue μ → μ ^ r ∈ S)
    {w : ℂ → ℂ}
    (hw : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ #S →
      A.spectralMoment (ℓ * r) = ∑ s ∈ S, (r : ℂ) * w s * s ^ ℓ) :
    ∀ s ∈ S, (A.orbitMultiplicity s : ℂ) = w s := by
  have heq : ∀ s ∈ S, (r : ℂ) * (A.orbitMultiplicity s : ℂ) = (r : ℂ) * w s := by
    refine Finset.eq_of_forall_sum_mul_pow_eq hS0 fun ℓ hℓ1 hℓ2 ↦ ?_
    rw [← spectralMoment_mul_eq_sum_orbitMultiplicity hr A hsym hS0 hS hℓ1, hw ℓ hℓ1 hℓ2]
  intro s hs
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : r ≠ 0)) (heq s hs)

end KSymmetric

end Hypermatrix

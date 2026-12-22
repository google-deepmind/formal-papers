/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley

/-!
# Spectra of Circulant Graphs and Wasin So's Integrality Theorem

This module develops the discrete Fourier spectral theory of finite circulant graphs
`SimpleGraph.circulantGraph s` on `ZMod n` (`[NeZero n]`), establishes unit-orbit equivalence on
`ZMod n` via greatest common divisors, expresses the eigenvalues of integral circulant gcd-graphs
`SimpleGraph.icgGraph n D` as sums of Ramanujan sums (`ZMod.ramanujanSum` /
`ZMod.intRamanujanSum`), proves Wasin So's cyclotomic characterization of adjacency-integral
circulant graphs, and provides concrete integral and non-integral cycle witnesses (`cycleGraph 3`
and `cycleGraph 5`). All results are proved under standard Lean axioms.

## Main declarations

- **Circulant DFT eigenvalues & diagonalization (`SimpleGraph`)**:
  `SimpleGraph.circulantEigenvalue`, `SimpleGraph.isRegularOfDegree_circulantGraph_of_symm`,
  `SimpleGraph.adjMatrix_circulantGraph_mulVec_stdAddChar`,
  `SimpleGraph.charpoly_adjMatrix_circulantGraph_complex`,
  `SimpleGraph.charpoly_adjMatrix_circulantGraph_real`,
  `SimpleGraph.mem_range_adjEigenvalues_circulantGraph_iff`,
  `SimpleGraph.adjEigenvalues_zero_circulantGraph`,
  `SimpleGraph.adjEigenvalues_last_circulantGraph`.
- **Adjacency integrality, unit orbits & Wasin So's theorem (`SimpleGraph`, `ZMod`)**:
  `SimpleGraph.IsAdjIntegral`, `ZMod.exists_unit_mul_eq_iff_gcd_eq`,
  `SimpleGraph.circulantEigenvalue_icgGraph`,
  `SimpleGraph.circulantEigenvalue_icgGraph_eq_intRamanujanSum`,
  `SimpleGraph.isRegularOfDegree_icgGraph`, `SimpleGraph.icgGraph_set_isAdjIntegral`,
  `SimpleGraph.circulantGraph_unitInvariant_of_isAdjIntegral`,
  `SimpleGraph.isAdjIntegral_circulantGraph_iff_unitInvariant`,
  `SimpleGraph.isAdjIntegral_circulantGraph_iff`.
- **Concrete witnesses (`SimpleGraph`)**:
  `SimpleGraph.isAdjIntegral_cycleGraph_three`, `SimpleGraph.not_isAdjIntegral_cycleGraph_five`.

## References

* Milan Bašić, *On uniquely colorable Cayley graphs*, arXiv:2609.03184 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix Polynomial Pointwise

namespace SimpleGraph

/-! ### 1. Circulant DFT Eigenvalues, Regularity, and Spectral Diagonalization -/

private lemma circulantGraph_adj_iff_sub_mem {G : Type*} [AddGroup G] {s : Set G}
    (h0 : (0 : G) ∉ s) (hs_neg : -s = s) {x y : G} :
    (circulantGraph s).Adj x y ↔ y - x ∈ s := by
  rw [circulantGraph_adj]
  refine ⟨fun ⟨_, hxy⟩ ↦ hxy.elim (fun h ↦ ?_) id, fun h ↦ ⟨fun hxy ↦ ?_, Or.inr h⟩⟩
  · have hmem : -(x - y) ∈ -s := Set.neg_mem_neg.mpr h; rwa [neg_sub, hs_neg] at hmem
  · subst hxy; rw [sub_self] at h; exact h0 h

private lemma star_stdAddChar {n : ℕ} [NeZero n] (a : ZMod n) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.star_def]

/-- The `j`-th DFT eigenvalue `∑ d ∈ s, exp(2π i j d / n)` of a circulant graph on `ZMod n`. -/
noncomputable def circulantEigenvalue (n : ℕ) [NeZero n] (s : Set (ZMod n)) (j : ZMod n) : ℂ :=
  let _ := Classical.propDecidable
  ∑ d ∈ Finset.univ.filter (· ∈ s), ZMod.stdAddChar (j * d)

/-- Definitional expansion of `SimpleGraph.circulantEigenvalue`. -/
theorem circulantEigenvalue_def (n : ℕ) [NeZero n] (s : Set (ZMod n)) (j : ZMod n) :
    circulantEigenvalue n s j = (let _ := Classical.propDecidable
      ∑ d ∈ Finset.univ.filter (· ∈ s), ZMod.stdAddChar (j * d)) := by rfl

/-- Rewrites `SimpleGraph.circulantEigenvalue` using any `DecidablePred (· ∈ s)` instance. -/
theorem circulantEigenvalue_eq_sum_filter (n : ℕ) [NeZero n] (s : Set (ZMod n))
    [DecidablePred (· ∈ s)] (j : ZMod n) :
    circulantEigenvalue n s j = ∑ d ∈ Finset.univ.filter (· ∈ s), ZMod.stdAddChar (j * d) := by
  rw [circulantEigenvalue_def]; exact Finset.sum_congr (by ext d; simp) fun _ _ ↦ rfl

/-- At frequency `0`, `SimpleGraph.circulantEigenvalue` counts the elements of `s`. -/
@[simp, grind =] theorem circulantEigenvalue_zero (n : ℕ) [NeZero n] (s : Set (ZMod n))
    [DecidablePred (· ∈ s)] :
    circulantEigenvalue n s 0 = ((Finset.univ.filter (· ∈ s)).card : ℂ) := by
  rw [circulantEigenvalue_eq_sum_filter]; simp

/-- Unconditional `Nat.card` form of `SimpleGraph.circulantEigenvalue_zero`. -/
theorem circulantEigenvalue_zero_eq_natCard (n : ℕ) [NeZero n] (s : Set (ZMod n)) :
    circulantEigenvalue n s 0 = (Nat.card s : ℂ) := by
  classical
  rw [circulantEigenvalue_zero, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Relates `SimpleGraph.circulantEigenvalue` to `ZMod.dft` of the indicator function of `s`. -/
theorem circulantEigenvalue_eq_dft (n : ℕ) [NeZero n] (s : Set (ZMod n)) (j : ZMod n) :
    circulantEigenvalue n s j = ZMod.dft (s.indicator (fun _ ↦ (1 : ℂ))) (-j) := by
  classical
  rw [circulantEigenvalue_eq_sum_filter, Finset.sum_filter, ZMod.dft_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hd : d ∈ s <;> simp [hd, smul_eq_mul, mul_comm]

/-- Symmetry in the frequency when the jump set satisfies `-s = s`. -/
theorem circulantEigenvalue_neg_right {n : ℕ} [NeZero n] {s : Set (ZMod n)} (hs_neg : -s = s)
    (j : ZMod n) : circulantEigenvalue n s (-j) = circulantEigenvalue n s j := by
  classical
  rw [circulantEigenvalue_eq_sum_filter, circulantEigenvalue_eq_sum_filter]
  have hmem {d : ZMod n} (hd : d ∈ Finset.univ.filter (· ∈ s)) :
      -d ∈ Finset.univ.filter (· ∈ s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_neg ▸ Set.neg_mem_neg.mpr
      (Finset.mem_filter.mp hd).2⟩
  exact Finset.sum_bij (fun d _ ↦ -d) (fun _ hd ↦ hmem hd) (fun _ _ _ _ h ↦ neg_injective h)
    (fun d hd ↦ ⟨-d, hmem hd, neg_neg d⟩) (fun _ _ ↦ by rw [neg_mul, mul_neg])

/-- When `-s = s`, `SimpleGraph.circulantEigenvalue` agrees directly with `ZMod.dft` of `1_s`. -/
theorem circulantEigenvalue_eq_dft_of_neg_eq {n : ℕ} [NeZero n] {s : Set (ZMod n)}
    (hs_neg : -s = s) (j : ZMod n) :
    circulantEigenvalue n s j = ZMod.dft (s.indicator (fun _ ↦ (1 : ℂ))) j := by
  rw [← circulantEigenvalue_neg_right hs_neg j, circulantEigenvalue_eq_dft, neg_neg]

/-- Complex conjugation of `SimpleGraph.circulantEigenvalue` swaps frequency sign in general. -/
theorem star_circulantEigenvalue_eq_neg (n : ℕ) [NeZero n] (s : Set (ZMod n)) (j : ZMod n) :
    star (circulantEigenvalue n s j) = circulantEigenvalue n s (-j) := by
  classical
  rw [circulantEigenvalue_eq_sum_filter, circulantEigenvalue_eq_sum_filter, star_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_stdAddChar, neg_mul]

/-- When `-s = s`, `SimpleGraph.circulantEigenvalue` is fixed by `star`. -/
@[simp] theorem star_circulantEigenvalue {n : ℕ} [NeZero n] {s : Set (ZMod n)} (hs_neg : -s = s)
    (j : ZMod n) : star (circulantEigenvalue n s j) = circulantEigenvalue n s j := by
  rw [star_circulantEigenvalue_eq_neg, circulantEigenvalue_neg_right hs_neg]

/-- When `-s = s`, `SimpleGraph.circulantEigenvalue` has vanishing imaginary part. -/
@[simp] theorem circulantEigenvalue_im_eq_zero {n : ℕ} [NeZero n] {s : Set (ZMod n)}
    (hs_neg : -s = s) (j : ZMod n) : (circulantEigenvalue n s j).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using star_circulantEigenvalue hs_neg j)

/-- When `-s = s`, `circulantEigenvalue n s j` equals the coercion of its real part to `ℂ`. -/
theorem ofReal_re_circulantEigenvalue {n : ℕ} [NeZero n] {s : Set (ZMod n)} (hs_neg : -s = s)
    (j : ZMod n) : ((circulantEigenvalue n s j).re : ℂ) = circulantEigenvalue n s j :=
  Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (circulantEigenvalue_im_eq_zero hs_neg j))

/-- Triangle-inequality bound `‖circulantEigenvalue n s j‖ ≤ #s`. -/
theorem norm_circulantEigenvalue_le (n : ℕ) [NeZero n] (s : Set (ZMod n))
    [DecidablePred (· ∈ s)] (j : ZMod n) :
    ‖circulantEigenvalue n s j‖ ≤ ((Finset.univ.filter (· ∈ s)).card : ℝ) := by
  rw [circulantEigenvalue_eq_sum_filter]; refine (norm_sum_le _ _).trans ?_
  have hnorm : ∀ d : ZMod n, ‖ZMod.stdAddChar (j * d)‖ = 1 := fun d ↦ by
    rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
  simp [hnorm]

/-- Upper bound `(circulantEigenvalue n s j).re ≤ #s`. -/
theorem circulantEigenvalue_re_le_card (n : ℕ) [NeZero n] (s : Set (ZMod n))
    [DecidablePred (· ∈ s)] (j : ZMod n) :
    (circulantEigenvalue n s j).re ≤ ((Finset.univ.filter (· ∈ s)).card : ℝ) :=
  (Complex.re_le_norm _).trans (norm_circulantEigenvalue_le n s j)

/-- Every loopless (`0 ∉ s`) symmetric (`-s = s`) circulant graph on `ZMod n` is `#s`-regular. -/
theorem isRegularOfDegree_circulantGraph_of_symm {n : ℕ} [NeZero n] (s : Set (ZMod n))
    [DecidablePred (· ∈ s)] [DecidableRel (circulantGraph s).Adj]
    (h0 : (0 : ZMod n) ∉ s) (hs_neg : -s = s) :
    (circulantGraph s).IsRegularOfDegree (Finset.univ.filter (· ∈ s)).card := by
  intro v; rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w - v) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ sub_left_inj.mp h) (fun d hd ↦ ?_)
  · rw [mem_neighborFinset, circulantGraph_adj_iff_sub_mem h0 hs_neg] at hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
  · refine ⟨v + d, ?_, add_sub_cancel_left v d⟩
    rw [mem_neighborFinset, circulantGraph_adj_iff_sub_mem h0 hs_neg, add_sub_cancel_left]
    exact (Finset.mem_filter.mp hd).2

/-- **Fourier eigenvector equation**: for `0 ∉ s` and `-s = s`, `x ↦ ZMod.stdAddChar (j * x)` is
an eigenvector of `(circulantGraph s).adjMatrix ℂ` with eigenvalue `circulantEigenvalue n s j`. -/
theorem adjMatrix_circulantGraph_mulVec_stdAddChar {n : ℕ} [NeZero n] {s : Set (ZMod n)}
    (h0 : (0 : ZMod n) ∉ s) (hs_neg : -s = s) [DecidableRel (circulantGraph s).Adj] (j : ZMod n) :
    (circulantGraph s).adjMatrix ℂ *ᵥ (fun x ↦ ZMod.stdAddChar (j * x)) =
      (circulantEigenvalue n s j) • (fun x ↦ ZMod.stdAddChar (j * x)) := by
  classical
  ext x
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, circulantEigenvalue_eq_sum_filter,
    Finset.sum_mul, Finset.sum_filter, ← Fintype.sum_equiv (Equiv.addLeft x)
      (fun d ↦ (circulantGraph s).adjMatrix ℂ x (x + d) * ZMod.stdAddChar (j * (x + d)))
      (fun y ↦ (circulantGraph s).adjMatrix ℂ x y * ZMod.stdAddChar (j * y)) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [adjMatrix_apply, circulantGraph_adj_iff_sub_mem h0 hs_neg, add_sub_cancel_left]
  by_cases hd : d ∈ s
  · simp [hd, mul_add, AddChar.map_add_eq_mul, mul_comm]
  · simp [hd]

private lemma star_dotProduct_stdAddChar {n : ℕ} [NeZero n] (j k : ZMod n) :
    star (fun x : ZMod n ↦ ZMod.stdAddChar (j * x)) ⬝ᵥ
        (fun x : ZMod n ↦ ZMod.stdAddChar (k * x)) =
      if j = k then (n : ℂ) else 0 := by
  simp only [dotProduct, Pi.star_apply, star_stdAddChar]
  have hterm : ∀ x : ZMod n,
      ZMod.stdAddChar (-(j * x)) * ZMod.stdAddChar (k * x) = ZMod.stdAddChar (x * (k - j)) :=
    fun x ↦ by rw [← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [hterm, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), ZMod.card]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, sub_ne_zero.mpr (Ne.symm hjk)]

private lemma linearIndependent_stdAddChar (n : ℕ) [NeZero n] :
    LinearIndependent ℂ (fun j x : ZMod n ↦ ZMod.stdAddChar (j * x)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hdot := congrArg (fun v : ZMod n → ℂ ↦
    star (fun x : ZMod n ↦ ZMod.stdAddChar (j * x)) ⬝ᵥ v) hc
  simp only [dotProduct_zero, dotProduct_sum, dotProduct_smul, smul_eq_mul,
    star_dotProduct_stdAddChar, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] at hdot
  exact (mul_eq_zero.mp hdot).resolve_right (Nat.cast_ne_zero.mpr (NeZero.ne n))

private noncomputable def stdAddCharBasis (n : ℕ) [NeZero n] :
    Module.Basis (ZMod n) ℂ (ZMod n → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_stdAddChar n)
    (Module.finrank_fintype_fun_eq_card ℂ).symm

/-- **Complex characteristic polynomial** of a loopless symmetric circulant graph on `ZMod n`. -/
theorem charpoly_adjMatrix_circulantGraph_complex {n : ℕ} [NeZero n] {s : Set (ZMod n)}
    (h0 : (0 : ZMod n) ∉ s) (hs_neg : -s = s) [DecidableRel (circulantGraph s).Adj] :
    ((circulantGraph s).adjMatrix ℂ).charpoly =
      ∏ j : ZMod n, (Polynomial.X - Polynomial.C (circulantEigenvalue n s j)) := by
  let B := stdAddCharBasis n
  let T : Module.End ℂ (ZMod n → ℂ) := ((circulantGraph s).adjMatrix ℂ).mulVecLin
  have hB : ∀ j : ZMod n, B j = fun x : ZMod n ↦ ZMod.stdAddChar (j * x) := fun j ↦ by
    simp [B, stdAddCharBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hmat : LinearMap.toMatrix B B T = Matrix.diagonal (circulantEigenvalue n s) := by
    ext i j
    have hTj : T (B j) = circulantEigenvalue n s j • B j := by
      rw [hB j]; exact adjMatrix_circulantGraph_mulVec_stdAddChar h0 hs_neg j
    rw [LinearMap.toMatrix_apply, hTj, map_smul, B.repr_self, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [← Matrix.charpoly_mulVecLin, ← LinearMap.charpoly_toMatrix T B, hmat,
    Matrix.charpoly_diagonal]

/-- **Real characteristic polynomial** of a loopless symmetric circulant graph on `ZMod n`. -/
theorem charpoly_adjMatrix_circulantGraph_real {n : ℕ} [NeZero n] {s : Set (ZMod n)}
    (h0 : (0 : ZMod n) ∉ s) (hs_neg : -s = s) [DecidableRel (circulantGraph s).Adj] :
    ((circulantGraph s).adjMatrix ℝ).charpoly =
      ∏ j : ZMod n, (Polynomial.X - Polynomial.C (circulantEigenvalue n s j).re) := by
  refine Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective ?_
  have hmap : ((circulantGraph s).adjMatrix ℝ).map Complex.ofRealHom =
      (circulantGraph s).adjMatrix ℂ := by
    ext u v; simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp
  rw [← Matrix.charpoly_map, hmap, charpoly_adjMatrix_circulantGraph_complex h0 hs_neg,
    Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  simp [ofReal_re_circulantEigenvalue hs_neg j]

/-- Exact multiset of real adjacency characteristic roots of a loopless symmetric circulant. -/
theorem roots_charpoly_adjMatrix_circulantGraph_real {n : ℕ} [NeZero n] {s : Set (ZMod n)}
    (h0 : (0 : ZMod n) ∉ s) (hs_neg : -s = s) [DecidableRel (circulantGraph s).Adj] :
    ((circulantGraph s).adjMatrix ℝ).charpoly.roots =
      Multiset.map (fun j ↦ (circulantEigenvalue n s j).re) Finset.univ.val := by
  rw [charpoly_adjMatrix_circulantGraph_real h0 hs_neg, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]; simp

/-- Exact set-of-eigenvalues characterization for a loopless symmetric circulant graph. -/
theorem mem_range_adjEigenvalues_circulantGraph_iff {n : ℕ} [NeZero n] {s : Set (ZMod n)}
    (h0 : (0 : ZMod n) ∉ s) (hs_neg : -s = s) [DecidableRel (circulantGraph s).Adj] (θ : ℝ) :
    θ ∈ Set.range (circulantGraph s).adjEigenvalues ↔
      ∃ j : ZMod n, (circulantEigenvalue n s j).re = θ := by
  have hmult : Multiset.map (circulantGraph s).adjEigenvalues Finset.univ.val =
      Multiset.map (fun j ↦ (circulantEigenvalue n s j).re) Finset.univ.val := by
    rw [← roots_charpoly_adjMatrix_real, roots_charpoly_adjMatrix_circulantGraph_real h0 hs_neg]
  have hmem := congrArg (θ ∈ ·) hmult
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Set.mem_range] at hmem ⊢
  exact hmem.to_iff

/-- The largest real adjacency eigenvalue of a loopless symmetric circulant graph equals `#s`. -/
theorem adjEigenvalues_zero_circulantGraph {n : ℕ} [NeZero n] {s : Set (ZMod n)}
    [DecidablePred (· ∈ s)] [DecidableRel (circulantGraph s).Adj]
    (h0 : (0 : ZMod n) ∉ s) (hs_neg : -s = s) :
    (circulantGraph s).adjEigenvalues ⟨0, Fintype.card_pos⟩ =
      ((Finset.univ.filter (· ∈ s)).card : ℝ) := by
  obtain ⟨i, hi⟩ := (mem_range_adjEigenvalues_circulantGraph_iff h0 hs_neg
    ((Finset.univ.filter (· ∈ s)).card : ℝ)).mpr ⟨0, by simp⟩
  have hle : ((Finset.univ.filter (· ∈ s)).card : ℝ) ≤
      (circulantGraph s).adjEigenvalues ⟨0, Fintype.card_pos⟩ :=
    hi ▸ (circulantGraph s).adjEigenvalues_antitone (Fin.zero_le i)
  obtain ⟨j, hj⟩ := (mem_range_adjEigenvalues_circulantGraph_iff h0 hs_neg _).mp
    ⟨⟨0, Fintype.card_pos⟩, rfl⟩
  exact le_antisymm (hj ▸ circulantEigenvalue_re_le_card n s j) hle

/-- Least real adjacency eigenvalue of a loopless symmetric circulant graph on `ZMod n`. -/
theorem adjEigenvalues_last_circulantGraph {n : ℕ} [NeZero n] {s : Set (ZMod n)}
    (h0 : (0 : ZMod n) ∉ s) (hs_neg : -s = s) [DecidableRel (circulantGraph s).Adj] :
    (circulantGraph s).adjEigenvalues
        ⟨Fintype.card (ZMod n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (circulantEigenvalue n s j).re) := by
  let last : Fin (Fintype.card (ZMod n)) :=
    ⟨Fintype.card (ZMod n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hle : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (circulantEigenvalue n s j).re) ≤
      (circulantGraph s).adjEigenvalues last := by
    obtain ⟨j, hj⟩ := (mem_range_adjEigenvalues_circulantGraph_iff h0 hs_neg _).mp ⟨last, rfl⟩
    exact hj ▸ Finset.inf'_le _ (Finset.mem_univ j)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j ↦ (circulantEigenvalue n s j).re)
  obtain ⟨i, hi⟩ := (mem_range_adjEigenvalues_circulantGraph_iff h0 hs_neg _).mpr ⟨j₀, rfl⟩
  have hge : (circulantGraph s).adjEigenvalues last ≤
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (circulantEigenvalue n s j).re) := by
    rw [hj₀, ← hi]; exact (circulantGraph s).adjEigenvalues_antitone (Nat.le_sub_one_of_lt i.isLt)
  exact le_antisymm hge hle

/-! ### 2. Adjacency Integrality and Unit Orbit Characterization -/

/-- A finite simple graph is **adjacency-integral** if every real charpoly root is an integer. -/
def IsAdjIntegral {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  ∀ μ : ℝ, (G.adjMatrix ℝ).charpoly.IsRoot μ → ∃ z : ℤ, (z : ℝ) = μ

/-- Definitional expansion of `SimpleGraph.IsAdjIntegral`. -/
theorem isAdjIntegral_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsAdjIntegral = (let _ := Classical.decEq V; let _ := Classical.decRel G.Adj
      ∀ μ : ℝ, (G.adjMatrix ℝ).charpoly.IsRoot μ → ∃ z : ℤ, (z : ℝ) = μ) := by rfl

/-- Characterization of `SimpleGraph.IsAdjIntegral` with explicit decidability instances. -/
@[simp, grind =] theorem isAdjIntegral_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsAdjIntegral ↔ ∀ μ : ℝ, (G.adjMatrix ℝ).charpoly.IsRoot μ → ∃ z : ℤ, (z : ℝ) = μ := by
  rw [isAdjIntegral_def]; dsimp only
  have hchar : (let _ := Classical.decEq V; let _ := Classical.decRel G.Adj;
      (G.adjMatrix ℝ).charpoly) = (G.adjMatrix ℝ).charpoly := by congr!
  rw [hchar]

/-- `G` is adjacency-integral if and only if every `G.adjEigenvalues i` is an integer. -/
theorem isAdjIntegral_iff_forall_adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsAdjIntegral ↔ ∀ i : Fin (Fintype.card V), ∃ z : ℤ, (z : ℝ) = G.adjEigenvalues i := by
  rw [isAdjIntegral_iff]
  refine ⟨fun h i ↦ h (G.adjEigenvalues i) (eval_charpoly_adjMatrix_adjEigenvalues G i),
    fun h μ hμ ↦ ?_⟩
  have hmem : μ ∈ (G.adjMatrix ℝ).charpoly.roots :=
    (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hμ
  rw [roots_charpoly_adjMatrix_real] at hmem
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hmem; exact h i

/-- Adjacency integrality is invariant under graph isomorphism. -/
theorem Iso.isAdjIntegral_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.IsAdjIntegral ↔ H.IsAdjIntegral := by
  classical
  rw [SimpleGraph.isAdjIntegral_iff, SimpleGraph.isAdjIntegral_iff, e.charpoly_adjMatrix_eq ℝ]

/-- A loopless symmetric circulant is adjacency-integral iff its DFT eigenvalues lie in `ℤ`. -/
theorem isAdjIntegral_circulantGraph_iff_forall_circulantEigenvalue {n : ℕ} [NeZero n]
    {s : Set (ZMod n)} (h0 : (0 : ZMod n) ∉ s) (hs_neg : -s = s) :
    (circulantGraph s).IsAdjIntegral ↔
      ∀ j : ZMod n, ∃ z : ℤ, circulantEigenvalue n s j = (z : ℂ) := by
  classical
  rw [isAdjIntegral_iff_forall_adjEigenvalues]
  refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨i, hi⟩ := (mem_range_adjEigenvalues_circulantGraph_iff h0 hs_neg
      (circulantEigenvalue n s j).re).mpr ⟨j, rfl⟩
    obtain ⟨z, hz⟩ := h i; refine ⟨z, ?_⟩
    rw [← ofReal_re_circulantEigenvalue hs_neg j, ← hi, ← hz, Complex.ofReal_intCast]
  · obtain ⟨j, hj⟩ := (mem_range_adjEigenvalues_circulantGraph_iff h0 hs_neg _).mp ⟨i, rfl⟩
    obtain ⟨z, hz⟩ := h j; refine ⟨z, ?_⟩
    exact (by rw [hz, Complex.intCast_re] : (circulantEigenvalue n s j).re = z).symm.trans hj

end SimpleGraph

namespace ZMod

/-- **Unit-orbit characterization on `ZMod n`**: for `n ≥ 1`, two residues lie in the same
`(ZMod n)ˣ`-orbit under multiplication iff their greatest common divisors with `n` agree. -/
theorem exists_unit_mul_eq_iff_gcd_eq {n : ℕ} [NeZero n] (x y : ZMod n) :
    (∃ u : (ZMod n)ˣ, (u : ZMod n) * x = y) ↔ Nat.gcd x.val n = Nat.gcd y.val n := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [ZMod.val_mul, ← Nat.gcd_rec n (u.val.val * x.val), Nat.gcd_comm n (u.val.val * x.val)]
    exact ((ZMod.val_coe_unit_coprime u).gcd_mul_left_cancel x.val).symm
  · intro hgcd
    set d := Nat.gcd x.val n; set m := n / d
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right x.val (NeZero.pos n)
    have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right x.val n
    have hm_dvd : m ∣ n := Nat.div_dvd_of_dvd hd_dvd_n
    have : NeZero m := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd_dvd_n) hd_pos).ne'⟩
    have hy_cop : (y.val / d).Coprime m := by
      simp only [m, (hgcd : d = Nat.gcd y.val n)]
      exact Nat.coprime_div_gcd_div_gcd (hgcd ▸ hd_pos)
    let ux : (ZMod m)ˣ := ZMod.unitOfCoprime (x.val / d) (Nat.coprime_div_gcd_div_gcd hd_pos)
    let uy : (ZMod m)ˣ := ZMod.unitOfCoprime (y.val / d) hy_cop
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hm_dvd (uy * ux⁻¹); refine ⟨u, ?_⟩
    have hmul_mod : ZMod.castHom hm_dvd (ZMod m) (u : ZMod n) * ((x.val / d : ℕ) : ZMod m) =
        ((y.val / d : ℕ) : ZMod m) := by
      have hu_val : ZMod.castHom hm_dvd (ZMod m) (u : ZMod n) =
          ((uy * ux⁻¹ : (ZMod m)ˣ) : ZMod m) := congrArg Units.val hu
      rw [hu_val]; push_cast
      have hux : (ux : ZMod m) = ((x.val / d : ℕ) : ZMod m) := rfl
      have huy : (uy : ZMod m) = ((y.val / d : ℕ) : ZMod m) := rfl
      rw [← hux, ← huy, mul_assoc, Units.inv_mul, mul_one]
    have hcongr_m : ((u.val.val * (x.val / d) : ℕ) : ZMod m) = ((y.val / d : ℕ) : ZMod m) := by
      simpa [ZMod.castHom_apply, ZMod.natCast_val, map_natCast, ZMod.natCast_zmod_val] using
        hmul_mod
    have hdvd_m : (m : ℤ) ∣ ((u.val.val * (x.val / d) : ℕ) : ℤ) - ((y.val / d : ℕ) : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        hcongr_m, sub_self]
    have hdvd_n : (n : ℤ) ∣ (y.val : ℤ) - (u.val.val * x.val : ℤ) := by
      obtain ⟨k, hk⟩ := hdvd_m; refine ⟨-k, ?_⟩
      have hx_eq : (x.val : ℤ) = (d : ℤ) * ((x.val / d : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left x.val n)).symm
      have hy_eq : (y.val : ℤ) = (d : ℤ) * ((y.val / d : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left y.val n)).symm
      have hn_eq : (n : ℤ) = (d : ℤ) * (m : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd_dvd_n).symm
      have hk' : (u.val.val : ℤ) * ((x.val / d : ℕ) : ℤ) - ((y.val / d : ℕ) : ℤ) = (m : ℤ) * k :=
        by simpa [Nat.cast_mul] using hk
      calc (y.val : ℤ) - (u.val.val * x.val : ℤ)
          = -((d : ℤ) * ((u.val.val : ℤ) * ((x.val / d : ℕ) : ℤ) - ((y.val / d : ℕ) : ℤ))) := by
            rw [hx_eq, hy_eq]; ring
        _ = -((d : ℤ) * ((m : ℤ) * k)) := by rw [hk']
        _ = (n : ℤ) * (-k) := by rw [hn_eq]; ring
    simpa [ZMod.natCast_zmod_val] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mpr hdvd_n

end ZMod

namespace SimpleGraph

private lemma isPrimitiveRoot_stdAddChar_one (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod n)) n := by
  have hpow : ∀ r : ℕ, (ZMod.stdAddChar (1 : ZMod n)) ^ r = 1 ↔ n ∣ r := fun r ↦ by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
      ← (ZMod.stdAddChar (N := n)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff,
      ZMod.natCast_eq_zero_iff]
  rw [IsPrimitiveRoot.iff_def]
  exact ⟨(hpow n).mpr dvd_rfl, fun r hr ↦ (hpow r).mp hr⟩

/-- **Wasin So's unit-invariance lemma**: an adjacency-integral loopless symmetric circulant jump
set `s` on `ZMod n` is closed under multiplication by `(ZMod n)ˣ`. -/
theorem circulantGraph_unitInvariant_of_isAdjIntegral {n : ℕ} [NeZero n] {s : Set (ZMod n)}
    (h0 : (0 : ZMod n) ∉ s) (hs_neg : -s = s) (hint : (circulantGraph s).IsAdjIntegral) :
    ∀ u : (ZMod n)ˣ, ∀ x ∈ s, (u : ZMod n) * x ∈ s := by
  classical
  choose z hz using
    (isAdjIntegral_circulantGraph_iff_forall_circulantEigenvalue h0 hs_neg).mp hint
  let f : ZMod n → ℂ := s.indicator (fun _ ↦ (1 : ℂ))
  have hf_dft : ZMod.dft f = fun j ↦ (z j : ℂ) := by
    ext j; rw [← circulantEigenvalue_eq_dft_of_neg_eq hs_neg j, hz j]
  have hf_inv : ∀ y : ZMod n, ∑ j : ZMod n, ZMod.stdAddChar (-(j * y)) * (z j : ℂ) =
      (n : ℂ) * f y := fun y ↦ by
    have hdft := congrFun (ZMod.dft_dft f) y; rw [hf_dft] at hdft
    have hfy : f (-y) = f y := by
      have hmem : -y ∈ s ↔ y ∈ s := by
        simpa [Set.mem_neg] using congrArg (fun t : Set (ZMod n) ↦ y ∈ t) hs_neg
      simp [f, Set.indicator_apply, hmem]
    simpa [ZMod.dft_apply, smul_eq_mul, hfy] using hdft
  let ζ : ℂ := ZMod.stdAddChar (1 : ZMod n)
  have hζ : IsPrimitiveRoot ζ n := isPrimitiveRoot_stdAddChar_one n
  intro u x hx
  let P : ℚ[X] :=
    ∑ j : ZMod n, Polynomial.C (z j : ℚ) * Polynomial.X ^ (-j * x).val - Polynomial.C (n : ℚ)
  have hζ_pow : ∀ j : ZMod n, ζ ^ (-j * x).val = ZMod.stdAddChar (-(j * x)) := fun j ↦ by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, neg_mul]
  have hP_root : Polynomial.aeval ζ P = 0 := by
    simp only [P, map_sub, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      eq_ratCast, Rat.cast_intCast, Rat.cast_natCast, hζ_pow]
    have hfx : f x = 1 := Set.indicator_of_mem hx _
    have hsum := hf_inv x; rw [hfx, mul_one] at hsum
    have hcomm : ∑ j : ZMod n, (z j : ℂ) * ZMod.stdAddChar (-(j * x)) =
        ∑ j : ZMod n, ZMod.stdAddChar (-(j * x)) * (z j : ℂ) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm, hsum, sub_self]
  have hdvd : Polynomial.cyclotomic n ℚ ∣ P := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat hζ (NeZero.pos n)]; exact minpoly.dvd ℚ ζ hP_root
  let η : ℂ := ζ ^ (u : ZMod n).val
  have hη : IsPrimitiveRoot η n := hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  have hcyc_η : Polynomial.aeval η (Polynomial.cyclotomic n ℚ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hη.isRoot_cyclotomic (NeZero.pos n)
  obtain ⟨Q, hQ⟩ := hdvd
  have hP_η : Polynomial.aeval η P = 0 := by rw [hQ, map_mul, hcyc_η, zero_mul]
  have hη_pow : ∀ j : ZMod n,
      η ^ (-j * x).val = ZMod.stdAddChar (-(j * ((u : ZMod n) * x))) := fun j ↦ by
    rw [← pow_mul, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; congr 1; ring
  simp only [P, map_sub, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    eq_ratCast, Rat.cast_intCast, Rat.cast_natCast, hη_pow] at hP_η
  have hcomm_u : ∑ j : ZMod n, (z j : ℂ) * ZMod.stdAddChar (-(j * ((u : ZMod n) * x))) =
      ∑ j : ZMod n, ZMod.stdAddChar (-(j * ((u : ZMod n) * x))) * (z j : ℂ) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm_u, hf_inv ((u : ZMod n) * x), sub_eq_zero] at hP_η
  have hfu : f ((u : ZMod n) * x) = 1 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)) (hP_η.trans (mul_one (n : ℂ)).symm)
  by_contra hnot; simp [f, Set.indicator_of_notMem hnot] at hfu

/-! ### 3. Integral Circulant Ramanujan-Sum Spectra and Wasin So's Theorem -/

private lemma gcd_neg_val_eq {n : ℕ} [NeZero n] (z : ZMod n) :
    Nat.gcd (-z).val n = Nat.gcd z.val n := by
  rw [ZMod.neg_val]; split_ifs with hz
  · subst hz; simp
  · have hle : z.val ≤ n := (ZMod.val_lt z).le
    have hsub := Nat.gcd_sub_self_right (m := n - z.val) (n := n) (Nat.sub_le n z.val)
    rw [Nat.sub_sub_self hle] at hsub
    rw [← hsub, Nat.gcd_sub_self_left hle, Nat.gcd_comm]

private lemma icg_div_neZero {n : ℕ} [NeZero n] {D : Finset ℕ}
    (hD : ∀ d ∈ D, d ∣ n ∧ d < n) (d : D) : NeZero (n / d.val) :=
  ⟨(Nat.div_pos (hD d.val d.property).2.le (Nat.pos_of_dvd_of_pos (hD d.val d.property).1
      (NeZero.pos n))).ne'⟩

private lemma icg_map_val_and_gcd {n : ℕ} [NeZero n] {d : ℕ} (hd_dvd : d ∣ n)
    [NeZero (n / d)] (u : (ZMod (n / d))ˣ) :
    ((d * u.val.val : ℕ) : ZMod n).val = d * u.val.val ∧
      Nat.gcd ((d * u.val.val : ℕ) : ZMod n).val n = d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (NeZero.pos n)
  have hlt : d * u.val.val < n :=
    (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt u.val) hd_pos).trans_eq (Nat.mul_div_cancel' hd_dvd)
  have hval : ((d * u.val.val : ℕ) : ZMod n).val = d * u.val.val := ZMod.val_natCast_of_lt hlt
  refine ⟨hval, ?_⟩; rw [hval]
  conv_rhs => rw [← mul_one d]
  conv_lhs => rhs; rw [← Nat.mul_div_cancel' hd_dvd]
  rw [Nat.gcd_mul_left, (ZMod.val_coe_unit_coprime u).gcd_eq_one]

private noncomputable def icgUnitsEquiv {n : ℕ} [NeZero n] (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∣ n ∧ d < n) (hne : ∀ d : D, NeZero (n / d.val)) :
    (Σ d : D, (ZMod (n / d.val))ˣ) ≃ {z : ZMod n // Nat.gcd z.val n ∈ D} :=
  let toFun : (Σ d : D, (ZMod (n / d.val))ˣ) → {z : ZMod n // Nat.gcd z.val n ∈ D} := fun ⟨d, u⟩ ↦
    let _ := hne d
    ⟨((d.val * u.val.val : ℕ) : ZMod n), (icg_map_val_and_gcd
        (hD d.val d.property).1 u).2.symm ▸ d.property⟩
  Equiv.ofBijective toFun
    ⟨by
      rintro ⟨⟨d₁, hd₁⟩, u₁⟩ ⟨⟨d₂, hd₂⟩, u₂⟩ heq
      let _ := hne ⟨d₁, hd₁⟩; let _ := hne ⟨d₂, hd₂⟩
      have hval_eq := congrArg (fun p : {z : ZMod n // Nat.gcd z.val n ∈ D} ↦ p.val.val) heq
      dsimp only [toFun] at hval_eq
      have h1 := icg_map_val_and_gcd (hD d₁ hd₁).1 u₁
      have h2 := icg_map_val_and_gcd (hD d₂ hd₂).1 u₂
      rw [h1.1, h2.1] at hval_eq
      have hd_eq : d₁ = d₂ := by
        have hg := congrArg (Nat.gcd · n) hval_eq; rwa [← h1.1, h1.2, ← h2.1, h2.2] at hg
      subst hd_eq
      have hd_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos (hD d₁ hd₁).1 (NeZero.pos n)
      congr 1; exact Units.ext (ZMod.val_injective (n / d₁)
        (Nat.eq_of_mul_eq_mul_left hd_pos hval_eq)),
    fun ⟨z, hz⟩ ↦ by
      set d := Nat.gcd z.val n; let _ := hne ⟨d, hz⟩
      have hd_dvd_z : d ∣ z.val := Nat.gcd_dvd_left z.val n
      have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right z.val n
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right z.val (NeZero.pos n)
      let u := ZMod.unitOfCoprime (z.val / d) (Nat.coprime_div_gcd_div_gcd hd_pos)
      refine ⟨⟨⟨d, hz⟩, u⟩, Subtype.ext ?_⟩
      have hdiv_lt : z.val / d < n / d := by
        rw [Nat.div_lt_iff_lt_mul hd_pos, Nat.div_mul_cancel hd_dvd_n]; exact ZMod.val_lt z
      have hu_val : u.val.val = z.val / d := by
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hdiv_lt]
      change ((d * u.val.val : ℕ) : ZMod n) = z
      rw [hu_val, Nat.mul_div_cancel' hd_dvd_z, ZMod.natCast_zmod_val]⟩

/-- **Ramanujan-sum eigenvalue formula for `ICG_n(D)`**: for proper divisors `D`, the `j`-th
circulant eigenvalue of `icgGraph n D` equals `∑ d ∈ D, c_{n / d}(j)`. -/
theorem circulantEigenvalue_icgGraph {n : ℕ} [NeZero n] (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∣ n ∧ d < n) (j : ZMod n) :
    circulantEigenvalue n {z : ZMod n | Nat.gcd z.val n ∈ D} j =
      let _ : ∀ d : D, NeZero (n / d.val) := fun d ↦
        ⟨(Nat.div_pos (hD d.val d.property).2.le
          (Nat.pos_of_dvd_of_pos (hD d.val d.property).1 (NeZero.pos n))).ne'⟩
      ∑ d ∈ D.attach, ZMod.ramanujanSum (n / d.val) (j.val : ZMod (n / d.val)) := by
  classical
  let hne := icg_div_neZero hD; let _ := hne
  rw [circulantEigenvalue_eq_sum_filter, ← Finset.sum_coe_sort]
  have hsub : (∑ z : Finset.univ.filter (· ∈ ({z : ZMod n | Nat.gcd z.val n ∈ D} : Set (ZMod n))),
      ZMod.stdAddChar (j * z.val)) =
      ∑ z : {z : ZMod n // Nat.gcd z.val n ∈ D}, ZMod.stdAddChar (j * z.val) :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight fun z ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]) _ _ fun _ ↦ rfl
  dsimp only; rw [hsub, ← Fintype.sum_equiv (icgUnitsEquiv D hD hne) _ _ (fun _ ↦ rfl),
    Fintype.sum_sigma]
  change (∑ d ∈ (Finset.univ : Finset D),
      ∑ u : (ZMod (n / d.val))ˣ, ZMod.stdAddChar (j * ((d.val * u.val.val : ℕ) : ZMod n))) = _
  rw [Finset.univ_eq_attach]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [ZMod.ramanujanSum_eq_sum_units]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hd_pos : 0 < d.val := Nat.pos_of_dvd_of_pos (hD d.val d.property).1 (NeZero.pos n)
  have hm_ne : ((n / d.val : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (n / d.val))
  have hd_ne : (d.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hlhs : j * ((d.val * u.val.val : ℕ) : ZMod n) =
      (((j.val * d.val * u.val.val : ℕ) : ℤ) : ZMod n) := by
    push_cast; rw [ZMod.natCast_zmod_val]; ring
  have hrhs : (j.val : ZMod (n / d.val)) * (u : ZMod (n / d.val)) =
      (((j.val * u.val.val : ℕ) : ℤ) : ZMod (n / d.val)) := by push_cast; rw [ZMod.natCast_zmod_val]
  rw [hlhs, hrhs, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]; congr 1
  have hn_c : (n : ℂ) = ((n / d.val : ℕ) : ℂ) * (d.val : ℂ) := by
    exact_mod_cast (Nat.div_mul_cancel (hD d.val d.property).1).symm
  rw [hn_c]; push_cast; field_simp

/-- **Integer Ramanujan-sum eigenvalue formula for `ICG_n(D)`**. -/
theorem circulantEigenvalue_icgGraph_eq_intRamanujanSum {n : ℕ} [NeZero n] (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∣ n ∧ d < n) (j : ZMod n) :
    circulantEigenvalue n {z : ZMod n | Nat.gcd z.val n ∈ D} j =
      ((∑ d ∈ D, ZMod.intRamanujanSum (n / d) j.val : ℤ) : ℂ) := by
  let _ := icg_div_neZero hD
  rw [circulantEigenvalue_icgGraph D hD j, Int.cast_sum, ← Finset.sum_attach (s := D)]
  exact Finset.sum_congr rfl fun _ _ ↦ ZMod.ramanujanSum_natCast_eq_intRamanujanSum _ j.val

private lemma icg_jumpSet_zero_notMem {n : ℕ} (D : Finset ℕ) (hD : ∀ d ∈ D, d ∣ n ∧ d < n) :
    (0 : ZMod n) ∉ ({z : ZMod n | Nat.gcd z.val n ∈ D} : Set (ZMod n)) := by
  simp only [Set.mem_ofPred_eq, ZMod.val_zero, Nat.gcd_zero_left]
  exact fun hmem ↦ (hD n hmem).2.ne rfl

private lemma icg_jumpSet_neg {n : ℕ} [NeZero n] (D : Set ℕ) :
    -({z : ZMod n | Nat.gcd z.val n ∈ D} : Set (ZMod n)) =
      {z : ZMod n | Nat.gcd z.val n ∈ D} := by
  ext z; simp only [Set.mem_neg, Set.mem_ofPred_eq, gcd_neg_val_eq]

private lemma isRegularOfDegree_congr {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [hG : DecidableRel G.Adj] [hH : DecidableRel H.Adj] (h : G = H) {d : ℕ} :
    G.IsRegularOfDegree d ↔ H.IsRegularOfDegree d := by subst h; rw [Subsingleton.elim hG hH]

/-- Every integral circulant gcd-graph `icgGraph n (D : Set ℕ)` (`hD : ∀ d ∈ D, d ∣ n ∧ d < n`)
is regular of degree `∑ d ∈ D, (n / d).totient`. -/
theorem isRegularOfDegree_icgGraph {n : ℕ} [NeZero n] (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∣ n ∧ d < n) :
    (icgGraph n (D : Set ℕ)).IsRegularOfDegree (∑ d ∈ D, (n / d).totient) := by
  let hne := icg_div_neZero hD; let _ := hne
  let s : Set (ZMod n) := {z : ZMod n | Nat.gcd z.val n ∈ D}
  have hcard : (Finset.univ.filter (· ∈ s)).card = ∑ d ∈ D, (n / d).totient := by
    rw [← Fintype.card_coe, Fintype.card_congr
        (Equiv.subtypeEquivRight (q := fun z : ZMod n ↦ Nat.gcd z.val n ∈ D) fun z ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, Set.mem_ofPred_eq]),
      ← Fintype.card_congr (icgUnitsEquiv D hD hne), Fintype.card_sigma, ← Finset.sum_coe_sort D]
    exact Fintype.sum_equiv (Equiv.refl D) _ _ fun d ↦ ZMod.card_units_eq_totient (n / d.val)
  rw [← hcard]
  exact (isRegularOfDegree_congr (icgGraph_eq_circulantGraph n (D : Set ℕ))).mpr
    (isRegularOfDegree_circulantGraph_of_symm s (icg_jumpSet_zero_notMem D hD)
      (icg_jumpSet_neg (D : Set ℕ)))

private lemma adjEigenvalues_congr {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [hG : DecidableRel G.Adj] [hH : DecidableRel H.Adj] (h : G = H) :
    G.adjEigenvalues = H.adjEigenvalues := by subst h; rw [Subsingleton.elim hG hH]

/-- Exact characterization of the real adjacency eigenvalues of `icgGraph n (D : Set ℕ)` as sums
of integer Ramanujan sums `∑ d ∈ D, ZMod.intRamanujanSum (n / d) j.val`. -/
theorem mem_range_adjEigenvalues_icgGraph_iff {n : ℕ} [NeZero n] (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∣ n ∧ d < n) (θ : ℝ) :
    θ ∈ Set.range (icgGraph n (D : Set ℕ)).adjEigenvalues ↔
      ∃ j : ZMod n, ((∑ d ∈ D, ZMod.intRamanujanSum (n / d) j.val : ℤ) : ℝ) = θ := by
  classical
  let s : Set (ZMod n) := {z : ZMod n | Nat.gcd z.val n ∈ (D : Set ℕ)}
  rw [adjEigenvalues_congr (icgGraph_eq_circulantGraph n (D : Set ℕ))]
  change θ ∈ Set.range (circulantGraph s).adjEigenvalues ↔ _
  rw [mem_range_adjEigenvalues_circulantGraph_iff (s := s) (icg_jumpSet_zero_notMem D hD)
    (icg_jumpSet_neg (D : Set ℕ))]
  refine exists_congr fun j ↦ ?_
  have hcast : ({z : ZMod n | Nat.gcd z.val n ∈ (D : Set ℕ)} : Set (ZMod n)) =
      {z : ZMod n | Nat.gcd z.val n ∈ D} := rfl
  simp only [s, hcast, circulantEigenvalue_icgGraph_eq_intRamanujanSum D hD j, Complex.intCast_re]

/-- Every integral circulant gcd-graph `icgGraph n (D : Set ℕ)` (`hD : ∀ d ∈ D, d ∣ n ∧ d < n`)
is adjacency-integral. -/
theorem icgGraph_isAdjIntegral {n : ℕ} [NeZero n] (D : Finset ℕ) (hD : ∀ d ∈ D, d ∣ n ∧ d < n) :
    (icgGraph n (D : Set ℕ)).IsAdjIntegral := by
  classical
  rw [isAdjIntegral_iff_forall_adjEigenvalues]; intro i
  obtain ⟨j, hj⟩ := (mem_range_adjEigenvalues_icgGraph_iff D hD _).mp ⟨i, rfl⟩
  exact ⟨∑ d ∈ D, ZMod.intRamanujanSum (n / d) j.val, hj⟩

/-- For every `n ≥ 1` and `D : Set ℕ`, `icgGraph n D` is adjacency-integral. -/
theorem icgGraph_set_isAdjIntegral {n : ℕ} [NeZero n] (D : Set ℕ) :
    (icgGraph n D).IsAdjIntegral := by
  classical
  let Dfin : Finset ℕ := n.divisors.filter (fun d ↦ d < n ∧ d ∈ D)
  have hDfin : ∀ d ∈ Dfin, d ∣ n ∧ d < n := fun d hd ↦ by
    simp only [Dfin, Finset.mem_filter, Nat.mem_divisors] at hd; exact ⟨hd.1.1, hd.2.1⟩
  have heq : icgGraph n D = icgGraph n (Dfin : Set ℕ) := by
    ext x y; simp only [icgGraph_adj, Finset.mem_coe, Dfin, Finset.mem_filter, Nat.mem_divisors,
      ne_eq, NeZero.ne n, not_false_eq_true, and_true]
    refine and_congr_right fun hne ↦ ?_
    have hval_pos : 0 < (x - y).val :=
      Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp (sub_ne_zero.mpr hne))
    have hgcd_lt : Nat.gcd (x - y).val n < n :=
      (Nat.le_of_dvd hval_pos (Nat.gcd_dvd_left _ _)).trans_lt (ZMod.val_lt _)
    exact ⟨fun h ↦ ⟨Nat.gcd_dvd_right _ _, hgcd_lt, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  rw [heq]; exact icgGraph_isAdjIntegral Dfin hDfin

private lemma eq_icgGraph_of_unitInvariant {n : ℕ} [NeZero n] {s : Set (ZMod n)}
    (hinv : ∀ u : (ZMod n)ˣ, ∀ x ∈ s, (u : ZMod n) * x ∈ s) :
    circulantGraph s = icgGraph n ((fun x : ZMod n ↦ Nat.gcd x.val n) '' s) := by
  rw [icgGraph_eq_circulantGraph]; congr 1; ext z
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨x, hx, hgcd⟩ ↦ ?_⟩
  obtain ⟨u, rfl⟩ := (ZMod.exists_unit_mul_eq_iff_gcd_eq x z).mpr hgcd
  exact hinv u x hx

/-- **Wasin So's Theorem (unit-invariance equivalence)**: a loopless symmetric circulant graph on
`ZMod n` is adjacency-integral iff `s` is closed under multiplication by `(ZMod n)ˣ`. -/
theorem isAdjIntegral_circulantGraph_iff_unitInvariant {n : ℕ} [NeZero n] {s : Set (ZMod n)}
    (h0 : (0 : ZMod n) ∉ s) (hs_neg : -s = s) :
    (circulantGraph s).IsAdjIntegral ↔
      ∀ u : (ZMod n)ˣ, ∀ x ∈ s, (u : ZMod n) * x ∈ s := by
  refine ⟨circulantGraph_unitInvariant_of_isAdjIntegral h0 hs_neg, fun hinv ↦ ?_⟩
  rw [eq_icgGraph_of_unitInvariant hinv]; exact icgGraph_set_isAdjIntegral _

/-- **Wasin So's Theorem (ICG characterization)**: a loopless symmetric circulant on `ZMod n` is
adjacency-integral iff it equals `icgGraph n D` for some proper divisor set `D : Set ℕ`. -/
theorem isAdjIntegral_circulantGraph_iff {n : ℕ} [NeZero n] {s : Set (ZMod n)}
    (h0 : (0 : ZMod n) ∉ s) (hs_neg : -s = s) :
    (circulantGraph s).IsAdjIntegral ↔
      ∃ D : Set ℕ, (∀ d ∈ D, d ∣ n ∧ d < n) ∧ circulantGraph s = icgGraph n D := by
  constructor
  · intro hint
    have hinv := circulantGraph_unitInvariant_of_isAdjIntegral h0 hs_neg hint
    refine ⟨(fun x : ZMod n ↦ Nat.gcd x.val n) '' s, ?_, eq_icgGraph_of_unitInvariant hinv⟩
    rintro d ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := fun hx0 ↦ h0 (hx0 ▸ hx)
    have hval_pos : 0 < x.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero x).mp hx0)
    exact ⟨Nat.gcd_dvd_right x.val n,
      (Nat.le_of_dvd hval_pos (Nat.gcd_dvd_left x.val n)).trans_lt (ZMod.val_lt x)⟩
  · rintro ⟨D, _, heq⟩; rw [heq]; exact icgGraph_set_isAdjIntegral D

/-! ### 4. Concrete Integral and Non-Integral Witnesses -/

/-- **Positive integral witness**: the triangle `cycleGraph 3` is adjacency-integral. -/
theorem isAdjIntegral_cycleGraph_three : (cycleGraph 3).IsAdjIntegral := by
  let e : cycleGraph 3 ≃g icgGraph 3 ({1} : Set ℕ) :=
    { toEquiv := (ZMod.finEquiv 3).toEquiv
      map_rel_iff' := fun {x y} ↦ by
        simp only [icgGraph_adj, cycleGraph_adj, Set.mem_singleton_iff]
        fin_cases x <;> fin_cases y <;> decide }
  exact e.isAdjIntegral_iff.mpr (icgGraph_set_isAdjIntegral ({1} : Set ℕ))

/-- **Negative non-integral witness**: the five-cycle `cycleGraph 5` is not adjacency-integral,
proved directly via Wasin So's unit-invariance theorem since `2 * 1 = 2 ∉ {1, -1}` in `ZMod 5`. -/
theorem not_isAdjIntegral_cycleGraph_five : ¬ (cycleGraph 5).IsAdjIntegral := by
  let e : cycleGraph 5 ≃g circulantGraph ({1, -1} : Set (ZMod 5)) :=
    { toEquiv := (ZMod.finEquiv 5).toEquiv
      map_rel_iff' := fun {x y} ↦ by
        simp only [circulantGraph_adj, cycleGraph_adj, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        fin_cases x <;> fin_cases y <;> decide }
  rw [e.isAdjIntegral_iff]; intro hint
  have h0 : (0 : ZMod 5) ∉ ({1, -1} : Set (ZMod 5)) := by decide
  have hs_neg : -({1, -1} : Set (ZMod 5)) = {1, -1} := by
    rw [Set.neg_insert, Set.neg_singleton, neg_neg, Set.pair_comm]
  let u : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hmem := circulantGraph_unitInvariant_of_isAdjIntegral h0 hs_neg hint u 1 (by simp)
  have hu1 : (u : ZMod 5) * 1 = 2 := by simp [u]
  rw [hu1] at hmem; exact absurd hmem (by decide)

end SimpleGraph

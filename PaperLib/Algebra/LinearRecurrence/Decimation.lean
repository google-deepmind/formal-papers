module

public import PaperLib.Algebra.LinearRecurrence.Basic
public import PaperLib.Algebra.LinearRecurrence.Companion
public import TauCeti.Algebra.LinearRecurrence.Nondegenerate

import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Arithmetic Subsequences and Reduction to Nondegenerate Recurrences

This module constructs the $k$-fold decimated recurrence $E^{(k)}$ associated to a linear
recurrence $E$ over a commutative ring and proves the Lech–Mahler–Evertse reduction of arbitrary
linear recurrences over fields to nondegenerate recurrences along arithmetic progressions.

Given $E$ of order $d$ over a commutative ring $R$ and $k \in \mathbb{N}$, `E.decimate k` has
order $d$ and characteristic polynomial `(E.tupleSucc ^ k).charpoly`. Every solution $u$ of $E$
satisfies `E.decimate k` along every arithmetic progression $n \mapsto u(k n + r)$. Over a field
$K$, decimation raises every characteristic root in `AlgebraicClosure K` to its $k$-th power,
preserves nondegeneracy for $k > 0$, and allows choosing a positive modulus $M$ (after shifting
past the multiplicity of $0$ as a characteristic root) so that all shifted residue-class
subsequences satisfy a single nondegenerate recurrence.

## Main declarations

* `LinearRecurrence.decimate`: the $k$-fold decimated linear recurrence of order `E.order` with
  characteristic polynomial `(E.tupleSucc ^ k).charpoly`.
* `LinearRecurrence.decimate_order`, `LinearRecurrence.decimate_coeffs`,
  `LinearRecurrence.charPoly_decimate`, `LinearRecurrence.decimate_one`: structural and
  characteristic-polynomial simp lemmas for `LinearRecurrence.decimate`.
* `LinearRecurrence.IsSolution.decimate`, `LinearRecurrence.decimate_mem_solSpace`,
  `LinearRecurrence.IsCFinite.decimate`: closure of recurrence solutions and C-finite sequences
  under arithmetic progressions $n \mapsto u(k n + r)$.
* `LinearRecurrence.map_charPoly_decimate_eq_prod`, `LinearRecurrence.rootSet_charPoly_decimate`:
  factorization and root set of `(E.decimate k).charPoly` over `AlgebraicClosure K`.
* `LinearRecurrence.IsNondegenerate.decimate`: decimation by a positive step $k > 0$ preserves
  nondegeneracy.
* `LinearRecurrence.exists_pos_decimate_isNondegenerate`,
  `LinearRecurrence.exists_pos_shift_decimate_isNondegenerate`: Lech–Mahler–Evertse reduction to
  nondegenerate recurrences along arithmetic progressions.
* `LinearRecurrence.exists_not_isNondegenerate_and_decimate_isNondegenerate_rat`,
  `LinearRecurrence.exists_not_decimate_isNondegenerate_rat`: concrete witnesses over `ℚ`.

## Source correspondence

* `def:decimated-recurrence`: `LinearRecurrence.decimate`, `LinearRecurrence.decimate_order`,
  `LinearRecurrence.charPoly_decimate`
* `thm:decimation-is-solution`: `LinearRecurrence.IsSolution.decimate`
* `thm:decimation-roots`: `LinearRecurrence.rootSet_charPoly_decimate`,
  `LinearRecurrence.map_charPoly_decimate_eq_prod`, `LinearRecurrence.IsNondegenerate.decimate`
* `thm:nondegenerate-reduction`: `LinearRecurrence.exists_pos_decimate_isNondegenerate`,
  `LinearRecurrence.exists_pos_shift_decimate_isNondegenerate`
-/

public section

open Finset Polynomial

namespace LinearRecurrence

section CommRing

variable {R : Type*} [CommRing R]

/-- The $k$-fold decimated linear recurrence $E^{(k)}$ of order `E.order`, whose coefficients are
the negated low-degree coefficients of `(E.tupleSucc ^ k).charpoly`. -/
noncomputable def decimate (E : LinearRecurrence R) (k : ℕ) : LinearRecurrence R :=
  ⟨E.order, fun i ↦ -(E.tupleSucc ^ k).charpoly.coeff i⟩

/-- Defining constructor formula for `LinearRecurrence.decimate`. -/
theorem decimate_def (E : LinearRecurrence R) (k : ℕ) :
    E.decimate k = ⟨E.order, fun i ↦ -(E.tupleSucc ^ k).charpoly.coeff i⟩ := by
  rfl

/-- Decimating a linear recurrence preserves its order over every commutative ring. -/
@[simp, grind =]
theorem decimate_order (E : LinearRecurrence R) (k : ℕ) :
    (E.decimate k).order = E.order := by
  rfl

/-- The $i$-th recurrence coefficient of `E.decimate k` is `-(E.tupleSucc ^ k).charpoly.coeff i`. -/
@[simp, grind =]
theorem decimate_coeffs (E : LinearRecurrence R) (k : ℕ) (i : Fin (E.decimate k).order) :
    (E.decimate k).coeffs i = -(E.tupleSucc ^ k).charpoly.coeff i := by
  rfl

/-- The characteristic polynomial of `E.decimate k` equals `(E.tupleSucc ^ k).charpoly` over every
commutative ring. -/
@[simp]
theorem charPoly_decimate (E : LinearRecurrence R) (k : ℕ) :
    (E.decimate k).charPoly = (E.tupleSucc ^ k).charpoly := by
  nontriviality R
  set P := (E.tupleSucc ^ k).charpoly
  have hd₁ : (E.decimate k).charPoly.natDegree = E.order := by
    rw [natDegree_eq_of_degree_eq_some (E.decimate k).charPoly_degree_eq_order, decimate_order]
  have hd₂ : P.natDegree = E.order := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
  ext m
  rcases lt_trichotomy m E.order with hm | rfl | hm
  · have hm' : m < (E.decimate k).order := (E.decimate_order k).symm ▸ hm
    rw [charPoly_coeff_of_lt hm', decimate_coeffs, neg_neg]
  · have hm₁ : (E.decimate k).charPoly.coeff (E.decimate k).charPoly.natDegree = 1 :=
      (E.decimate k).charPoly_monic.coeff_natDegree
    have hm₂ : P.coeff P.natDegree = 1 :=
      (LinearMap.charpoly_monic (E.tupleSucc ^ k)).coeff_natDegree
    rw [hd₁] at hm₁
    rw [hd₂] at hm₂
    rw [hm₁, hm₂]
  · rw [coeff_eq_zero_of_natDegree_lt (hd₁ ▸ hm), coeff_eq_zero_of_natDegree_lt (hd₂ ▸ hm)]

/-- Decimating a linear recurrence by step `1` recovers the original recurrence. -/
@[simp]
theorem decimate_one (E : LinearRecurrence R) : E.decimate 1 = E := by
  rcases E with ⟨d, c⟩
  rw [decimate_def]
  congr
  funext i
  rw [pow_one, charpoly_tupleSucc, charPoly_coeff_of_lt i.isLt, neg_neg]

/-- If `u` solves `E`, then for every step `k` and offset `r`, the arithmetic subsequence
`n ↦ u (k * n + r)` solves `E.decimate k`. -/
theorem IsSolution.decimate {E : LinearRecurrence R} {u : ℕ → R} (hu : E.IsSolution u)
    (k r : ℕ) : (E.decimate k).IsSolution (fun n ↦ u (k * n + r)) := by
  suffices h0 : ∀ {v : ℕ → R}, E.IsSolution v → (E.decimate k).IsSolution (fun n ↦ v (k * n)) from
    h0 (hu.shift r)
  intro v hv n
  nontriviality R
  change v (k * (n + E.order)) =
    ∑ i : Fin E.order, -(E.tupleSucc ^ k).charpoly.coeff i * v (k * (n + i))
  rcases Nat.eq_zero_or_pos E.order with hord | hpos
  · have hv_zero (m : ℕ) : v m = 0 := by
      have hm := hv m
      conv_lhs at hm => rw [hord, add_zero]
      rw [hm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact False.elim (Nat.not_lt_zero i.val (hord ▸ i.isLt))
    rw [hv_zero]
    exact (Finset.sum_eq_zero fun i _ ↦ by rw [hv_zero, mul_zero]).symm
  · set P := (E.tupleSucc ^ k).charpoly
    have hd : P.natDegree = E.order := by
      rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
    have hP_eq : P = monomial E.order 1 + ∑ i : Fin E.order, monomial (i : ℕ) (P.coeff i) := by
      ext m
      rw [coeff_add, finsetSum_coeff]
      rcases lt_trichotomy m E.order with hm | rfl | hm
      · rw [coeff_monomial_apply, ite_eq_right hm.ne, zero_add, Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro i _ hne
          rw [coeff_monomial_apply, ite_eq_right (fun hval ↦ hne (Fin.ext hval.symm))]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      · have hmon : P.coeff P.natDegree = 1 :=
          (LinearMap.charpoly_monic (E.tupleSucc ^ k)).coeff_natDegree
        rw [hd] at hmon
        rw [hmon, coeff_monomial_same, Finset.sum_eq_zero, add_zero]
        intro i _
        rw [coeff_monomial_apply, ite_eq_right i.isLt.ne']
      · rw [coeff_eq_zero_of_natDegree_lt (hd ▸ hm), coeff_monomial_apply, ite_eq_right hm.ne',
          zero_add, eq_comm]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [coeff_monomial_apply, ite_eq_right (i.isLt.trans hm).ne']
    let x : Fin E.order → R := ((E.tupleSucc ^ k) ^ n) (fun j ↦ v j)
    have hx_pow (m : ℕ) : (((E.tupleSucc ^ k) ^ m) x) ⟨0, hpos⟩ = v (k * (n + m)) := by
      have hmul : ((E.tupleSucc ^ k) ^ m) x =
          (E.tupleSucc ^ (k * (n + m))) (fun j ↦ v j) := by
        dsimp only [x]
        rw [← mul_apply_eq_comp, ← pow_add, add_comm m n, ← pow_mul]
      rw [hmul, hv.tupleSucc_pow_apply (k * (n + m)) ⟨0, hpos⟩, add_zero]
    have hch : (aeval (E.tupleSucc ^ k) P x) ⟨0, hpos⟩ = 0 := by
      rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply, Pi.zero_apply]
    rw [hP_eq] at hch
    simp only [map_add, map_sum, aeval_monomial, LinearMap.add_apply, LinearMap.sum_apply,
      Pi.add_apply, Finset.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply,
      Pi.smul_apply, smul_eq_mul, one_mul, hx_pow] at hch
    rw [add_eq_zero_iff_eq_neg.mp hch, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (neg_mul _ _).symm

/-- If `u ∈ E.solSpace`, then `n ↦ u (k * n + r)` belongs to `(E.decimate k).solSpace`. -/
theorem decimate_mem_solSpace {E : LinearRecurrence R} {u : ℕ → R} (hu : u ∈ E.solSpace)
    (k r : ℕ) : (fun n ↦ u (k * n + r)) ∈ (E.decimate k).solSpace :=
  ((E.decimate k).is_sol_iff_mem_solSpace _).mp <|
    (((E.is_sol_iff_mem_solSpace u).mpr hu).decimate k r)

/-- Every arithmetic subsequence `n ↦ u (k * n + r)` of a C-finite sequence over a commutative ring
is C-finite. -/
theorem IsCFinite.decimate {u : ℕ → R} (hu : IsCFinite u) (k r : ℕ) :
    IsCFinite (fun n ↦ u (k * n + r)) := by
  obtain ⟨E, hE⟩ := isCFinite_iff u |>.mp hu
  exact (hE.decimate k r).isCFinite

end CommRing

section Field

variable {K : Type*} [Field K]

private lemma finrank_sup_eq_sum_of_supIndep {L V ι : Type*} [Field L] [AddCommGroup V]
    [Module L V] [FiniteDimensional L V] {s : Finset ι} {W : ι → Submodule L V}
    (hind : s.SupIndep W) :
    Module.finrank L (s.sup W : Submodule L V) = ∑ i ∈ s, Module.finrank L (W i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hs : s.SupIndep W := hind.subset (Finset.subset_insert a s)
    have hdisj : Disjoint (W a) (s.sup W) := by
      simpa [Finset.erase_insert ha] using
        Finset.supIndep_iff_disjoint_erase.mp hind a (Finset.mem_insert_self a s)
    rw [Finset.sup_insert, Finset.sum_insert ha, ← ih hs,
      ← Submodule.finrank_sup_add_finrank_inf_eq (W a) (s.sup W), hdisj.eq_bot,
      finrank_bot, add_zero]

private lemma maxGenEigenspace_le_pow {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    (φ : Module.End L V) (k : ℕ) (μ : L) :
    φ.maxGenEigenspace μ ≤ (φ ^ k).maxGenEigenspace (μ ^ k) := by
  intro v hv
  rw [Module.End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨m, hm⟩ := hv
  have hdvd : X - C μ ∣ (X ^ k - C (μ ^ k) : L[X]) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hpoly : (X ^ k - C (μ ^ k) : L[X]) ^ m = q ^ m * (X - C μ) ^ m := by
    rw [hq, mul_pow, mul_comm]
  have hend := congrArg (aeval φ) hpoly
  simp only [map_pow, map_sub, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_pow, one_pow] at hend
  refine ⟨m, ?_⟩
  rw [hend, mul_apply_eq_comp, hm, map_zero]

private lemma charpoly_pow_roots {L V : Type*} [Field L] [IsAlgClosed L] [AddCommGroup V]
    [Module L V] [FiniteDimensional L V] (φ : Module.End L V) (k : ℕ) :
    (φ ^ k).charpoly.roots = φ.charpoly.roots.map (· ^ k) := by
  classical
  symm
  refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr fun η ↦ ?_) ?_
  · rw [Multiset.count_map, ← Multiset.toFinset_sum_count_eq, count_roots,
      ← LinearMap.finrank_maxGenEigenspace_eq]
    set F := (φ.charpoly.roots.filter (fun x ↦ η = x ^ k)).toFinset
    have hsum : ∑ μ ∈ F, (φ.charpoly.roots.filter (fun x ↦ η = x ^ k)).count μ =
        ∑ μ ∈ F, Module.finrank L (φ.maxGenEigenspace μ) := by
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      have hη : η = μ ^ k := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hμ)).2
      rw [Multiset.count_filter, ite_eq_left hη, count_roots, LinearMap.finrank_maxGenEigenspace_eq]
    rw [hsum, ← finrank_sup_eq_sum_of_supIndep ((φ.independent_maxGenEigenspace).supIndep' F)]
    refine Submodule.finrank_mono (Finset.sup_le fun μ hμ ↦ ?_)
    have hη : η = μ ^ k := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hμ)).2
    exact hη ▸ maxGenEigenspace_le_pow φ k μ
  · rw [Multiset.card_map, ← (IsAlgClosed.splits φ.charpoly).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits (φ ^ k).charpoly).natDegree_eq_card_roots,
      LinearMap.charpoly_natDegree, LinearMap.charpoly_natDegree]

private lemma map_charPoly_decimate_eq_charpoly_pow (E : LinearRecurrence K) (k : ℕ) :
    (E.decimate k).charPoly.map (algebraMap K (AlgebraicClosure K)) =
      ((E.companionMatrix.map (algebraMap K (AlgebraicClosure K))).mulVecLin ^ k).charpoly := by
  set ι := algebraMap K (AlgebraicClosure K)
  have hmat : (LinearMap.toMatrixAlgEquiv' (E.tupleSucc ^ k)) = E.companionMatrix ^ k := by
    rw [map_pow]
    rfl
  have hcp₁ : (E.tupleSucc ^ k).charpoly = (E.companionMatrix ^ k).charpoly := by
    rw [← Matrix.charpoly_mulVecLin (E.companionMatrix ^ k), ← hmat]
    congr 1
    exact (LinearMap.mulVecLin_toMatrix' (E.tupleSucc ^ k)).symm
  have hpow_map : (E.companionMatrix ^ k).map ι = (E.companionMatrix.map ι) ^ k := by
    simpa only [RingHom.mapMatrix_apply] using (RingHom.mapMatrix ι).map_pow E.companionMatrix k
  rw [charPoly_decimate, hcp₁, ← Matrix.charpoly_map, hpow_map, ← Matrix.charpoly_mulVecLin,
    Matrix.mulVecLin_pow]

/-- If `E.charPoly` factors over `AlgebraicClosure K` as `∏ j, (X - C (θ j))`, then
`(E.decimate k).charPoly` factors over `AlgebraicClosure K` as `∏ j, (X - C (θ j ^ k))`. -/
theorem map_charPoly_decimate_eq_prod {E : LinearRecurrence K} (k : ℕ) {ι : Type*} [Fintype ι]
    (θ : ι → AlgebraicClosure K)
    (hchar : E.charPoly.map (algebraMap K (AlgebraicClosure K)) = ∏ j, (X - C (θ j))) :
    (E.decimate k).charPoly.map (algebraMap K (AlgebraicClosure K)) = ∏ j, (X - C (θ j ^ k)) := by
  classical
  let φ := (E.companionMatrix.map (algebraMap K (AlgebraicClosure K))).mulVecLin
  have hφ : φ.charpoly = ∏ j, (X - C (θ j)) := by
    rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_map, charpoly_companionMatrix, hchar]
  have hprod_eq (f : ι → AlgebraicClosure K) :
      ∏ j, (X - C (f j)) = ((Finset.univ.val.map f).map (fun a ↦ X - C a)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have hrootsφ : φ.charpoly.roots = Finset.univ.val.map θ := by
    rw [hφ, hprod_eq θ, roots_multiset_prod_X_sub_C]
  have hmap_comp : ((Finset.univ.val.map θ).map (· ^ k)).map (fun a ↦ X - C a) =
      ((Finset.univ.val.map (fun j ↦ θ j ^ k)).map (fun a ↦ X - C a)) := by
    rw [Multiset.map_map, Multiset.map_map, Multiset.map_map]
    rfl
  rw [map_charPoly_decimate_eq_charpoly_pow,
    (IsAlgClosed.splits (φ ^ k).charpoly).eq_prod_roots_of_monic (LinearMap.charpoly_monic _),
    charpoly_pow_roots φ k, hrootsφ, hmap_comp, ← hprod_eq (fun j ↦ θ j ^ k)]

/-- Over `AlgebraicClosure K`, the characteristic roots of `E.decimate k` are precisely the $k$-th
powers of the characteristic roots of `E`. -/
theorem rootSet_charPoly_decimate (E : LinearRecurrence K) (k : ℕ) :
    (E.decimate k).charPoly.rootSet (AlgebraicClosure K) =
      (fun θ ↦ θ ^ k) '' E.charPoly.rootSet (AlgebraicClosure K) := by
  classical
  let φ := (E.companionMatrix.map (algebraMap K (AlgebraicClosure K))).mulVecLin
  have hφ : E.charPoly.map (algebraMap K (AlgebraicClosure K)) = φ.charpoly := by
    rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_map, charpoly_companionMatrix]
  have hmem (P : K[X]) (hP : P.Monic) (x : AlgebraicClosure K) :
      x ∈ P.rootSet (AlgebraicClosure K) ↔
        x ∈ (P.map (algebraMap K (AlgebraicClosure K))).roots := by
    rw [hP.mem_rootSet, mem_roots (hP.map (algebraMap K (AlgebraicClosure K))).ne_zero, IsRoot.def,
      eval_map_algebraMap]
  ext η
  rw [hmem _ (E.decimate k).charPoly_monic, map_charPoly_decimate_eq_charpoly_pow,
    charpoly_pow_roots φ k, Multiset.mem_map]
  simp only [Set.mem_image, hmem _ E.charPoly_monic, hφ]

/-- Decimation by a positive step `k > 0` preserves nondegeneracy of a linear recurrence. -/
theorem IsNondegenerate.decimate {E : LinearRecurrence K} (h : E.IsNondegenerate) {k : ℕ}
    (hk : 0 < k) : (E.decimate k).IsNondegenerate := by
  rw [isNondegenerate_iff_pow]
  refine ⟨?_, ?_⟩
  · intro hz
    have hmem0 : (0 : AlgebraicClosure K) ∈
        (E.decimate k).charPoly.rootSet (AlgebraicClosure K) := by
      rw [((E.decimate k).charPoly_monic).mem_rootSet, ← coeff_zero_eq_aeval_zero', hz, map_zero]
    rw [rootSet_charPoly_decimate] at hmem0
    obtain ⟨θ, hθ, hθk⟩ := hmem0
    exact pow_ne_zero k (h.root_ne_zero hθ) hθk
  · intro η η' hη hη' hne n hn heq
    rw [rootSet_charPoly_decimate] at hη hη'
    obtain ⟨θ, hθ, rfl⟩ := hη
    obtain ⟨θ', hθ', rfl⟩ := hη'
    have hθne : θ ≠ θ' := fun h_eq ↦ hne (congrArg (· ^ k) h_eq)
    refine ((isNondegenerate_iff_pow E).mp h).2 hθ hθ' hθne (k * n) (Nat.mul_pos hk hn) ?_
    simpa only [pow_mul] using heq

/-- **Lech–Mahler–Evertse nondegenerate reduction (nonzero constant term).** If
`E.charPoly.coeff 0 ≠ 0`, there exists a positive modulus `M` such that `E.decimate M` is
nondegenerate and annihilates `n ↦ u (M * n + r)` for every offset `r` and every solution `u` of
`E`. -/
theorem exists_pos_decimate_isNondegenerate {E : LinearRecurrence K}
    (h0 : E.charPoly.coeff 0 ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ (E.decimate M).IsNondegenerate ∧
      ∀ r : ℕ, ∀ {u : ℕ → K}, E.IsSolution u →
        (E.decimate M).IsSolution (fun n ↦ u (M * n + r)) := by
  classical
  let L := AlgebraicClosure K
  have hroot_ne_zero {θ : L} (hθ : θ ∈ E.charPoly.rootSet L) : θ ≠ 0 := by
    rintro rfl
    have hz : algebraMap K L (E.charPoly.coeff 0) = 0 := by
      simpa only [← coeff_zero_eq_aeval_zero'] using aeval_eq_zero_of_mem_rootSet hθ
    exact h0 ((algebraMap K L).injective (hz.trans (map_zero _).symm))
  let Ω : Finset L := (E.charPoly.rootSet_finite L).toFinset
  let T : Finset (L × L) := (Ω ×ˢ Ω).filter (fun p ↦ IsOfFinOrder (p.1 / p.2))
  let M : ℕ := T.lcm (fun p ↦ orderOf (p.1 / p.2))
  have hM_ne : M ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    intro p hp
    exact ((Finset.mem_filter.mp hp).2).orderOf_pos.ne'
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM_ne
  refine ⟨M, hM_pos, ?_, fun r _ hu ↦ hu.decimate M r⟩
  rw [isNondegenerate_iff_pow]
  refine ⟨?_, ?_⟩
  · intro hz
    have hmem0 : (0 : L) ∈ (E.decimate M).charPoly.rootSet L := by
      rw [((E.decimate M).charPoly_monic).mem_rootSet, ← coeff_zero_eq_aeval_zero', hz, map_zero]
    rw [rootSet_charPoly_decimate] at hmem0
    obtain ⟨θ, hθ, hθM⟩ := hmem0
    exact pow_ne_zero M (hroot_ne_zero hθ) hθM
  · intro η η' hη hη' hne n hn heq
    rw [rootSet_charPoly_decimate] at hη hη'
    obtain ⟨θ, hθ, rfl⟩ := hη
    obtain ⟨θ', hθ', rfl⟩ := hη'
    dsimp only at hne heq
    have hθ'0 : θ' ≠ 0 := hroot_ne_zero hθ'
    have hfin : IsOfFinOrder (θ / θ') := by
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨M * n, Nat.mul_pos hM_pos hn, ?_⟩
      rw [div_pow, pow_mul, pow_mul, heq, div_self (pow_ne_zero n (pow_ne_zero M hθ'0))]
    have hmemT : (θ, θ') ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, hfin⟩
      exact ⟨(E.charPoly.rootSet_finite L).mem_toFinset.mpr hθ,
        (E.charPoly.rootSet_finite L).mem_toFinset.mpr hθ'⟩
    have hdvd : orderOf (θ / θ') ∣ M := Finset.dvd_lcm hmemT
    have hpowM : (θ / θ') ^ M = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    rw [div_pow] at hpowM
    exact hne ((div_eq_one_iff_eq (pow_ne_zero M hθ'0)).mp hpowM)

/-- **Lech–Mahler–Evertse nondegenerate reduction (general case).** For any linear recurrence `E`
over a field `K`, there exist a positive modulus `M` and a nondegenerate linear recurrence `F` over
`K` of order `E.order - E.charPoly.rootMultiplicity 0` such that for every offset `r` and every
solution `u` of `E`, the shifted arithmetic subsequence
`n ↦ u (M * n + E.charPoly.rootMultiplicity 0 + r)` solves `F`. -/
theorem exists_pos_shift_decimate_isNondegenerate (E : LinearRecurrence K) :
    ∃ (M : ℕ) (F : LinearRecurrence K),
      0 < M ∧ F.IsNondegenerate ∧
        F.order = E.order - E.charPoly.rootMultiplicity 0 ∧
        ∀ r : ℕ, ∀ {u : ℕ → K}, E.IsSolution u →
          F.IsSolution (fun n ↦ u (M * n + E.charPoly.rootMultiplicity 0 + r)) := by
  set m₀ := E.charPoly.rootMultiplicity 0
  have hE0 : E.charPoly ≠ 0 := E.charPoly_monic.ne_zero
  obtain ⟨g, hchar, hndvd⟩ := E.charPoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hE0 0
  simp only [map_zero, sub_zero] at hchar hndvd
  have hg_monic : g.Monic := (monic_X_pow m₀).of_mul_monic_left (hchar ▸ E.charPoly_monic)
  have hg0 : (ofMonic g).charPoly.coeff 0 ≠ 0 := by
    rw [charPoly_ofMonic hg_monic]
    exact fun hz ↦ hndvd (X_dvd_iff.mpr hz)
  have hg_deg : g.natDegree = E.order - m₀ := by
    have hdegE : E.charPoly.natDegree = E.order :=
      natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order
    rw [hchar, natDegree_mul (pow_ne_zero m₀ X_ne_zero) hg_monic.ne_zero, natDegree_X_pow] at hdegE
    omega
  obtain ⟨M, hM_pos, hF_nondeg, hF_sol⟩ := exists_pos_decimate_isNondegenerate hg0
  refine ⟨M, (ofMonic g).decimate M, hM_pos, hF_nondeg, ?_, ?_⟩
  · rw [decimate_order, ofMonic_order, hg_deg]
  · intro r u hu
    have hushift : (ofMonic g).IsSolution (fun n ↦ u (n + m₀)) :=
      (isSolution_iff_shift_of_charPoly_eq_X_pow_mul hg_monic hchar).mp hu
    simpa only [add_right_comm (M * _) r m₀] using hF_sol r hushift

end Field

section Witnesses

/-- Non-vacuity witness over `ℚ`: the recurrence `u(n + 2) = -u(n)` with characteristic polynomial
`X ^ 2 + 1` is degenerate, whereas its `2`-fold decimation is nondegenerate. -/
theorem exists_not_isNondegenerate_and_decimate_isNondegenerate_rat :
    ∃ E : LinearRecurrence ℚ, ¬ E.IsNondegenerate ∧ (E.decimate 2).IsNondegenerate := by
  let E : LinearRecurrence ℚ := ⟨2, ![-1, 0]⟩
  have hp : E.charPoly = X ^ 2 + 1 := by
    simp [E, charPoly, Fin.sum_univ_two, ← C_mul_X_pow_eq_monomial]
  refine ⟨E, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) Nat.zero_lt_two
    have hi0 : i ≠ 0 := by
      intro hz
      simp [hz] at hi
    have hne : i ≠ -i := fun heq ↦ hi0 (self_eq_neg.mp heq)
    have hr (x : AlgebraicClosure ℚ) (hx : x ^ 2 = -1) :
        x ∈ E.charPoly.rootSet (AlgebraicClosure ℚ) := by
      rw [E.charPoly_monic.mem_rootSet, hp]
      simp [hx]
    exact ((isNondegenerate_iff_pow E).mp h).2 (hr i hi) (hr (-i) (by simpa using hi)) hne 2
      Nat.zero_lt_two (by simp)
  · rw [isNondegenerate_iff_pow]
    have hsub {η : AlgebraicClosure ℚ}
        (hη : η ∈ (E.decimate 2).charPoly.rootSet (AlgebraicClosure ℚ)) : η = -1 := by
      rw [rootSet_charPoly_decimate] at hη
      obtain ⟨θ, hθ, rfl⟩ := hη
      rw [E.charPoly_monic.mem_rootSet, hp] at hθ
      simpa [add_eq_zero_iff_eq_neg] using hθ
    refine ⟨?_, fun {η η'} hη hη' hne _ _ _ ↦ False.elim (hne ((hsub hη).trans (hsub hη').symm))⟩
    intro hz
    have h0 : (0 : AlgebraicClosure ℚ) ∈
        (E.decimate 2).charPoly.rootSet (AlgebraicClosure ℚ) := by
      rw [((E.decimate 2).charPoly_monic).mem_rootSet, ← coeff_zero_eq_aeval_zero', hz, map_zero]
    exact neg_ne_zero.mpr one_ne_zero (hsub h0).symm

/-- Non-tautology witness over `ℚ`: decimating a degenerate recurrence with nonzero constant
characteristic coefficient by an odd step (`k = 3` for `X ^ 2 + 1`) need not make it
nondegenerate. -/
theorem exists_not_decimate_isNondegenerate_rat :
    ∃ E : LinearRecurrence ℚ, E.charPoly.coeff 0 ≠ 0 ∧ ¬ (E.decimate 3).IsNondegenerate := by
  let E : LinearRecurrence ℚ := ⟨2, ![-1, 0]⟩
  have hp : E.charPoly = X ^ 2 + 1 := by
    simp [E, charPoly, Fin.sum_univ_two, ← C_mul_X_pow_eq_monomial]
  refine ⟨E, by simp [hp], ?_⟩
  intro h
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) Nat.zero_lt_two
  have hi0 : i ≠ 0 := by
    intro hz
    simp [hz] at hi
  have hr (x : AlgebraicClosure ℚ) (hx : x ^ 2 = -1) :
      x ^ 3 ∈ (E.decimate 3).charPoly.rootSet (AlgebraicClosure ℚ) := by
    rw [rootSet_charPoly_decimate]
    refine ⟨x, ?_, rfl⟩
    rw [E.charPoly_monic.mem_rootSet, hp]
    simp [hx]
  have h1 : i ^ 3 = -i := by
    calc i ^ 3 = i ^ 2 * i := by ring
      _ = -i := by rw [hi, neg_one_mul]
  have h2 : (-i) ^ 3 = i := by
    calc (-i) ^ 3 = -(i ^ 3) := by ring
      _ = i := by rw [h1, neg_neg]
  have hne : i ^ 3 ≠ (-i) ^ 3 := by
    rw [h1, h2]
    exact fun heq ↦ hi0 (self_eq_neg.mp heq.symm)
  exact ((isNondegenerate_iff_pow _).mp h).2 (hr i hi) (hr (-i) (by simpa using hi)) hne 2
    Nat.zero_lt_two (by rw [h1, h2]; ring)

end Witnesses

end LinearRecurrence

module

public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import PaperLib.InformationTheory.Coding.ReedMuller.Basic

import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Binary Reed–Muller Dimensions, Plotkin Decomposition, Minimum Distance, and Subcube Puncturing

This module develops the metric and restriction theory of generalized and binary Reed–Muller codes
`TauCeti.reedMullerCode F r m` over finite fields $F$:

1. **Order-zero specialization and binary dimension formula**:
   `InformationTheory.Coding.reedMullerCode_zero_eq_repetitionCode` identifies $\mathcal{R}_q(0, m)$
   with `TauCeti.repetitionCode F (Fin m → F)` over every finite field $F$ (giving minimum distance
   $|F|^m$ via `InformationTheory.Coding.hammingMinDist_reedMullerCode_zero`), and
   `InformationTheory.Coding.finrank_reedMullerCode_eq_sum_choose` proves
   $\dim_F \mathcal{R}_2(u, m) = \sum_{t=0}^u \binom{m}{t}$ for all $u, m \in \mathbb{N}$ whenever
   $|F| = 2$.
2. **Plotkin $(u \mid u + v)$ decomposition and minimum Hamming distance**:
   `InformationTheory.Coding.mem_reedMullerCode_succ_iff` characterizes membership in
   $\mathcal{R}_2(u, m + 1)$ via restriction $x' \mapsto f(0, x')$ in $\mathcal{R}_2(u, m)$ and
   discrete difference $x' \mapsto f(1, x') - f(0, x')$ in $\mathcal{R}_2(u - 1, m)$. Using the
   canonical subcube `InformationTheory.Coding.rmSubcube` and indicator codeword
   `InformationTheory.Coding.rmSubcubeIndicator` of Hamming weight $2^{m - u}$, induction on $m$
   yields `InformationTheory.Coding.hammingNorm_ge_two_pow_of_mem_reedMullerCode`,
   `InformationTheory.Coding.hammingMinDist_reedMullerCode`, and
   `InformationTheory.Coding.generalizedHammingWeight_reedMullerCode_one`
   ($d_1(\mathcal{R}_2(u, m)) = 2^{m - u}$).
3. **Affine subcube equivalence and puncturing to $\mathcal{R}_q(u, m - u)$**:
   `InformationTheory.Coding.rmSubcubeEquiv` parametrizes `rmSubcube F u m` by `Fin (m - u) → F`
   for $u \le m$; `InformationTheory.Coding.reindex_puncture_reedMullerCode_rmSubcube` proves that
   puncturing `reedMullerCode F (u : ℤ) m` to `rmSubcube F u m` and reindexing along
   `rmSubcubeEquiv` yields `reedMullerCode F (u : ℤ) (m - u)` over every finite field $F$, with
   binary dimension formula `InformationTheory.Coding.finrank_puncture_reedMullerCode_rmSubcube`.
4. **Concrete binary witnesses**: minimum distance, dimension, and subcube puncturing witnesses for
   `reedMullerCode (ZMod 2) 1 2`, `reedMullerCode (ZMod 2) 1 3`, and
   `reedMullerCode (ZMod 2) 1 5`.

## Main definitions

* `InformationTheory.Coding.rmSubcube`: canonical subcube $S_{u,m}(F) \subseteq F^m$ fixing the
  first $\min(u, m)$ coordinates to `1`.
* `InformationTheory.Coding.rmSubcubeEquiv`: coordinate parametrization
  $(F^{m - u}) \simeq S_{u,m}(F)$ for $u \le m$.
* `InformationTheory.Coding.rmSubcubeIndicator`: ordered indicator codeword $\chi_{u,m}$ of the
  canonical subcube.

## Main results

* `InformationTheory.Coding.reedMullerCode_zero_eq_repetitionCode`,
  `InformationTheory.Coding.hammingMinDist_reedMullerCode_zero`,
  `InformationTheory.Coding.finrank_reedMullerCode_eq_sum_choose`.
* `InformationTheory.Coding.mem_reedMullerCode_succ_iff`,
  `InformationTheory.Coding.rmSubcube_def`, `InformationTheory.Coding.mem_rmSubcube_iff`,
  `InformationTheory.Coding.rmSubcubeEquiv_def`, `InformationTheory.Coding.rmSubcubeEquiv_apply`,
  `InformationTheory.Coding.rmSubcubeEquiv_symm_apply`, `InformationTheory.Coding.card_rmSubcube`,
  `InformationTheory.Coding.rmSubcubeIndicator_def`,
  `InformationTheory.Coding.rmSubcubeIndicator_apply`,
  `InformationTheory.Coding.rmSubcubeIndicator_ne_zero`,
  `InformationTheory.Coding.rmSubcubeIndicator_mem_reedMullerCode`,
  `InformationTheory.Coding.support_rmSubcubeIndicator`,
  `InformationTheory.Coding.hammingNorm_rmSubcubeIndicator`,
  `InformationTheory.Coding.hammingNorm_ge_two_pow_of_mem_reedMullerCode`,
  `InformationTheory.Coding.hammingMinDist_reedMullerCode`,
  `InformationTheory.Coding.generalizedHammingWeight_reedMullerCode_one`.
* `InformationTheory.Coding.reindex_puncture_reedMullerCode_rmSubcube`,
  `InformationTheory.Coding.finrank_puncture_reedMullerCode_rmSubcube`.
* `InformationTheory.Coding.hammingMinDist_reedMullerCode_zmod_two_one_two`,
  `InformationTheory.Coding.finrank_reedMullerCode_zmod_two_one_three`,
  `InformationTheory.Coding.hammingMinDist_reedMullerCode_zmod_two_one_three`,
  `InformationTheory.Coding.finrank_puncture_reedMullerCode_rmSubcube_zmod_two_one_three`,
  `InformationTheory.Coding.finrank_reedMullerCode_zmod_two_one_five`,
  `InformationTheory.Coding.hammingMinDist_reedMullerCode_zmod_two_one_five`,
  `InformationTheory.Coding.finrank_puncture_reedMullerCode_rmSubcube_zmod_two_one_five`.

## References

* Morris Plotkin, *Binary codes with specified minimum distance*, IEEE Trans. Inform. Theory 6
  (1960), `doi:10.1109/tit.1960.1057584`.
* Tadao Kasami, Shu Lin, and W. Wesley Peterson, *New generalizations of the Reed–Muller codes—I:
  Primitive codes*, IEEE Trans. Inform. Theory 14 (1968), no. 2, 189–199,
  `doi:10.1109/tit.1968.1054127`.
* Philippe Delsarte, Jean-Marie Goethals, and Florence J. MacWilliams, *On generalized Reed–Muller
  codes and their relatives*, Information and Control 16 (1970), no. 5, 403–442,
  `doi:10.1016/s0019-9958(70)90214-7`.
* Florence J. MacWilliams and Neil J. A. Sloane, *The Theory of Error-Correcting Codes*,
  North-Holland, 1977, `ISBN 0-444-85193-3`.
* W. Cary Huffman and Vera Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, `ISBN 978-0-521-78280-7`.
* Hao Chen, *Coordinate-ordering-free Upper Bounds for Linear Insertion-Deletion Codes*,
  arXiv:2106.10782 (2021) (source licensed under CC0 1.0).

## Tags

coding theory, Reed-Muller codes, Plotkin decomposition, minimum distance, subcube puncturing
-/

public section

noncomputable section

namespace InformationTheory.Coding

open TauCeti Finset Submodule
open scoped BigOperators

/-! ### 1. Order-zero specialization and binary dimension formula -/

section ZeroAndBinaryDim

/-- Over any finite field $F$, the order-zero generalized Reed–Muller code `reedMullerCode F 0 m`
coincides with the repetition code `repetitionCode F (Fin m → F)` of constant functions on
$F^m$. -/
theorem reedMullerCode_zero_eq_repetitionCode (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    reedMullerCode F 0 m = repetitionCode F (Fin m → F) := by
  refine le_antisymm ?_ ?_
  · rw [reedMullerCode_def, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [Finset.mem_coe, mem_reducedExponentsLE_iff, ← Nat.cast_sum] at hi
    have hi_sum : ∑ j : Fin m, i j = 0 := by omega
    have hi_zero : i = 0 := funext fun j ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)).trans hi_sum.le)
    rw [hi_zero, monomialFun_zero]
    exact (mem_repetitionCode F (Fin m → F)).mpr ⟨1, rfl⟩
  · intro f hf
    obtain ⟨a, rfl⟩ := (mem_repetitionCode F (Fin m → F)).mp hf
    have hconst : Function.const (Fin m → F) a = a • monomialFun F (0 : Fin m → ℕ) := by
      ext x
      simp [monomialFun_zero]
    rw [hconst]
    refine Submodule.smul_mem _ a (monomialFun_mem_reedMullerCode F ?_ ?_)
    · exact mem_reducedExponents_iff.mpr fun _ ↦ Fintype.card_pos
    · simp

/-- Over any finite field $F$, the order-zero generalized Reed–Muller code `reedMullerCode F 0 m`
has minimum Hamming distance $|F|^m$. -/
theorem hammingMinDist_reedMullerCode_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) :
    (reedMullerCode F 0 m : Set ((Fin m → F) → F)).hammingMinDist = Fintype.card F ^ m := by
  rw [reedMullerCode_zero_eq_repetitionCode, hammingMinDist_repetitionCode, Fintype.card_fun,
    Fintype.card_fin]

/-- Over a binary finite field ($|F| = 2$), the dimension of `reedMullerCode F (u : ℤ) m` equals
$\sum_{t = 0}^{u} \binom{m}{t}$ for all $u, m \in \mathbb{N}$. -/
theorem finrank_reedMullerCode_eq_sum_choose {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) (u m : ℕ) :
    Module.finrank F (reedMullerCode F (u : ℤ) m) =
      ∑ t ∈ Finset.range (u + 1), Nat.choose m t := by
  classical
  rw [finrank_reedMullerCode, hF]
  have hbij :
      #((reducedExponents 2 m).filter fun i ↦ (∑ j, i j : ℤ) ≤ (u : ℤ)) =
        #((Finset.univ : Finset (Finset (Fin m))).filter fun s ↦ s.card ≤ u) := by
    refine Finset.card_bij
      (fun i _ ↦ Finset.univ.filter fun j : Fin m ↦ i j = 1)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun s hs ↦ ?_)
    · rw [Finset.mem_filter, ← Nat.cast_sum] at hi
      rw [Finset.mem_filter]
      rcases hi with ⟨hi_red, hi_sum⟩
      have hi_lt := mem_reducedExponents_iff.mp hi_red
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcard : #(Finset.univ.filter fun j : Fin m ↦ i j = 1) = ∑ j : Fin m, i j := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := hi_lt j
        rcases (by omega : i j = 0 ∨ i j = 1) with h | h <;> simp [h]
      omega
    · rw [Finset.mem_filter] at hi₁ hi₂
      have h1 := mem_reducedExponents_iff.mp hi₁.1
      have h2 := mem_reducedExponents_iff.mp hi₂.1
      ext j
      have hj : j ∈ (Finset.univ.filter fun k : Fin m ↦ i₁ k = 1) ↔
          j ∈ (Finset.univ.filter fun k : Fin m ↦ i₂ k = 1) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj1 := h1 j
      have hj2 := h2 j
      omega
    · rw [Finset.mem_filter] at hs
      refine ⟨fun j ↦ if j ∈ s then 1 else 0, ?_, ?_⟩
      · rw [Finset.mem_filter, ← Nat.cast_sum]
        refine ⟨mem_reducedExponents_iff.mpr fun j ↦ by split_ifs <;> omega, ?_⟩
        have hsum : (∑ j : Fin m, if j ∈ s then 1 else 0) = s.card := by
          rw [← Finset.card_filter]
          congr 1
          ext j
          simp
        rw [hsum]
        exact Int.ofNat_le.mpr hs.2
      · ext j
        simp
  rw [hbij]
  have hfib :
      #((Finset.univ : Finset (Finset (Fin m))).filter fun s ↦ s.card ≤ u) =
        ∑ t ∈ Finset.range (u + 1),
          #(((Finset.univ : Finset (Finset (Fin m))).filter fun s ↦ s.card ≤ u).filter
            fun s ↦ s.card = t) :=
    Finset.card_eq_sum_card_fiberwise fun s hs ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2)
  rw [hfib]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htu : t ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hpow :
      (((Finset.univ : Finset (Finset (Fin m))).filter fun s ↦ s.card ≤ u).filter
          fun s ↦ s.card = t) =
        (Finset.univ : Finset (Fin m)).powersetCard t := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · rintro ⟨-, hcard⟩; exact hcard
    · intro h; exact ⟨h ▸ htu, h⟩
  rw [hpow, Finset.card_powersetCard, Finset.card_fin]

end ZeroAndBinaryDim

/-! ### 2. Plotkin decomposition, canonical subcubes, and binary minimum distance -/

section PlotkinAndSubcube

private lemma eq_zero_or_one_of_card_eq_two {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) (a : F) : a = 0 ∨ a = 1 := by
  classical
  have hsub : ({0, 1} : Finset F) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_pair zero_ne_one, Finset.card_univ, hF]
  have ha : a ∈ ({0, 1} : Finset F) := hsub ▸ Finset.mem_univ a
  simpa only [Finset.mem_insert, Finset.mem_singleton] using ha

/-- **Plotkin $(u \mid u + v)$ decomposition of binary Reed–Muller codes**: when $|F| = 2$, a
function $f : F^{m + 1} \to F$ belongs to `reedMullerCode F u (m + 1)` if and only if
$x' \mapsto f(0, x')$ belongs to `reedMullerCode F u m` and the discrete derivative
$x' \mapsto f(1, x') - f(0, x')$ belongs to `reedMullerCode F (u - 1) m`. -/
theorem mem_reedMullerCode_succ_iff {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) (u : ℤ) (m : ℕ) (f : (Fin (m + 1) → F) → F) :
    f ∈ reedMullerCode F u (m + 1) ↔
      (fun x' ↦ f (Fin.cons 0 x')) ∈ reedMullerCode F u m ∧
        (fun x' ↦ f (Fin.cons 1 x') - f (Fin.cons 0 x')) ∈ reedMullerCode F (u - 1) m := by
  let eval0 : ((Fin (m + 1) → F) → F) →ₗ[F] ((Fin m → F) → F) :=
    { toFun := fun g x' ↦ g (Fin.cons 0 x')
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let diff01 : ((Fin (m + 1) → F) → F) →ₗ[F] ((Fin m → F) → F) :=
    { toFun := fun g x' ↦ g (Fin.cons 1 x') - g (Fin.cons 0 x')
      map_add' := fun g h ↦ by ext x'; simp only [Pi.add_apply]; ring
      map_smul' := fun c g ↦ by
        ext x'; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  constructor
  · intro hf
    have hle : reedMullerCode F u (m + 1) ≤
        (reedMullerCode F u m).comap eval0 ⊓ (reedMullerCode F (u - 1) m).comap diff01 := by
      rw [reedMullerCode_def, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [Finset.mem_coe, mem_reducedExponentsLE_iff, ← Nat.cast_sum] at hi
      rcases hi with ⟨hi_lt, hi_sum⟩
      have hi0 : i 0 < 2 := hF ▸ hi_lt 0
      let i' : Fin m → ℕ := Fin.tail i
      have hi'_red : i' ∈ reducedExponents (Fintype.card F) m :=
        mem_reducedExponents_iff.mpr fun j ↦ hi_lt j.succ
      have hcons (a : F) :
          (fun x' : Fin m → F ↦ monomialFun F i (Fin.cons a x')) =
            (a ^ i 0) • monomialFun F i' := by
        ext x'
        simp only [monomialFun_apply, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ]
        rfl
      have hsum_succ : i 0 + ∑ j : Fin m, i' j = ∑ k : Fin (m + 1), i k :=
        (Fin.sum_univ_succ i).symm
      refine ⟨?_, ?_⟩
      · change eval0 (monomialFun F i) ∈ reedMullerCode F u m
        have heval : eval0 (monomialFun F i) = ((0 : F) ^ i 0) • monomialFun F i' := hcons 0
        rw [heval]
        rcases (by omega : i 0 = 0 ∨ i 0 = 1) with h0 | h1
        · rw [h0, pow_zero, one_smul]
          refine monomialFun_mem_reedMullerCode F hi'_red ?_
          rw [← Nat.cast_sum]
          omega
        · rw [h1, pow_one, zero_smul]
          exact Submodule.zero_mem _
      · change diff01 (monomialFun F i) ∈ reedMullerCode F (u - 1) m
        have hdiff : diff01 (monomialFun F i) =
            ((1 : F) ^ i 0 - (0 : F) ^ i 0) • monomialFun F i' := by
          ext x'
          have h1 := congrFun (hcons 1) x'
          have h0 := congrFun (hcons 0) x'
          dsimp [diff01]
          rw [h1, h0, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, sub_mul]
        rw [hdiff]
        rcases (by omega : i 0 = 0 ∨ i 0 = 1) with h0 | h1
        · rw [h0, pow_zero, pow_zero, sub_self, zero_smul]
          exact Submodule.zero_mem _
        · rw [h1, pow_one, pow_one, sub_zero, one_smul]
          refine monomialFun_mem_reedMullerCode F hi'_red ?_
          rw [← Nat.cast_sum]
          omega
    exact hle hf
  · rintro ⟨hf0, hfg⟩
    let lift0 : ((Fin m → F) → F) →ₗ[F] ((Fin (m + 1) → F) → F) :=
      { toFun := fun g x ↦ g (Fin.tail x)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let lift1 : ((Fin m → F) → F) →ₗ[F] ((Fin (m + 1) → F) → F) :=
      { toFun := fun g x ↦ x 0 * g (Fin.tail x)
        map_add' := fun g h ↦ by ext x; simp only [Pi.add_apply]; ring
        map_smul' := fun c g ↦ by
          ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hle0 : reedMullerCode F u m ≤ (reedMullerCode F u (m + 1)).comap lift0 := by
      rw [reedMullerCode_def, Submodule.span_le]
      rintro _ ⟨i', hi', rfl⟩
      rw [Finset.mem_coe, mem_reducedExponentsLE_iff] at hi'
      change lift0 (monomialFun F i') ∈ reedMullerCode F u (m + 1)
      have heq : lift0 (monomialFun F i') = monomialFun F (Fin.cons 0 i') := by
        ext x
        simp [lift0, monomialFun_apply, Fin.prod_univ_succ, Fin.tail]
      rw [heq]
      refine monomialFun_mem_reedMullerCode F
        (mem_reducedExponents_iff.mpr (Fin.cases Fintype.card_pos hi'.1)) ?_
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simpa using hi'.2
    have hle1 : reedMullerCode F (u - 1) m ≤ (reedMullerCode F u (m + 1)).comap lift1 := by
      rw [reedMullerCode_def, Submodule.span_le]
      rintro _ ⟨i', hi', rfl⟩
      rw [Finset.mem_coe, mem_reducedExponentsLE_iff] at hi'
      change lift1 (monomialFun F i') ∈ reedMullerCode F u (m + 1)
      have heq : lift1 (monomialFun F i') = monomialFun F (Fin.cons 1 i') := by
        ext x
        simp [lift1, monomialFun_apply, Fin.prod_univ_succ, Fin.tail]
      rw [heq]
      have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
      refine monomialFun_mem_reedMullerCode F
        (mem_reducedExponents_iff.mpr (Fin.cases h1lt hi'.1)) ?_
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, Nat.cast_one]
      rw [← Nat.cast_sum] at hi' ⊢
      have _hle_u1 := hi'.2
      omega
    have hdecomp : f = lift0 (fun x' ↦ f (Fin.cons 0 x')) +
        lift1 (fun x' ↦ f (Fin.cons 1 x') - f (Fin.cons 0 x')) := by
      ext x
      dsimp [lift0, lift1]
      rcases eq_zero_or_one_of_card_eq_two hF (x 0) with hx0 | hx1
      · rw [hx0, zero_mul, add_zero, ← hx0, Fin.cons_self_tail]
      · rw [hx1, one_mul, add_sub_cancel, ← hx1, Fin.cons_self_tail]
    rw [hdecomp]
    exact Submodule.add_mem _ (hle0 hf0) (hle1 hfg)

/-- The canonical affine subcube of `Fin m → F` obtained by fixing the first `min u m`
coordinates to `1`: `rmSubcube F u m = {x | ∀ j : Fin m, j.1 < u → x j = 1}`. -/
def rmSubcube (F : Type*) [One F] (u m : ℕ) : Set (Fin m → F) :=
  {x | ∀ j : Fin m, j.val < u → x j = 1}

/-- Definitional characterization of `InformationTheory.Coding.rmSubcube`. -/
theorem rmSubcube_def (F : Type*) [One F] (u m : ℕ) :
    rmSubcube F u m = {x | ∀ j : Fin m, j.val < u → x j = 1} := by
  rfl

@[simp, grind =]
theorem mem_rmSubcube_iff {F : Type*} [One F] {u m : ℕ} {x : Fin m → F} :
    x ∈ rmSubcube F u m ↔ ∀ j : Fin m, j.val < u → x j = 1 := by
  rfl

/-- Coordinate parametrization `(Fin (m - u) → F) ≃ ↥(rmSubcube F u m)` for `u ≤ m`,
prepending `1` on the first `u` coordinates. -/
def rmSubcubeEquiv (F : Type*) [One F] {u m : ℕ} (hum : u ≤ m) :
    (Fin (m - u) → F) ≃ ↥(rmSubcube F u m) where
  toFun y :=
    ⟨fun j : Fin m ↦ if h : j.val < u then 1 else y ⟨j.val - u, by omega⟩,
      mem_rmSubcube_iff.mpr fun j hj ↦ by simp [hj]⟩
  invFun x t := x.val ⟨u + t.val, by omega⟩
  left_inv y := by
    ext t
    have hnot : ¬ u + t.val < u := by omega
    simp [hnot]
  right_inv x := by
    ext j
    by_cases hj : j.val < u
    · simp [hj, mem_rmSubcube_iff.mp x.property j hj]
    · simp only [hj, ↓reduceDIte]
      exact congrArg x.val (Fin.ext (by dsimp; omega))

/-- Definitional formula for `InformationTheory.Coding.rmSubcubeEquiv`. -/
theorem rmSubcubeEquiv_def (F : Type*) [One F] {u m : ℕ} (hum : u ≤ m) :
    rmSubcubeEquiv F hum =
      { toFun := fun y ↦
          ⟨fun j : Fin m ↦ if h : j.val < u then 1 else y ⟨j.val - u, by omega⟩,
            mem_rmSubcube_iff.mpr fun j hj ↦ by simp [hj]⟩
        invFun := fun x t ↦ x.val ⟨u + t.val, by omega⟩
        left_inv := fun y ↦ by
          ext t
          have hnot : ¬ u + t.val < u := by omega
          simp [hnot]
        right_inv := fun x ↦ by
          ext j
          by_cases hj : j.val < u
          · simp [hj, mem_rmSubcube_iff.mp x.property j hj]
          · simp only [hj, ↓reduceDIte]
            exact congrArg x.val (Fin.ext (by dsimp; omega)) } := by
  rfl

@[simp, grind =]
theorem rmSubcubeEquiv_apply (F : Type*) [One F] {u m : ℕ} (hum : u ≤ m)
    (y : Fin (m - u) → F) (j : Fin m) :
    ((rmSubcubeEquiv F hum y : ↥(rmSubcube F u m)) : Fin m → F) j =
      if h : j.val < u then 1 else y ⟨j.val - u, by omega⟩ := by
  rfl

@[simp, grind =]
theorem rmSubcubeEquiv_symm_apply (F : Type*) [One F] {u m : ℕ} (hum : u ≤ m)
    (x : ↥(rmSubcube F u m)) (t : Fin (m - u)) :
    (rmSubcubeEquiv F hum).symm x t = x.val ⟨u + t.val, by omega⟩ := by
  rfl

/-- Over a binary finite field ($|F| = 2$), the canonical subcube `rmSubcube F u m` has
cardinality $2^{m - u}$ whenever $u \le m$. -/
theorem card_rmSubcube {F : Type*} [Field F] [Fintype F] (hF : Fintype.card F = 2)
    {u m : ℕ} (hum : u ≤ m) :
    (rmSubcube F u m).ncard = 2 ^ (m - u) := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (rmSubcubeEquiv F hum),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, hF]

/-- Canonical indicator function `(Fin m → F) → F` of `rmSubcube F u m`, defined over any semiring
as the ordered product of `if j.1 < u then x j else 1` over `j : Fin m`. Over a commutative
semiring this equals `∏ j : Fin m, if j.1 < u then x j else 1`. -/
def rmSubcubeIndicator (F : Type*) [Semiring F] (u m : ℕ) : (Fin m → F) → F :=
  fun x ↦ ((List.finRange m).map fun j ↦ if j.val < u then x j else 1).prod

/-- Definitional formula for `InformationTheory.Coding.rmSubcubeIndicator`. -/
theorem rmSubcubeIndicator_def (F : Type*) [Semiring F] (u m : ℕ) :
    rmSubcubeIndicator F u m =
      fun x ↦ ((List.finRange m).map fun j ↦ if j.val < u then x j else 1).prod := by
  rfl

@[simp, grind =]
theorem rmSubcubeIndicator_apply (F : Type*) [CommSemiring F] (u m : ℕ) (x : Fin m → F) :
    rmSubcubeIndicator F u m x = ∏ j : Fin m, if j.val < u then x j else 1 := by
  rw [rmSubcubeIndicator, Fin.prod_univ_def]

/-- Over any nontrivial semiring $F$, `rmSubcubeIndicator F u m` is nonzero (attaining `1` at the
all-ones vector). -/
theorem rmSubcubeIndicator_ne_zero (F : Type*) [Semiring F] [Nontrivial F] (u m : ℕ) :
    rmSubcubeIndicator F u m ≠ 0 := by
  intro h0
  have h1 : rmSubcubeIndicator F u m (fun _ ↦ 1) = 1 := by
    rw [rmSubcubeIndicator_def]
    simp
  have h0' := congrFun h0 (fun _ ↦ 1)
  rw [Pi.zero_apply, h1] at h0'
  exact one_ne_zero h0'

/-- Over any finite field $F$, `rmSubcubeIndicator F u m` belongs to
`reedMullerCode F (u : ℤ) m`. -/
theorem rmSubcubeIndicator_mem_reedMullerCode (F : Type*) [Field F] [Fintype F] (u m : ℕ) :
    rmSubcubeIndicator F u m ∈ reedMullerCode F (u : ℤ) m := by
  let i : Fin m → ℕ := fun j ↦ if j.val < u then 1 else 0
  have heq : rmSubcubeIndicator F u m = monomialFun F i := by
    ext x
    rw [rmSubcubeIndicator_apply, monomialFun_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp [i]
    split_ifs <;> simp
  rw [heq]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  refine monomialFun_mem_reedMullerCode F (mem_reducedExponents_iff.mpr fun j ↦ ?_) ?_
  · dsimp [i]
    split_ifs <;> omega
  · rw [← Nat.cast_sum]
    refine Int.ofNat_le.mpr ?_
    have hcard : ∑ j : Fin m, i j = #(Finset.univ.filter fun j : Fin m ↦ j.val < u) := by
      rw [Finset.card_filter]
    rw [hcard]
    calc
      #(Finset.univ.filter fun j : Fin m ↦ j.val < u)
        = #((Finset.univ.filter fun j : Fin m ↦ j.val < u).image Fin.val) :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ #(Finset.range u) := Finset.card_le_card fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      _ = u := Finset.card_range u

/-- Over a binary finite field ($|F| = 2$), the support of `rmSubcubeIndicator F u m` is
`rmSubcube F u m`. -/
theorem support_rmSubcubeIndicator {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) (u m : ℕ) :
    Function.support (rmSubcubeIndicator F u m) = rmSubcube F u m := by
  ext x
  rw [Function.mem_support, mem_rmSubcube_iff, rmSubcubeIndicator_apply, Finset.prod_ne_zero_iff]
  constructor
  · intro h j hj
    have hxj : x j ≠ 0 := by simpa [hj] using h j (Finset.mem_univ j)
    rcases eq_zero_or_one_of_card_eq_two hF (x j) with hz | h1
    · exact absurd hz hxj
    · exact h1
  · intro hx j _
    by_cases hj : j.val < u
    · simp [hj, hx j hj]
    · simp [hj]

/-- Over a binary finite field ($|F| = 2$), for $u \le m$ the Hamming weight of
`rmSubcubeIndicator F u m` equals $2^{m - u}$. -/
theorem hammingNorm_rmSubcubeIndicator {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 2) {u m : ℕ} (hum : u ≤ m) :
    hammingNorm (rmSubcubeIndicator F u m) = 2 ^ (m - u) := by
  rw [hammingNorm_eq_ncard_support, support_rmSubcubeIndicator hF, card_rmSubcube hF hum]

/-- **Minimum-weight lower bound for binary Reed–Muller codes**: when $|F| = 2$ and $u \le m$,
every nonzero codeword $f \in \mathcal{R}_2(u, m)$ has Hamming weight at least $2^{m - u}$. -/
theorem hammingNorm_ge_two_pow_of_mem_reedMullerCode {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : Fintype.card F = 2) {u m : ℕ} (hum : u ≤ m)
    {f : (Fin m → F) → F} (hf : f ∈ reedMullerCode F (u : ℤ) m) (hf0 : f ≠ 0) :
    2 ^ (m - u) ≤ hammingNorm f := by
  induction m generalizing u with
  | zero =>
    have hu0 : u = 0 := by omega
    subst hu0
    exact Nat.succ_le_of_lt ((hammingNorm_pos_iff (x := f)).mpr hf0)
  | succ m ih =>
    by_cases hum_eq : u = m + 1
    · subst hum_eq
      rw [Nat.sub_self, pow_zero]
      exact Nat.succ_le_of_lt ((hammingNorm_pos_iff (x := f)).mpr hf0)
    · have hum' : u ≤ m := by omega
      rcases (mem_reedMullerCode_succ_iff hF (u : ℤ) m f).mp hf with ⟨hf0_mem, hg_mem⟩
      let f₀ : (Fin m → F) → F := fun x' ↦ f (Fin.cons 0 x')
      let f₁ : (Fin m → F) → F := fun x' ↦ f (Fin.cons 1 x')
      let g : (Fin m → F) → F := f₁ - f₀
      let e : (Fin m → F) ⊕ (Fin m → F) ≃ (Fin (m + 1) → F) :=
        { toFun := Sum.elim (fun x' : Fin m → F ↦ Fin.cons (0 : F) x')
            (fun x' : Fin m → F ↦ Fin.cons (1 : F) x')
          invFun := fun x ↦ if x 0 = 0 then Sum.inl (Fin.tail x) else Sum.inr (Fin.tail x)
          left_inv := fun s ↦ by
            cases s with
            | inl x' => simp
            | inr x' => simp
          right_inv := fun x ↦ by
            by_cases hx : x 0 = 0
            · dsimp
              simp only [hx, ↓reduceIte, Sum.elim_inl]
              simpa [hx] using Fin.cons_self_tail x
            · have hx1 : x 0 = 1 := (eq_zero_or_one_of_card_eq_two hF (x 0)).resolve_left hx
              dsimp
              simp only [hx, ↓reduceIte, Sum.elim_inr]
              simpa [hx1] using Fin.cons_self_tail x }
      have hnorm_split : hammingNorm f = hammingNorm f₀ + hammingNorm f₁ := by
        have hcomp : f ∘ e = Sum.elim f₀ f₁ := by
          ext s
          cases s <;> rfl
        rw [← Equiv.hammingNorm_comp e f, hcomp, hammingNorm_sumElim]
      have hf_ne_split : f₀ ≠ 0 ∨ f₁ ≠ 0 := by
        by_contra hboth
        rw [not_or, not_ne_iff, not_ne_iff] at hboth
        apply hf0
        ext x
        rw [← Fin.cons_self_tail x]
        rcases eq_zero_or_one_of_card_eq_two hF (x 0) with hx0 | hx1
        · rw [hx0]; exact congrFun hboth.1 (Fin.tail x)
        · rw [hx1]; exact congrFun hboth.2 (Fin.tail x)
      rcases eq_or_ne g 0 with hg0 | hg_ne
      · have hf1_eq : f₁ = f₀ := sub_eq_zero.mp hg0
        have hf0_ne : f₀ ≠ 0 := by
          rcases hf_ne_split with h | h
          · exact h
          · exact hf1_eq ▸ h
        have hbound0 : 2 ^ (m - u) ≤ hammingNorm f₀ := ih hum' hf0_mem hf0_ne
        have hbound1 : 2 ^ (m - u) ≤ hammingNorm f₁ := hf1_eq ▸ hbound0
        have hpow_eq : 2 ^ (m + 1 - u) = 2 ^ (m - u) + 2 ^ (m - u) := by
          rw [show m + 1 - u = (m - u) + 1 by omega, pow_succ]
          omega
        omega
      · cases u with
        | zero =>
          have hbot : reedMullerCode F (((0 : ℕ) : ℤ) - 1) m = ⊥ :=
            reedMullerCode_neg_one F m
          change g ∈ reedMullerCode F (((0 : ℕ) : ℤ) - 1) m at hg_mem
          rw [hbot, Submodule.mem_bot] at hg_mem
          exact absurd hg_mem hg_ne
        | succ u' =>
          have hcast : ((u' + 1 : ℕ) : ℤ) - 1 = (u' : ℤ) := by omega
          change g ∈ reedMullerCode F (((u' + 1 : ℕ) : ℤ) - 1) m at hg_mem
          rw [hcast] at hg_mem
          have hg_bound : 2 ^ (m - u') ≤ hammingNorm g := ih (by omega) hg_mem hg_ne
          have hsub_le : hammingNorm g ≤ hammingNorm f₀ + hammingNorm f₁ := by
            have hadd : hammingNorm (f₁ + -f₀) ≤ hammingNorm f₁ + hammingNorm (-f₀) :=
              hammingNorm_add_le f₁ (-f₀)
            rw [hammingNorm_neg, ← sub_eq_add_neg] at hadd
            change hammingNorm g ≤ hammingNorm f₁ + hammingNorm f₀ at hadd
            omega
          rw [show m + 1 - (u' + 1) = m - u' by omega]
          omega

/-- **Minimum Hamming distance of binary Reed–Muller codes**: whenever $|F| = 2$ and $u \le m$,
`(reedMullerCode F (u : ℤ) m : Set ((Fin m → F) → F)).hammingMinDist = 2 ^ (m - u)`. -/
theorem hammingMinDist_reedMullerCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 2) {u m : ℕ} (hum : u ≤ m) :
    (reedMullerCode F (u : ℤ) m : Set ((Fin m → F) → F)).hammingMinDist = 2 ^ (m - u) := by
  have hne : (reedMullerCode F (u : ℤ) m).toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hmem : rmSubcubeIndicator F u m ∈ (reedMullerCode F (u : ℤ) m).toAddSubgroup :=
      rmSubcubeIndicator_mem_reedMullerCode F u m
    rw [hbot, AddSubgroup.mem_bot] at hmem
    exact rmSubcubeIndicator_ne_zero F u m hmem
  refine le_antisymm ?_ ?_
  · calc
      (reedMullerCode F (u : ℤ) m : Set ((Fin m → F) → F)).hammingMinDist
        ≤ hammingNorm (rmSubcubeIndicator F u m) :=
          Set.hammingMinDist_le_hammingNorm (reedMullerCode F (u : ℤ) m).zero_mem
            (rmSubcubeIndicator_mem_reedMullerCode F u m) (rmSubcubeIndicator_ne_zero F u m)
      _ = 2 ^ (m - u) := hammingNorm_rmSubcubeIndicator hF hum
  · change 2 ^ (m - u) ≤
        ((reedMullerCode F (u : ℤ) m).toAddSubgroup : Set ((Fin m → F) → F)).hammingMinDist
    rw [Set.le_hammingMinDist_iff_hammingNorm hne]
    intro f hf hf0
    exact hammingNorm_ge_two_pow_of_mem_reedMullerCode hF hum hf hf0

/-- **First generalized Hamming weight of binary Reed–Muller codes**: whenever $|F| = 2$ and
$u \le m$, `TauCeti.generalizedHammingWeight (reedMullerCode F (u : ℤ) m) 1 = 2 ^ (m - u)`. -/
theorem generalizedHammingWeight_reedMullerCode_one {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {u m : ℕ} (hum : u ≤ m) :
    TauCeti.generalizedHammingWeight (reedMullerCode F (u : ℤ) m) 1 = 2 ^ (m - u) := by
  classical
  have hne : reedMullerCode F (u : ℤ) m ≠ ⊥ := by
    intro hbot
    have hmem : rmSubcubeIndicator F u m ∈ reedMullerCode F (u : ℤ) m :=
      rmSubcubeIndicator_mem_reedMullerCode F u m
    rw [hbot, Submodule.mem_bot] at hmem
    exact rmSubcubeIndicator_ne_zero F u m hmem
  rw [TauCeti.generalizedHammingWeight_one_eq_hammingMinDist hne,
    hammingMinDist_reedMullerCode hF hum]

end PlotkinAndSubcube

/-! ### 3. Puncturing to `RM(u, m - u)` along the canonical subcube -/

section SubcubePuncturing

private def tailIndexEquiv {u m : ℕ} (hum : u ≤ m) :
    Fin (m - u) ≃ {j : Fin m // ¬ j.val < u} where
  toFun k := ⟨⟨u + k.val, by omega⟩, by simp⟩
  invFun j := ⟨j.val.val - u, by omega⟩
  left_inv k := Fin.ext (by simp)
  right_inv j := Subtype.ext (Fin.ext (by have _hj := Nat.le_of_not_lt j.property; dsimp; omega))

/-- **Subcube puncturing theorem**: over any finite field $F$, for $u \le m$, puncturing
`reedMullerCode F (u : ℤ) m` to the canonical subcube `rmSubcube F u m` and reindexing along
`rmSubcubeEquiv F hum` recovers `reedMullerCode F (u : ℤ) (m - u)`. -/
theorem reindex_puncture_reedMullerCode_rmSubcube (F : Type*) [Field F] [Fintype F]
    {u m : ℕ} (hum : u ≤ m) :
    reindex (puncture (reedMullerCode F (u : ℤ) m) (rmSubcube F u m)) (rmSubcubeEquiv F hum) =
      reedMullerCode F (u : ℤ) (m - u) := by
  classical
  have hmem_iff (y : (Fin (m - u) → F) → F) :
      y ∈ reindex (puncture (reedMullerCode F (u : ℤ) m) (rmSubcube F u m))
          (rmSubcubeEquiv F hum) ↔
        ∃ f ∈ reedMullerCode F (u : ℤ) m,
          ∀ t : Fin (m - u) → F, f (rmSubcubeEquiv F hum t).val = y t := by
    rw [mem_reindex]
    simp only [mem_puncture]
    constructor
    · rintro ⟨z, ⟨f, hf, hfz⟩, hzy⟩
      exact ⟨f, hf, fun t ↦ (hfz (rmSubcubeEquiv F hum t)).trans (hzy t)⟩
    · rintro ⟨f, hf, hfy⟩
      exact ⟨fun j ↦ f j.val, ⟨f, hf, fun _ ↦ rfl⟩, hfy⟩
  refine le_antisymm ?_ ?_
  · let Φ : ((Fin m → F) → F) →ₗ[F] ((Fin (m - u) → F) → F) :=
      { toFun := fun g t ↦ g (rmSubcubeEquiv F hum t).val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hle : reedMullerCode F (u : ℤ) m ≤ (reedMullerCode F (u : ℤ) (m - u)).comap Φ := by
      rw [reedMullerCode_def, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [Finset.mem_coe, mem_reducedExponentsLE_iff, ← Nat.cast_sum] at hi
      let i' : Fin (m - u) → ℕ := fun k ↦ i (tailIndexEquiv hum k).val
      have hphi : Φ (monomialFun F i) = monomialFun F i' := by
        ext t
        dsimp [Φ]
        rw [monomialFun_apply, monomialFun_apply,
          ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m ↦ j.val < u)]
        have hones :
            (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < u),
                ((rmSubcubeEquiv F hum t).val j) ^ i j) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by
            have hjlt : j.val < u := (Finset.mem_filter.mp hj).2
            rw [rmSubcubeEquiv_apply]
            simp [hjlt]
        have htail :
            (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.val < u),
                ((rmSubcubeEquiv F hum t).val j) ^ i j) =
              ∏ k : Fin (m - u), t k ^ i' k := by
          rw [Finset.prod_subtype (Finset.univ.filter fun j : Fin m ↦ ¬ j.val < u)
            (p := fun j : Fin m ↦ ¬ j.val < u) (fun j ↦ by simp)]
          refine Fintype.prod_equiv (tailIndexEquiv hum).symm _ _ fun j ↦ ?_
          have hjnot : ¬ j.val.val < u := j.property
          rw [rmSubcubeEquiv_apply]
          simp only [hjnot, ↓reduceDIte]
          exact congrArg₂ (· ^ ·) rfl
            (congrArg i (Subtype.ext_iff.mp ((tailIndexEquiv hum).apply_symm_apply j)).symm)
        rw [hones, one_mul, htail]
      change Φ (monomialFun F i) ∈ reedMullerCode F (u : ℤ) (m - u)
      rw [hphi]
      refine monomialFun_mem_reedMullerCode F
        (mem_reducedExponents_iff.mpr fun k ↦ hi.1 _) ?_
      have hsum_le : ∑ k : Fin (m - u), i' k ≤ ∑ j : Fin m, i j := by
        have htail_sum : ∑ k : Fin (m - u), i' k =
            ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.val < u), i j := by
          rw [Finset.sum_subtype (Finset.univ.filter fun j : Fin m ↦ ¬ j.val < u)
            (p := fun j : Fin m ↦ ¬ j.val < u) (fun j ↦ by simp)]
          exact Fintype.sum_equiv (tailIndexEquiv hum) _ _ fun _ ↦ rfl
        rw [htail_sum]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      rw [← Nat.cast_sum]
      have _hi_sum := hi.2
      omega
    intro y hy
    obtain ⟨f, hf, hfy⟩ := (hmem_iff y).mp hy
    have hy_eq : y = Φ f := funext fun t ↦ (hfy t).symm
    rw [hy_eq]
    exact hle hf
  · rw [reedMullerCode_def, Submodule.span_le]
    rintro _ ⟨i', hi', rfl⟩
    rw [Finset.mem_coe, mem_reducedExponentsLE_iff, ← Nat.cast_sum] at hi'
    rw [SetLike.mem_coe, hmem_iff]
    let i : Fin m → ℕ := fun j ↦ if h : j.val < u then 0 else i' ⟨j.val - u, by omega⟩
    have hi_red : i ∈ reducedExponents (Fintype.card F) m := by
      rw [mem_reducedExponents_iff]
      intro j
      dsimp [i]
      split_ifs with hj
      · exact Fintype.card_pos
      · exact hi'.1 _
    have hi_sum : ∑ j : Fin m, i j = ∑ k : Fin (m - u), i' k := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j.val < u)]
      have hzero : (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < u), i j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjlt : j.val < u := (Finset.mem_filter.mp hj).2
          simp [i, hjlt]
      have htail :
          (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.val < u), i j) =
            ∑ k : Fin (m - u), i' k := by
        rw [Finset.sum_subtype (Finset.univ.filter fun j : Fin m ↦ ¬ j.val < u)
          (p := fun j : Fin m ↦ ¬ j.val < u) (fun j ↦ by simp)]
        refine Fintype.sum_equiv (tailIndexEquiv hum).symm _ _ fun j ↦ ?_
        have hjnot : ¬ j.val.val < u := j.property
        simp [i, hjnot, tailIndexEquiv]
      rw [hzero, zero_add, htail]
    have hi_mem : monomialFun F i ∈ reedMullerCode F (u : ℤ) m := by
      refine monomialFun_mem_reedMullerCode F hi_red ?_
      rw [← Nat.cast_sum]
      have _hi'_sum := hi'.2
      omega
    refine ⟨monomialFun F i, hi_mem, fun t ↦ ?_⟩
    rw [monomialFun_apply, monomialFun_apply,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m ↦ j.val < u)]
    have hones :
        (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < u),
            ((rmSubcubeEquiv F hum t).val j) ^ i j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hjlt : j.val < u := (Finset.mem_filter.mp hj).2
        simp [i, hjlt]
    have htail :
        (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.val < u),
            ((rmSubcubeEquiv F hum t).val j) ^ i j) =
          ∏ k : Fin (m - u), t k ^ i' k := by
      rw [Finset.prod_subtype (Finset.univ.filter fun j : Fin m ↦ ¬ j.val < u)
        (p := fun j : Fin m ↦ ¬ j.val < u) (fun j ↦ by simp)]
      refine Fintype.prod_equiv (tailIndexEquiv hum).symm _ _ fun j ↦ ?_
      have hjnot : ¬ j.val.val < u := j.property
      rw [rmSubcubeEquiv_apply]
      simp [i, hjnot, tailIndexEquiv]
    rw [hones, one_mul, htail]

/-- Over a binary finite field ($|F| = 2$), for $u \le m$ the dimension of
`puncture (reedMullerCode F (u : ℤ) m) (rmSubcube F u m)` equals
$\sum_{t = 0}^{u} \binom{m - u}{t}$. -/
theorem finrank_puncture_reedMullerCode_rmSubcube {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {u m : ℕ} (hum : u ≤ m) :
    Module.finrank F (puncture (reedMullerCode F (u : ℤ) m) (rmSubcube F u m)) =
      ∑ t ∈ Finset.range (u + 1), Nat.choose (m - u) t := by
  rw [← finrank_reindex _ (rmSubcubeEquiv F hum), reindex_puncture_reedMullerCode_rmSubcube F hum,
    finrank_reedMullerCode_eq_sum_choose hF]

end SubcubePuncturing

/-! ### 4. Concrete binary witnesses -/

section ConcreteWitnesses

/-- Concrete binary witness: `reedMullerCode (ZMod 2) 1 2` has minimum Hamming distance $2$. -/
theorem hammingMinDist_reedMullerCode_zmod_two_one_two :
    (reedMullerCode (ZMod 2) 1 2 : Set ((Fin 2 → ZMod 2) → ZMod 2)).hammingMinDist = 2 := by
  simpa using hammingMinDist_reedMullerCode (F := ZMod 2) (ZMod.card 2) (u := 1) (m := 2) (by omega)

/-- Concrete binary witness: `reedMullerCode (ZMod 2) 1 3` has dimension $4$. -/
theorem finrank_reedMullerCode_zmod_two_one_three :
    Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) 1 3) = 4 := by
  have h := finrank_reedMullerCode_eq_sum_choose (F := ZMod 2) (ZMod.card 2) 1 3
  norm_num [Finset.sum_range_succ] at h
  simpa using h

/-- Concrete binary witness: `reedMullerCode (ZMod 2) 1 3` has minimum Hamming distance $4$. -/
theorem hammingMinDist_reedMullerCode_zmod_two_one_three :
    (reedMullerCode (ZMod 2) 1 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)).hammingMinDist = 4 := by
  simpa using hammingMinDist_reedMullerCode (F := ZMod 2) (ZMod.card 2) (u := 1) (m := 3) (by omega)

/-- Concrete binary witness: puncturing `reedMullerCode (ZMod 2) 1 3` to `rmSubcube (ZMod 2) 1 3`
gives a $3$-dimensional code (isomorphic to `reedMullerCode (ZMod 2) 1 2`). -/
theorem finrank_puncture_reedMullerCode_rmSubcube_zmod_two_one_three :
    Module.finrank (ZMod 2)
      (puncture (reedMullerCode (ZMod 2) 1 3) (rmSubcube (ZMod 2) 1 3)) = 3 := by
  have h := finrank_puncture_reedMullerCode_rmSubcube (F := ZMod 2) (ZMod.card 2)
    (u := 1) (m := 3) (by omega)
  norm_num [Finset.sum_range_succ] at h
  simpa using h

/-- Concrete binary witness: `reedMullerCode (ZMod 2) 1 5` has dimension $6$. -/
theorem finrank_reedMullerCode_zmod_two_one_five :
    Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) 1 5) = 6 := by
  have h := finrank_reedMullerCode_eq_sum_choose (F := ZMod 2) (ZMod.card 2) 1 5
  norm_num [Finset.sum_range_succ] at h
  simpa using h

/-- Concrete binary witness: `reedMullerCode (ZMod 2) 1 5` has minimum Hamming distance $16$. -/
theorem hammingMinDist_reedMullerCode_zmod_two_one_five :
    (reedMullerCode (ZMod 2) 1 5 : Set ((Fin 5 → ZMod 2) → ZMod 2)).hammingMinDist = 16 := by
  simpa using hammingMinDist_reedMullerCode (F := ZMod 2) (ZMod.card 2) (u := 1) (m := 5) (by omega)

/-- Concrete binary witness: puncturing `reedMullerCode (ZMod 2) 1 5` to `rmSubcube (ZMod 2) 1 5`
gives a $5$-dimensional code (isomorphic to `reedMullerCode (ZMod 2) 1 4`). -/
theorem finrank_puncture_reedMullerCode_rmSubcube_zmod_two_one_five :
    Module.finrank (ZMod 2)
      (puncture (reedMullerCode (ZMod 2) 1 5) (rmSubcube (ZMod 2) 1 5)) = 5 := by
  have h := finrank_puncture_reedMullerCode_rmSubcube (F := ZMod 2) (ZMod.card 2)
    (u := 1) (m := 5) (by omega)
  norm_num [Finset.sum_range_succ] at h
  simpa using h

end ConcreteWitnesses

end InformationTheory.Coding

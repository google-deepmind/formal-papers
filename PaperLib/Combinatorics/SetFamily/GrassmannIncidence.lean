module

public import PaperLib.Combinatorics.SetFamily.GrassmannExtremal

import PaperLib.LinearAlgebra.Projectivization.FlagKneser

/-!
# Minimum Subspace Degrees, Harmonic Projections, Grassmann Incidence Eigenvalues, and EKR Rigidity

This module extends the Grassmann spectral framework (`GrassmannSpace` and `GrassmannExtremal`)
under standard Lean axioms with minimum $d$-degree double counting for subspace families,
orthogonal harmonic projections, $q$-Möbius kernel inversion, exact Gram inclusion eigenvalues for
$W_{i, k}^{\top} W_{i, k}$, and the complete characterization of equality in the vector-space
Erdős–Ko–Rado theorem:

1. **Minimum $d$-degree and double counting (`namespace Submodule`)**: `Submodule.subspaceDeg`
   and `Submodule.minDegreeAt` (totalized to `0` when $\dim_F V < d$), with threshold
   characterizations, attainment, $d = 0$ evaluation, and $q$-binomial double counting.
2. **Orthogonal harmonic projections and kernel lifts (`namespace Grassmann`)**: `harmonicProj`
   (orthogonal projection onto `harmonicSubspace F V k i`), Parseval identities, degree-0 norm,
   slice indicators (`sliceIndicator`), $q$-Möbius inversion of `inclOpAdj`, and the
   exact kernel characterization `mem_harmonicSubspace_succ_iff` of `harmonicSubspace F V k i`.
3. **Disjointness-inclusion decomposition and Gram inclusion eigenvalues (`namespace Grassmann`)**:
   alternating decomposition of `disjOp F V d d` into `inclOp F V i d ∘ inclOpAdj F V i d`,
   the $q$-Vandermonde identity, exact eigenvalues of `inclOp F V i k ∘ inclOpAdj F V i k` on
   `harmonicSubspace F V k j`, and the spectral expansion of `‖inclOpAdj F V i k v‖ ^ 2` and
   `⟪v, kneserOp F V k v⟫`.
4. **Vector-space EKR strict star equality rigidity (`namespace Submodule`)**:
   `natCard_eq_qBinom_pred_iff_exists_pointStar`, showing that for $1 \le k$ and
   $2k + 1 \le \dim_F V$, every pairwise non-disjoint family $\mathcal{F}$ of $k$-subspaces of
   cardinality $\binom{\dim_F V - 1}{k - 1}_q$ is a point star.
5. **Non-vacuity witnesses on `Fin 5 → ZMod 2`**: explicit evaluations of `Submodule.minDegreeAt`
   on a point star and the exact spectral actions of `Grassmann.kneserOp` and
   `Grassmann.inclOp ∘ Grassmann.inclOpAdj` on `harmonicSubspace (ZMod 2) (Fin 5 → ZMod 2) 2 1`.

## Main declarations

- `Submodule.subspaceDeg`, `Submodule.subspaceDeg_def`, `Submodule.minDegreeAt`,
  `Submodule.minDegreeAt_def`, `Submodule.minDegreeAt_eq_zero_of_finrank_lt`,
  `Submodule.minDegreeAt_le_subspaceDeg`, `Submodule.le_minDegreeAt_iff`,
  `Submodule.exists_subspaceDeg_eq_minDegreeAt`, `Submodule.minDegreeAt_le_iff`,
  `Submodule.minDegreeAt_zero`, `Submodule.sum_subspaceDeg_slice`,
  `Submodule.minDegreeAt_mul_qBinom_le_natCard_mul_qBinom`,
  `Submodule.lt_natCard_mul_qBinom_of_lt_minDegreeAt`.
- `Grassmann.harmonicProj`, `Grassmann.harmonicProj_def`, `Grassmann.harmonicProj_mem`,
  `Grassmann.harmonicProj_eq_of_mem`, `Grassmann.sum_harmonicProj_eq`,
  `Grassmann.norm_sq_eq_sum_harmonicProj`, `Grassmann.norm_sq_harmonicProj_zero`,
  `Grassmann.inclOp_one_apply`, `Grassmann.mem_inclSubspace_one_iff`,
  `Grassmann.sliceIndicator`, `Grassmann.sliceIndicator_def`, `Grassmann.sliceIndicator_apply`,
  `Grassmann.sum_sliceIndicator`, `Grassmann.norm_sq_sliceIndicator`,
  `Grassmann.inclOpAdj_sliceIndicator_apply`, `Grassmann.inner_sliceIndicator_kneserOp_eq_zero`,
  `Grassmann.inclOpAdj_eq_sum_inclOp_comp_disjOp`,
  `Grassmann.inclOp_mem_harmonicSubspace_of_ker`,
  `Grassmann.mem_harmonicSubspace_succ_exists_ker`, `Grassmann.mem_harmonicSubspace_succ_iff`.
- `Grassmann.disjOp_self_eq_sum_inclOp_comp_inclOpAdj`,
  `Grassmann.inner_disjOp_self_eq_sum_norm_sq_inclOpAdj`,
  `Grassmann.inclOp_comp_inclOpAdj_eq_zero_of_lt`,
  `Grassmann.inclOp_comp_inclOpAdj_apply_of_mem_harmonicSubspace`,
  `Grassmann.norm_sq_inclOpAdj_eq_sum_harmonicProj`,
  `Grassmann.inner_kneserOp_eq_sum_harmonicProj`.
- `Submodule.natCard_eq_qBinom_pred_iff_exists_pointStar`.
- `Submodule.minDegreeAt_witness_fin_five_zmod_two`,
  `Grassmann.kneserOp_inclOp_comp_inclOpAdj_witness_fin_five_zmod_two`.

## References

* Yunjing Shan, Junling Zhou, *$d$-Degree Erd\H{o}s-Ko-Rado theorem for finite vector spaces*,
  arXiv:2411.17985 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

private lemma card_filter_univ_eq_natCard {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] : (Finset.univ.filter P).card = Nat.card {x : α // P x} := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

/-! ### 1. Minimum `d`-degree for subspace families -/

namespace Submodule

section MinDegree

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- The `S`-degree of a subspace `S` in a subspace family `ℱ`: the number of members `A ∈ ℱ`
containing `S`. -/
noncomputable def subspaceDeg (ℱ : Set (Submodule F V)) (S : Submodule F V) : ℕ :=
  Nat.card {A : Submodule F V // A ∈ ℱ ∧ S ≤ A}

/-- Definitional unfolding of `Submodule.subspaceDeg`. -/
theorem subspaceDeg_def (ℱ : Set (Submodule F V)) (S : Submodule F V) :
    subspaceDeg ℱ S = Nat.card {A : Submodule F V // A ∈ ℱ ∧ S ≤ A} := rfl

end MinDegree

section MinDegreeFinite

/-- The minimum `d`-degree of a subspace family `ℱ` on `V` over a finite division ring `F`,
totalized to `0` when `Module.finrank F V < d`. -/
noncomputable def minDegreeAt (F : Type*) [DivisionRing F] [Finite F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (ℱ : Set (Submodule F V)) (d : ℕ) : ℕ :=
  if h : (Finset.univ : Finset (Grassmann.Slice F V d)).Nonempty then
    ((Finset.univ : Finset (Grassmann.Slice F V d)).image
      (fun S : Grassmann.Slice F V d ↦ subspaceDeg ℱ S.val)).min' (h.image _)
  else 0

/-- Definitional unfolding of `Submodule.minDegreeAt`. -/
theorem minDegreeAt_def (F : Type*) [DivisionRing F] [Finite F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (ℱ : Set (Submodule F V)) (d : ℕ) :
    minDegreeAt F ℱ d =
      if h : (Finset.univ : Finset (Grassmann.Slice F V d)).Nonempty then
        ((Finset.univ : Finset (Grassmann.Slice F V d)).image
          (fun S : Grassmann.Slice F V d ↦ subspaceDeg ℱ S.val)).min' (h.image _)
      else 0 := rfl

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

private lemma slice_univ_nonempty {d : ℕ} (hd : d ≤ Module.finrank F V) :
    (Finset.univ : Finset (Grassmann.Slice F V d)).Nonempty := by
  obtain ⟨S, -, hS⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) (by simpa using hd)
  exact ⟨⟨S, hS⟩, Finset.mem_univ _⟩

/-- Totalized-value guard: when `Module.finrank F V < d`, `minDegreeAt F ℱ d = 0`. -/
theorem minDegreeAt_eq_zero_of_finrank_lt (ℱ : Set (Submodule F V)) {d : ℕ}
    (hd : Module.finrank F V < d) : minDegreeAt F ℱ d = 0 := by
  have hnot : ¬ (Finset.univ : Finset (Grassmann.Slice F V d)).Nonempty := by
    rintro ⟨S, -⟩
    have hle : Module.finrank F S.val ≤ Module.finrank F V := Submodule.finrank_le S.val
    rw [S.property] at hle
    omega
  rw [minDegreeAt_def, dite_eq_right hnot]

/-- For every `d`-element subspace `S`, `minDegreeAt F ℱ d ≤ subspaceDeg ℱ S`. -/
theorem minDegreeAt_le_subspaceDeg (ℱ : Set (Submodule F V)) {S : Submodule F V} {d : ℕ}
    (hS : Module.finrank F S = d) : minDegreeAt F ℱ d ≤ subspaceDeg ℱ S := by
  let S' : Grassmann.Slice F V d := ⟨S, hS⟩
  have hne : (Finset.univ : Finset (Grassmann.Slice F V d)).Nonempty := ⟨S', Finset.mem_univ _⟩
  rw [minDegreeAt_def, dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ S'))

/-- Lower-bound characterization of `minDegreeAt F ℱ d` when `d ≤ Module.finrank F V`. -/
theorem le_minDegreeAt_iff {ℱ : Set (Submodule F V)} {d m : ℕ}
    (hd : d ≤ Module.finrank F V) :
    m ≤ minDegreeAt F ℱ d ↔ ∀ S : Submodule F V, Module.finrank F S = d → m ≤ subspaceDeg ℱ S := by
  constructor
  · intro h S hS
    exact h.trans (minDegreeAt_le_subspaceDeg ℱ hS)
  · intro h
    have hne := slice_univ_nonempty (F := F) (V := V) hd
    rw [minDegreeAt_def, dite_eq_left hne, Finset.le_min'_iff]
    rintro _ hmem
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hmem
    exact h S.val S.property

/-- Whenever `d ≤ Module.finrank F V`, `minDegreeAt F ℱ d` is attained by some `d`-subspace `S`. -/
theorem exists_subspaceDeg_eq_minDegreeAt (ℱ : Set (Submodule F V)) {d : ℕ}
    (hd : d ≤ Module.finrank F V) :
    ∃ S : Submodule F V, Module.finrank F S = d ∧ subspaceDeg ℱ S = minDegreeAt F ℱ d := by
  have hne := slice_univ_nonempty (F := F) (V := V) hd
  rw [minDegreeAt_def, dite_eq_left hne]
  obtain ⟨S, -, hSeq⟩ := Finset.mem_image.mp
    (Finset.min'_mem _ (hne.image (fun S : Grassmann.Slice F V d ↦ subspaceDeg ℱ S.val)))
  exact ⟨S.val, S.property, hSeq⟩

/-- Upper-bound characterization of `minDegreeAt F ℱ d` when `d ≤ Module.finrank F V`. -/
theorem minDegreeAt_le_iff {ℱ : Set (Submodule F V)} {d m : ℕ}
    (hd : d ≤ Module.finrank F V) :
    minDegreeAt F ℱ d ≤ m ↔ ∃ S : Submodule F V, Module.finrank F S = d ∧ subspaceDeg ℱ S ≤ m := by
  constructor
  · intro hle
    obtain ⟨S, hS, hSeq⟩ := exists_subspaceDeg_eq_minDegreeAt ℱ hd
    exact ⟨S, hS, hSeq.trans_le hle⟩
  · rintro ⟨S, hS, hle⟩
    exact (minDegreeAt_le_subspaceDeg ℱ hS).trans hle

/-- The minimum `0`-degree of `ℱ` is `Nat.card ℱ`. -/
@[simp]
theorem minDegreeAt_zero (ℱ : Set (Submodule F V)) : minDegreeAt F ℱ 0 = Nat.card ℱ := by
  apply le_antisymm
  · rw [minDegreeAt_le_iff (Nat.zero_le _)]
    refine ⟨⊥, finrank_bot F V, le_of_eq ?_⟩
    rw [subspaceDeg_def]
    exact Nat.card_congr
      { toFun := fun A ↦ ⟨A.val, A.property.1⟩, invFun := fun A ↦ ⟨A.val, A.property, bot_le⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  · rw [le_minDegreeAt_iff (Nat.zero_le _)]
    intro S hS
    rw [Submodule.finrank_eq_zero.mp hS, subspaceDeg_def]
    exact le_of_eq (Nat.card_congr
      { toFun := fun A ↦ ⟨A.val, A.property, bot_le⟩, invFun := fun A ↦ ⟨A.val, A.property.1⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })

/-- Double counting of `d`-degrees for a `k`-dimensional family `ℱ`:
`∑ S : Grassmann.Slice F V d, subspaceDeg ℱ S.1 = qBinom (Nat.card F) k d * Nat.card ℱ`. -/
theorem sum_subspaceDeg_slice {ℱ : Set (Submodule F V)} {k d : ℕ}
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k) :
    ∑ S : Grassmann.Slice F V d, subspaceDeg ℱ S.val = qBinom (Nat.card F) k d * Nat.card ℱ := by
  have : Finite V := Module.finite_of_finite F
  have : Fintype ↥ℱ := Fintype.ofFinite ↥ℱ
  classical
  have hterm : ∀ S : Grassmann.Slice F V d,
      subspaceDeg ℱ S.val = ∑ A : ↥ℱ, if S.val ≤ A.val then 1 else 0 := fun S ↦ by
    rw [subspaceDeg_def, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩, invFun :=
          fun y ↦ ⟨y.val.val, y.val.property, y.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ A : ↥ℱ,
      (∑ S : Grassmann.Slice F V d, if S.val ≤ A.val then 1 else 0) = qBinom (Nat.card F) k d := by
    intro A
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      card_filter_univ_eq_natCard]
    have hcard : Nat.card {S : Grassmann.Slice F V d // S.val ≤ A.val} =
        Nat.card {S : Submodule F V // S ≤ A.val ∧ Module.finrank F S = d} :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨x.val.val, x.property, x.val.property⟩, invFun :=
            fun y ↦ ⟨⟨y.val, y.property.2⟩, y.property.1⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [hcard, Submodule.natCard_le_and_finrank_eq A.val d, hℱ A.val A.property]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    mul_comm]

/-- Double-counting lower bound: for any `k`-dimensional family `ℱ` and `d : ℕ`,
`minDegreeAt F ℱ d * qBinom (Nat.card F) (Module.finrank F V) d ≤ qBinom (Nat.card F) k d *
Nat.card ℱ`. -/
theorem minDegreeAt_mul_qBinom_le_natCard_mul_qBinom {ℱ : Set (Submodule F V)} {k d : ℕ}
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k) :
    minDegreeAt F ℱ d * qBinom (Nat.card F) (Module.finrank F V) d ≤
      qBinom (Nat.card F) k d * Nat.card ℱ := by
  rcases le_or_gt d (Module.finrank F V) with hd | hd
  · have hle := (le_minDegreeAt_iff (ℱ := ℱ) hd).mp le_rfl
    calc
      minDegreeAt F ℱ d * qBinom (Nat.card F) (Module.finrank F V) d
        = ∑ _S : Grassmann.Slice F V d, minDegreeAt F ℱ d := by
          rw [Finset.sum_const, Finset.card_univ, Grassmann.card_slice, smul_eq_mul, mul_comm]
      _ ≤ ∑ S : Grassmann.Slice F V d, subspaceDeg ℱ S.val :=
          Finset.sum_le_sum fun S _ ↦ hle S.val S.property
      _ = qBinom (Nat.card F) k d * Nat.card ℱ := sum_subspaceDeg_slice hℱ
  · rw [minDegreeAt_eq_zero_of_finrank_lt ℱ hd, zero_mul]
    exact Nat.zero_le _

/-- Strict double-counting bound: if `m < minDegreeAt F ℱ d` and every member of `ℱ` has
`finrank` `k`, then
`m * qBinom (Nat.card F) (Module.finrank F V) d < qBinom (Nat.card F) k d * Nat.card ℱ`. -/
theorem lt_natCard_mul_qBinom_of_lt_minDegreeAt {ℱ : Set (Submodule F V)} {k d m : ℕ}
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k) (hm : m < minDegreeAt F ℱ d) :
    m * qBinom (Nat.card F) (Module.finrank F V) d < qBinom (Nat.card F) k d * Nat.card ℱ := by
  have hd : d ≤ Module.finrank F V := by
    by_contra hnot
    have h0 := minDegreeAt_eq_zero_of_finrank_lt ℱ (not_le.mp hnot)
    omega
  exact (Nat.mul_lt_mul_of_pos_right hm (Nat.qBinom_pos (Nat.card F) hd)).trans_le
    (minDegreeAt_mul_qBinom_le_natCard_mul_qBinom hℱ)

end MinDegreeFinite

end Submodule

/-! ### 2. Orthogonal harmonic projections and kernel lifts -/

namespace Grassmann

open Finset
open scoped RealInnerProductSpace

section HarmonicProjAndIndicators

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Orthogonal projection `Space F V k →ₗ[ℝ] Space F V k` onto the `i`-th harmonic subspace
`harmonicSubspace F V k i`. -/
noncomputable def harmonicProj (k i : ℕ) : Space F V k →ₗ[ℝ] Space F V k :=
  (harmonicSubspace F V k i).starProjection.toLinearMap

/-- Definitional unfolding of `Grassmann.harmonicProj`. -/
theorem harmonicProj_def (k i : ℕ) :
    harmonicProj (F := F) (V := V) k i = (harmonicSubspace F V k i).starProjection.toLinearMap :=
  rfl

/-- The image of `harmonicProj k i` lies in `harmonicSubspace F V k i`. -/
theorem harmonicProj_mem (k i : ℕ) (v : Space F V k) :
    harmonicProj k i v ∈ harmonicSubspace F V k i :=
  Submodule.starProjection_apply_mem _ v

/-- `harmonicProj k i` acts as the identity on `harmonicSubspace F V k i` and annihilates
`harmonicSubspace F V k j` for `j ≠ i` (`i, j ≤ k`). -/
theorem harmonicProj_eq_of_mem {k i j : ℕ} (hik : i ≤ k) (hjk : j ≤ k) {v : Space F V k}
    (hv : v ∈ harmonicSubspace F V k j) :
    harmonicProj k i v = if i = j then v else 0 := by
  rw [harmonicProj_def, ContinuousLinearMap.coe_coe]
  split_ifs with hij
  · subst hij
    exact Submodule.starProjection_eq_self_iff.mpr hv
  · have hmem : (harmonicSubspace F V k i).starProjection v ∈
        harmonicSubspace F V k i ⊓ (harmonicSubspace F V k i)ᗮ := by
      refine ⟨Submodule.starProjection_apply_mem _ v, ?_⟩
      have hv_orth : v ∈ (harmonicSubspace F V k i)ᗮ := fun x hx ↦
        harmonicSubspace_orthogonal hik hjk hij hx hv
      have hsub := Submodule.sub_starProjection_mem_orthogonal (K := harmonicSubspace F V k i) v
      simpa using Submodule.sub_mem _ hv_orth hsub
    rwa [Submodule.inf_orthogonal_eq_bot] at hmem

/-- Every vector in `Space F V k` equals the sum of its orthogonal harmonic projections over
`0..k`. -/
theorem sum_harmonicProj_eq (k : ℕ) (v : Space F V k) :
    ∑ i ∈ range (k + 1), harmonicProj k i v = v := by
  obtain ⟨f, hfV, hfsum, -⟩ := exists_decomp_space k v
  have hsum : v = ∑ i ∈ range (k + 1), f ⟨i % (k + 1), Nat.mod_lt i (Nat.succ_pos k)⟩ := by
    rw [hfsum, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ ↦ by simp [Nat.mod_eq_of_lt i.isLt]
  have hproj : ∀ i ∈ range (k + 1), harmonicProj k i v =
      f ⟨i % (k + 1), Nat.mod_lt i (Nat.succ_pos k)⟩ := fun i hi ↦ by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    conv_lhs => rw [hsum]
    rw [map_sum, sum_eq_single i]
    · have hmod := hfV ⟨i % (k + 1), Nat.mod_lt i (Nat.succ_pos k)⟩
      have hval : (⟨i % (k + 1), Nat.mod_lt i (Nat.succ_pos k)⟩ : Fin (k + 1)).val = i :=
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le hik)
      rw [hval] at hmod
      rw [harmonicProj_eq_of_mem hik hik hmod, ite_eq_left rfl]
    · intro j hj hji
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hmod := hfV ⟨j % (k + 1), Nat.mod_lt j (Nat.succ_pos k)⟩
      have hval : (⟨j % (k + 1), Nat.mod_lt j (Nat.succ_pos k)⟩ : Fin (k + 1)).val = j :=
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le hjk)
      rw [hval] at hmod
      rw [harmonicProj_eq_of_mem hik hjk hmod, ite_eq_right (Ne.symm hji)]
    · intro h; exact absurd hi h
  rw [sum_congr rfl hproj, ← hsum]

/-- Parseval identity for the orthogonal harmonic decomposition in `Space F V k`. -/
theorem norm_sq_eq_sum_harmonicProj (k : ℕ) (v : Space F V k) :
    ‖v‖ ^ 2 = ∑ i ∈ range (k + 1), ‖harmonicProj k i v‖ ^ 2 := by
  have hsum : v = ∑ i : Fin (k + 1), harmonicProj k i.val v := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ harmonicProj k i v)]
    exact (sum_harmonicProj_eq k v).symm
  rw [norm_sq_eq_sum_of_decomp (h := fun i ↦ harmonicProj k i.val v)
      (fun i ↦ harmonicProj_mem k i.val v) hsum,
    Fin.sum_univ_eq_sum_range (fun i ↦ ‖harmonicProj k i v‖ ^ 2)]

/-- Exact squared-norm formula for the degree-`0` harmonic projection when
`k ≤ Module.finrank F V`. -/
theorem norm_sq_harmonicProj_zero {k : ℕ} (hkV : k ≤ Module.finrank F V) (v : Space F V k) :
    ‖harmonicProj k 0 v‖ ^ 2 =
      (∑ A : Slice F V k, v A) ^ 2 / (qBinom (Nat.card F) (Module.finrank F V) k : ℝ) := by
  have hsum : v = ∑ i : Fin (k + 1), harmonicProj k i.val v := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ harmonicProj k i v)]
    exact (sum_harmonicProj_eq k v).symm
  have h0 := norm_sq_harmonic_zero hkV (g := v) (h := fun i ↦ harmonicProj k i.val v)
    (fun i ↦ harmonicProj_mem k i.val v) hsum
  simp only [Fin.val_zero] at h0
  exact h0

/-- Coordinate evaluation of `inclOp F V 1 k`. -/
theorem inclOp_one_apply (k : ℕ) (f : Space F V 1) (A : Slice F V k) :
    inclOp F V 1 k f A =
      ∑ L : Slice F V 1, @ite ℝ (L.val ≤ A.val) (Classical.propDecidable _) (f L) 0 :=
  inclOp_apply F V 1 k f A

/-- Explicit characterization of membership in the line-inclusion subspace
`inclSubspace F V k 1`. -/
theorem mem_inclSubspace_one_iff {k : ℕ} {g : Space F V k} :
    g ∈ inclSubspace F V k 1 ↔ ∃ w : Slice F V 1 → ℝ,
      ∀ A : Slice F V k,
        g A = ∑ L : Slice F V 1, @ite ℝ (L.val ≤ A.val) (Classical.propDecidable _) (w L) 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun L ↦ f L, fun A ↦ inclOp_one_apply k f A⟩
  · rintro ⟨w, hw⟩
    refine ⟨WithLp.toLp 2 w, ?_⟩
    ext A
    rw [inclOp_one_apply, hw A]

end HarmonicProjAndIndicators

section SliceIndicatorMin

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Indicator vector of a subspace family `ℱ` on the `k`-th Grassmann slice `Slice F V k`. -/
noncomputable def sliceIndicator (k : ℕ) (ℱ : Set (Submodule F V)) : Space F V k :=
  WithLp.toLp 2 fun A ↦ @ite ℝ (A.val ∈ ℱ) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `Grassmann.sliceIndicator`. -/
theorem sliceIndicator_def (k : ℕ) (ℱ : Set (Submodule F V)) :
    sliceIndicator (F := F) (V := V) k ℱ =
      WithLp.toLp 2 fun A ↦ @ite ℝ (A.val ∈ ℱ) (Classical.propDecidable _) 1 0 := rfl

/-- Coordinatewise evaluation of `Grassmann.sliceIndicator`. -/
@[simp, grind =]
theorem sliceIndicator_apply (k : ℕ) (ℱ : Set (Submodule F V)) (A : Slice F V k) :
    sliceIndicator k ℱ A = @ite ℝ (A.val ∈ ℱ) (Classical.propDecidable _) 1 0 := rfl

end SliceIndicatorMin

section SliceIndicatorFinite

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Total coordinate sum of `sliceIndicator k ℱ` for a `k`-dimensional family `ℱ`. -/
theorem sum_sliceIndicator {k : ℕ} {ℱ : Set (Submodule F V)}
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k) :
    ∑ A : Slice F V k, sliceIndicator k ℱ A = (Nat.card ℱ : ℝ) := by
  classical
  change ∑ A : Slice F V k, (if A.val ∈ ℱ then (1 : ℝ) else 0) = _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_filter_univ_eq_natCard]
  exact congr_arg Nat.cast (Nat.card_congr
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩, invFun :=
        fun y ↦ ⟨⟨y.val, hℱ y.val y.property⟩, y.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })

/-- Squared Euclidean norm of `sliceIndicator k ℱ` for a `k`-dimensional family `ℱ`. -/
theorem norm_sq_sliceIndicator {k : ℕ} {ℱ : Set (Submodule F V)}
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k) :
    ‖sliceIndicator k ℱ‖ ^ 2 = (Nat.card ℱ : ℝ) := by
  classical
  rw [← real_inner_self_eq_norm_sq, inner_space_eq, ← sum_sliceIndicator hℱ]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [sliceIndicator_apply]
  change (if A.val ∈ ℱ then (1 : ℝ) else 0) * (if A.val ∈ ℱ then 1 else 0) =
      if A.val ∈ ℱ then 1 else 0
  by_cases h : A.val ∈ ℱ <;> simp [h]

/-- Applying `inclOpAdj F V d k` to `sliceIndicator k ℱ` evaluates to the `S`-degree
`Submodule.subspaceDeg ℱ S.1`. -/
theorem inclOpAdj_sliceIndicator_apply {d k : ℕ} {ℱ : Set (Submodule F V)}
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k) (S : Slice F V d) :
    inclOpAdj F V d k (sliceIndicator k ℱ) S = (Submodule.subspaceDeg ℱ S.val : ℝ) := by
  classical
  rw [inclOpAdj_apply]
  have hterm : ∀ A : Slice F V k,
      @ite ℝ (S.val ≤ A.val) (Classical.propDecidable _) (sliceIndicator k ℱ A) 0 =
        if A.val ∈ ℱ ∧ S.val ≤ A.val then (1 : ℝ) else 0 := fun A ↦ by
    rw [sliceIndicator_apply]
    by_cases hSA : S.val ≤ A.val <;> by_cases hA : A.val ∈ ℱ <;> simp [hSA, hA]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_filter_univ_eq_natCard, Submodule.subspaceDeg_def]
  exact congr_arg Nat.cast (Nat.card_congr
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩, invFun :=
        fun y ↦ ⟨⟨y.val, hℱ y.val y.property.1⟩, y.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })

/-- For any pairwise non-disjoint family `ℱ`, the $q$-Kneser quadratic form vanishes on
`sliceIndicator k ℱ`. -/
theorem inner_sliceIndicator_kneserOp_eq_zero {k : ℕ} {ℱ : Set (Submodule F V)}
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ¬ Disjoint A₁ A₂) :
    ⟪sliceIndicator k ℱ, kneserOp F V k (sliceIndicator k ℱ)⟫ = 0 := by
  classical
  rw [inner_space_eq]
  refine sum_eq_zero fun A _ ↦ ?_
  rw [sliceIndicator_apply, kneserOp_apply]
  by_cases hA : A.val ∈ ℱ
  · suffices hsum : ∑ B : Slice F V k,
        @ite ℝ (Disjoint A.val B.val) (Classical.propDecidable _) (sliceIndicator k ℱ B) 0 = 0 by
      rw [hsum, mul_zero]
    refine sum_eq_zero fun B _ ↦ ?_
    rw [sliceIndicator_apply]
    by_cases hB : B.val ∈ ℱ
    · have hnd : ¬ Disjoint A.val B.val := hInt A.val hA B.val hB
      simp [hnd]
    · simp [hB]
  · simp [hA]

end SliceIndicatorFinite

section MobiusAndKernelLift

private lemma space_sum_apply {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {ι : Type*} {k : ℕ} (s : Finset ι) (v : ι → Space F V k) (A : Slice F V k) :
    (∑ j ∈ s, v j) A = ∑ j ∈ s, v j A := by
  classical
  induction s using Finset.induction_on with | empty => rfl | insert _ _ hj ih => simp [hj, ih]

private theorem cauchy_qBinom_prod_eq_sum {R : Type*} [CommRing R] (q x : R) (s : ℕ) :
    ∑ m ∈ range (s + 1), (-1 : R) ^ m * q ^ (m.choose 2) * qBinom q s m * x ^ m =
      ∏ a ∈ range s, (1 - q ^ a * x) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [prod_range_succ, ← ih, mul_sub, mul_one]
    have hshift :
        (∑ m ∈ range (s + 1), (-1 : R) ^ m * q ^ (m.choose 2) * qBinom q s m * x ^ m) *
          (q ^ s * x) =
          ∑ m ∈ range (s + 1),
            (-1 : R) ^ m * q ^ (m.choose 2 + s) * qBinom q s m * x ^ (m + 1) := by
      rw [sum_mul]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [pow_add, pow_succ]
      ring
    have hc0 : Nat.choose 0 2 = 0 := rfl
    rw [hshift, sum_range_succ']
    simp only [pow_zero, hc0, qBinom_zero_right, mul_one]
    nth_rw 2 [sum_range_succ']
    simp only [pow_zero, hc0, qBinom_zero_right, mul_one]; rw [add_sub_right_comm]; congr 1
    have hlast : (-1 : R) ^ (s + 1) * q ^ ((s + 1).choose 2) * qBinom q (s + 1) (s + 1) *
        x ^ (s + 1) =
        -((-1 : R) ^ s * q ^ (s.choose 2 + s) * qBinom q s s * x ^ (s + 1)) := by
      have hch : (s + 1).choose 2 = s.choose 2 + s := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [qBinom_self, qBinom_self, hch, pow_succ (-1 : R)]; ring
    have hmid : ∑ m ∈ range s,
          (-1 : R) ^ (m + 1) * q ^ ((m + 1).choose 2) * qBinom q (s + 1) (m + 1) * x ^ (m + 1) =
          ∑ m ∈ range s,
            ((-1 : R) ^ (m + 1) * q ^ ((m + 1).choose 2) * qBinom q s (m + 1) * x ^ (m + 1) -
              (-1 : R) ^ m * q ^ (m.choose 2 + s) * qBinom q s m * x ^ (m + 1)) := by
      refine sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < s := mem_range.mp hm
      have hch : (m + 1).choose 2 = m.choose 2 + m := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hqpow : q ^ (m.choose 2 + m) * q ^ (s - m) = q ^ (m.choose 2 + s) := by
        rw [← pow_add, show m.choose 2 + m + (s - m) = m.choose 2 + s by omega]
      rw [qBinom_succ_succ_dual q s m, hch, pow_succ (-1 : R)]
      linear_combination -((-1 : R) ^ m * qBinom q s m * x ^ (m + 1)) * hqpow
    rw [sum_range_succ, hlast, hmid, sum_sub_distrib, sum_range_succ]; ring

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

private lemma sum_qMobius_inclOpAdj_aux {q i t : ℕ} (hq : 2 ≤ q) (hti : t ≤ i) :
    ∑ m ∈ range (i + 1),
      ((-1 : ℝ) ^ m * (q : ℝ) ^ ((m + 1).choose 2) / (q : ℝ) ^ (m * i)) *
        ((qBinom q (i - t) m : ℝ) * (q : ℝ) ^ (t * m)) = if t = i then 1 else 0 := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  set s := i - t
  rw [← sum_subset (range_mono (by omega : s + 1 ≤ i + 1)) (fun m _ hms ↦ by
    have hsm : s < m := by rw [mem_range] at hms; omega
    rw [← qBinom_natCast (R := ℝ), qBinom_eq_zero_of_lt q hsm, Nat.cast_zero, zero_mul, mul_zero])]
  rcases eq_or_ne s 0 with hs0 | hsne
  · rw [hs0, sum_range_one]; simp [show t = i by omega]
  · rw [ite_eq_right (by omega : t ≠ i)]
    have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hsne
    have hprod := cauchy_qBinom_prod_eq_sum (q : ℝ) (((q : ℝ) ^ (s - 1))⁻¹) s
    have hzero : ∏ a ∈ range s, (1 - (q : ℝ) ^ a * ((q : ℝ) ^ (s - 1))⁻¹) = 0 :=
      prod_eq_zero (mem_range.mpr (by omega : s - 1 < s))
        (by rw [mul_inv_cancel₀ (pow_ne_zero _ hq0), sub_self])
    rw [hzero] at hprod; rw [← hprod]
    refine sum_congr rfl fun m _ ↦ ?_
    have hch : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hm_i : m * i = m * t + m * s := by rw [← mul_add, show t + s = i by omega]
    have hm_s : m * s = m + m * (s - 1) := by
      have : s = 1 + (s - 1) := by omega
      conv_lhs => rw [this, mul_add, mul_one]
    have hpow_inv : (((q : ℝ) ^ (s - 1))⁻¹) ^ m = ((q : ℝ) ^ (m * (s - 1)))⁻¹ := by
      rw [inv_pow, ← pow_mul, mul_comm (s - 1) m]
    rw [hch, pow_add, hm_i, pow_add, hm_s, pow_add, hpow_inv, mul_comm t m]; field_simp [hq0]

/-- Dual $q$-Möbius operator identity:
`inclOpAdj F V i j g =`
`∑ m ∈ range (i + 1), ((-1)^m q^{\binom{m+1}{2}} / q^{mi}) • (D_{m,i} ∘ K_{m,j}) g`. -/
theorem inclOpAdj_eq_sum_inclOp_comp_disjOp (i j : ℕ) (g : Space F V j) :
    inclOpAdj F V i j g = ∑ m ∈ range (i + 1),
      ((-1 : ℝ) ^ m * (Nat.card F : ℝ) ^ ((m + 1).choose 2) /
        (Nat.card F : ℝ) ^ (m * i)) •
        inclOp F V m i (disjOp F V m j g) := by
  classical
  have hq2 : 2 ≤ Nat.card F := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  ext R
  rw [inclOpAdj_apply, space_sum_apply]
  have hrhs : ∀ m ∈ range (i + 1),
      (((-1 : ℝ) ^ m * (Nat.card F : ℝ) ^ ((m + 1).choose 2) /
          (Nat.card F : ℝ) ^ (m * i)) •
        inclOp F V m i (disjOp F V m j g)) R =
      ∑ A : Slice F V j,
        ((-1 : ℝ) ^ m * (Nat.card F : ℝ) ^ ((m + 1).choose 2) / (Nat.card F : ℝ) ^ (m * i)) *
          ((qBinom (Nat.card F) (i - Module.finrank F ↥(R.val ⊓ A.val)) m : ℝ) *
            (Nat.card F : ℝ) ^ (Module.finrank F ↥(R.val ⊓ A.val) * m)) * g A := by
    intro m _
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, inclOp_apply, disjOp_apply]
    have hswap : ∀ M : Slice F V m,
        @ite ℝ (M.val ≤ R.val) (Classical.propDecidable _)
          (∑ A : Slice F V j, @ite ℝ (Disjoint M.val A.val) (Classical.propDecidable _) (g A) 0) 0 =
          ∑ A : Slice F V j, if M.val ≤ R.val ∧ Disjoint M.val A.val then g A else 0 := fun M ↦ by
      by_cases hMR : M.val ≤ R.val <;> simp [hMR]
    simp_rw [hswap]; rw [sum_comm, mul_sum]; refine sum_congr rfl fun A _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_univ_eq_natCard]
    let W : Submodule F R.val := (R.val ⊓ A.val).comap R.val.subtype
    have hWdim : Module.finrank F W = Module.finrank F ↥(R.val ⊓ A.val) :=
      (Submodule.comapSubtypeEquivOfLe (inf_le_left : R.val ⊓ A.val ≤ R.val)).finrank_eq
    have hbij : Nat.card {M : Slice F V m // M.val ≤ R.val ∧ Disjoint M.val A.val} =
        Nat.card {U : Submodule F R.val //
          Module.finrank F U = Module.finrank F (⊥ : Submodule F R.val) + m ∧ U ⊓ W = ⊥} :=
      Nat.card_congr
        { toFun := fun M ↦ ⟨M.val.val.comap R.val.subtype, by
            rw [finrank_bot, zero_add]
            exact (Submodule.comapSubtypeEquivOfLe M.property.1).finrank_eq.trans M.val.property, by
            rw [Submodule.eq_bot_iff]; intro x hx
            exact Subtype.ext (M.property.2.le_bot ⟨hx.1, hx.2.2⟩)⟩
          invFun := fun U ↦ ⟨⟨U.val.map R.val.subtype, by
            have hdim : Module.finrank F U.val = m := by simpa using U.property.1
            exact (Submodule.equivMapOfInjective R.val.subtype
              R.val.injective_subtype U.val).symm.finrank_eq.trans hdim⟩,
            Submodule.map_subtype_le R.val U.val, by
            rw [disjoint_iff, Submodule.eq_bot_iff]
            rintro x ⟨⟨u, huU, rfl⟩, hxA⟩
            have huW : u ∈ U.val ⊓ W := ⟨huU, u.property, hxA⟩
            rw [U.property.2, Submodule.mem_bot] at huW; simp [huW]⟩
          left_inv := fun M ↦ Subtype.ext (Subtype.ext
            ((Submodule.map_comap_subtype R.val M.val.val).trans (inf_eq_right.mpr M.property.1)))
          right_inv := fun U ↦ Subtype.ext
            (Submodule.comap_map_eq_of_injective R.val.injective_subtype U.val) }
    rw [hbij, Submodule.natCard_finrank_eq_add_and_inf_eq W ⊥ bot_le m, finrank_bot,
      Nat.sub_zero, R.property, hWdim, Nat.cast_mul, Nat.cast_pow, qBinom_natCast]; ring
  rw [sum_congr rfl hrhs, sum_comm]; refine sum_congr rfl fun A _ ↦ ?_; rw [← sum_mul]
  have hti : Module.finrank F ↥(R.val ⊓ A.val) ≤ i :=
    (Submodule.finrank_mono inf_le_left).trans_eq R.property
  rw [sum_qMobius_inclOpAdj_aux hq2 hti]
  have hiff : Module.finrank F ↥(R.val ⊓ A.val) = i ↔ R.val ≤ A.val :=
    ⟨fun hdim ↦ (Submodule.eq_of_le_of_finrank_eq inf_le_left
        (hdim.trans R.property.symm)) ▸ inf_le_right,
     fun hRA ↦ by rw [inf_eq_left.mpr hRA, R.property]⟩
  by_cases hRA : R.val ≤ A.val <;> simp [hRA, hiff]

/-- For `1 ≤ i`, any `y ∈ ker (inclOpAdj F V (i - 1) i)` lifts via `inclOp F V i k` into
`harmonicSubspace F V k i`. -/
theorem inclOp_mem_harmonicSubspace_of_ker {k i : ℕ} (hi : 1 ≤ i) {y : Space F V i}
    (hy : inclOpAdj F V (i - 1) i y = 0) : inclOp F V i k y ∈ harmonicSubspace F V k i := by
  have horth : inclOp F V i k y ∈ (inclSubspace F V k (i - 1))ᗮ := by
    rw [orthogonal_inclSubspace_eq_ker_inclOpAdj, LinearMap.mem_ker]
    rcases lt_or_ge k i with hlt | hik
    · rw [inclOp_eq_zero_of_lt F V hlt, map_zero]
    · rw [inclOpAdj_eq_sum_inclOp_comp_disjOp]
      refine sum_eq_zero fun m hm ↦ ?_
      have hm_lt : m < i := by have := mem_range.mp hm; omega
      rw [disjOp_comp_inclOp_eq_smul_disjOp hik, disjOp_eq_sum_inclOp_comp_inclOpAdj]
      have hzero : (∑ r ∈ range (i + 1),
          ((-1 : ℝ) ^ r * (Nat.card F : ℝ) ^ (r.choose 2)) •
            inclOp F V r m (inclOpAdj F V r i y)) = 0 := by
        refine sum_eq_zero fun r _ ↦ ?_
        rcases le_or_gt r m with hrm | hgt
        · rw [ker_inclOpAdj_mono (by omega : r ≤ i - 1) (by omega : i - 1 ≤ i) hy,
            map_zero, smul_zero]
        · rw [inclOp_eq_zero_of_lt F V hgt, smul_zero]
      rw [hzero, smul_zero, map_zero, smul_zero]
  cases i with | zero => omega | succ _ => exact ⟨⟨y, rfl⟩, horth⟩

/-- Every vector in `harmonicSubspace F V k i` (`1 ≤ i`) lifts from a vector in
`ker (inclOpAdj F V (i - 1) i)`. -/
theorem mem_harmonicSubspace_succ_exists_ker {k i : ℕ} (hi : 1 ≤ i) {v : Space F V k}
    (hv : v ∈ harmonicSubspace F V k i) :
    ∃ y : Space F V i, inclOpAdj F V (i - 1) i y = 0 ∧ v = inclOp F V i k y := by
  obtain ⟨y, hy⟩ : v ∈ inclSubspace F V k i := harmonicSubspace_le_inclSubspace k i hv
  let y₁ : Space F V i := (inclSubspace F V i (i - 1)).starProjection y
  let y₂ : Space F V i := y - y₁
  have hy₂_ker : inclOpAdj F V (i - 1) i y₂ = 0 := by
    have h := Submodule.sub_starProjection_mem_orthogonal (K := inclSubspace F V i (i - 1)) y
    rwa [orthogonal_inclSubspace_eq_ker_inclOpAdj] at h
  have hWT_y₁ : inclOp F V i k y₁ ∈ inclSubspace F V k (i - 1) := by
    have hy₁ : y₁ ∈ inclSubspace F V i (i - 1) := Submodule.starProjection_apply_mem _ y
    rcases hy₁ with ⟨g, hg⟩
    rw [show y₁ = inclOp F V (i - 1) i g from hg.symm, inclOp_comp_inclOp F V (by omega)]
    exact Submodule.smul_mem _ _ ⟨g, rfl⟩
  have hWT_y₂ : inclOp F V i k y₂ ∈ (inclSubspace F V k (i - 1))ᗮ := by
    have h := inclOp_mem_harmonicSubspace_of_ker (k := k) hi hy₂_ker
    cases i with | zero => omega | succ _ => exact h.2
  have hv_orth : v ∈ (inclSubspace F V k (i - 1))ᗮ := by
    cases i with | zero => omega | succ _ => exact hv.2
  have hWT_y₁_zero : inclOp F V i k y₁ = 0 := by
    have hmem : inclOp F V i k y₁ ∈
        inclSubspace F V k (i - 1) ⊓ (inclSubspace F V k (i - 1))ᗮ :=
      ⟨hWT_y₁, by
        rw [show inclOp F V i k y₁ = v - inclOp F V i k y₂ by
          rw [← hy, show y₂ = y - y₁ from rfl, map_sub]; abel]
        exact Submodule.sub_mem _ hv_orth hWT_y₂⟩
    rwa [Submodule.inf_orthogonal_eq_bot] at hmem
  exact ⟨y₂, hy₂_ker, by rw [← hy, show y₂ = y - y₁ from rfl, map_sub, hWT_y₁_zero, sub_zero]⟩

/-- Characterization of `harmonicSubspace F V k i` (`1 ≤ i`) as the image of
`ker (inclOpAdj F V (i - 1) i)` under `inclOp F V i k`. -/
theorem mem_harmonicSubspace_succ_iff {k i : ℕ} (hi : 1 ≤ i) {v : Space F V k} :
    v ∈ harmonicSubspace F V k i ↔
      ∃ y : Space F V i, inclOpAdj F V (i - 1) i y = 0 ∧ v = inclOp F V i k y :=
  ⟨mem_harmonicSubspace_succ_exists_ker hi, fun ⟨_, hy, hv⟩ ↦
    hv ▸ inclOp_mem_harmonicSubspace_of_ker hi hy⟩

end MobiusAndKernelLift

/-! ### 3. Disjointness-inclusion decomposition and Gram inclusion eigenvalues -/

section DisjInclusionAndGramEigenvalues

private theorem qBinom_add_eq_sum {R : Type*} [CommSemiring R] (q : R) (a b c : ℕ) :
    qBinom q (a + b) c =
      ∑ m ∈ range (c + 1), q ^ ((a - (c - m)) * m) * qBinom q a (c - m) * qBinom q b m := by
  induction b generalizing c with
  | zero =>
    rw [add_zero, sum_eq_single 0]
    · simp
    · intro m _ hm0
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      simp
    · intro h0
      exact absurd (mem_range.mpr (Nat.succ_pos c)) h0
  | succ b ih =>
    cases c with
    | zero => simp
    | succ c =>
      rw [show a + (b + 1) = (a + b) + 1 by omega, qBinom_succ_succ_dual q (a + b) c,
        sum_range_succ']
      simp only [Nat.sub_zero, mul_zero, pow_zero, one_mul, qBinom_zero_right]
      have hmid : ∑ m ∈ range (c + 1),
            q ^ ((a - (c + 1 - (m + 1))) * (m + 1)) * qBinom q a (c + 1 - (m + 1)) *
              qBinom q (b + 1) (m + 1) =
          ∑ m ∈ range (c + 1),
            (q ^ (a + b - c) * (q ^ ((a - (c - m)) * m) * qBinom q a (c - m) * qBinom q b m) +
              q ^ ((a - (c - m)) * (m + 1)) * qBinom q a (c - m) * qBinom q b (m + 1)) := by
        refine sum_congr rfl fun m hm ↦ ?_
        have hmc : m ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hm)
        rw [show c + 1 - (m + 1) = c - m by omega, qBinom_succ_succ_dual q b m, mul_add]
        rcases lt_or_ge a (c - m) with hlt_a | hle_a
        · rw [qBinom_eq_zero_of_lt q hlt_a]; simp
        · rcases lt_or_ge b m with hlt_b | hle_b
          · rw [qBinom_eq_zero_of_lt q hlt_b]; simp
          · have hexp : (a - (c - m)) * (m + 1) + (b - m) = a + b - c + (a - (c - m)) * m := by
              rw [mul_add, mul_one]; omega
            congr 1
            rw [show q ^ ((a - (c - m)) * (m + 1)) * qBinom q a (c - m) *
                  (q ^ (b - m) * qBinom q b m) =
                  (q ^ ((a - (c - m)) * (m + 1)) * q ^ (b - m)) *
                    (qBinom q a (c - m) * qBinom q b m) by ac_rfl, ← pow_add, hexp, pow_add]
            ac_rfl
      rw [hmid, sum_add_distrib, ← mul_sum, ← ih c, add_assoc]
      congr 1
      rw [ih (c + 1), sum_range_succ']
      simp only [Nat.sub_zero, mul_zero, pow_zero, one_mul, qBinom_zero_right]
      congr 1; exact sum_congr rfl fun m _ ↦ by rw [show c + 1 - (m + 1) = c - m by omega]

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Alternating $q$-inclusion decomposition of `disjOp F V d d` into
`inclOp F V i d ∘ inclOpAdj F V i d`. -/
theorem disjOp_self_eq_sum_inclOp_comp_inclOpAdj (d : ℕ) (v : Space F V d) :
    disjOp F V d d v = ∑ i ∈ range (d + 1),
      ((-1 : ℝ) ^ i * (Nat.card F : ℝ) ^ (i.choose 2)) •
        inclOp F V i d (inclOpAdj F V i d v) :=
  disjOp_eq_sum_inclOp_comp_inclOpAdj d d v

/-- Quadratic-form form of the disjointness-inclusion identity:
`⟪v, disjOp F V d d v⟫ = ∑ i ∈ range (d + 1), (-1)^i q^{i.choose 2} ‖inclOpAdj F V i d v‖^2`. -/
theorem inner_disjOp_self_eq_sum_norm_sq_inclOpAdj (d : ℕ) (v : Space F V d) :
    ⟪v, disjOp F V d d v⟫ = ∑ i ∈ range (d + 1),
      (-1 : ℝ) ^ i * (Nat.card F : ℝ) ^ (i.choose 2) * ‖inclOpAdj F V i d v‖ ^ 2 := by
  rw [disjOp_self_eq_sum_inclOp_comp_inclOpAdj, inner_sum]
  exact sum_congr rfl fun i _ ↦ by
    rw [inner_smul_right, real_inner_comm, inner_inclOp_eq_inner_inclOpAdj,
      real_inner_self_eq_norm_sq]

/-- For `i < j ≤ k`, `inclOp F V i k ∘ inclOpAdj F V i k` annihilates
`harmonicSubspace F V k j`. -/
theorem inclOp_comp_inclOpAdj_eq_zero_of_lt {k i j : ℕ} (hjk : j ≤ k) (hij : i < j)
    {v : Space F V k} (hv : v ∈ harmonicSubspace F V k j) :
    inclOp F V i k (inclOpAdj F V i k v) = 0 := by
  cases j with
  | zero => omega
  | succ j' =>
    have hker : inclOpAdj F V j' k v = 0 := by
      have h : v ∈ (inclSubspace F V k j')ᗮ := hv.2
      rwa [orthogonal_inclSubspace_eq_ker_inclOpAdj, LinearMap.mem_ker] at h
    rw [ker_inclOpAdj_mono (by omega) (by omega : j' ≤ k) hker, map_zero]

private lemma natCard_slice_sup_le {k i j : ℕ} (h2k : 2 * k ≤ Module.finrank F V)
    (hi : i ≤ k) (hj : j ≤ k) (S : Slice F V i) (T : Slice F V j) :
    Nat.card {A : Slice F V k // S.val ⊔ T.val ≤ A.val} =
      qBinom (Nat.card F) ((Module.finrank F V - i - j) + Module.finrank F ↥(S.val ⊓ T.val))
        (Module.finrank F V - k) := by
  set u := Module.finrank F ↥(S.val ⊓ T.val)
  have hu_le : u ≤ i := S.property ▸ Submodule.finrank_mono inf_le_left
  have hu_le_j : u ≤ j := T.property ▸ Submodule.finrank_mono inf_le_right
  have hsup : Module.finrank F ↥(S.val ⊔ T.val) = i + j - u := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S.val T.val
    rw [S.property, T.property] at hgrass; omega
  rcases le_or_gt (i + j - u) k with hle | hgt
  · have hbij : Nat.card {A : Slice F V k // S.val ⊔ T.val ≤ A.val} =
        Nat.card {A : Submodule F V // S.val ⊔ T.val ≤ A ∧ A ≤ ⊤ ∧
          Module.finrank F A = Module.finrank F ↥(S.val ⊔ T.val) + (k - (i + j - u))} :=
      Nat.card_congr
        { toFun := fun A ↦ ⟨A.val.val, A.property, le_top, by rw [A.val.property, hsup,
            Nat.add_sub_of_le hle]⟩
          invFun := fun A ↦ ⟨⟨A.val, by rw [A.property.2.2, hsup, Nat.add_sub_of_le hle]⟩,
              A.property.1⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [hbij, Submodule.natCard_le_and_le_and_finrank_eq (le_top : S.val ⊔ T.val ≤
        ⊤) (k - (i + j - u)),
      finrank_top, hsup,
      ← qBinom_symm (Nat.card F) (by omega : k - (i + j - u) ≤ Module.finrank F V - (i + j - u))]
    congr 1 <;> omega
  · have hempty : IsEmpty {A : Slice F V k // S.val ⊔ T.val ≤ A.val} := ⟨fun A ↦ by
      have hle := Submodule.finrank_mono A.property; rw [A.val.property, hsup] at hle; omega⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty),
      qBinom_eq_zero_of_lt _ (by omega : Module.finrank F V - i - j + u < Module.finrank F V - k)]

private lemma inclOpAdj_comp_inclOp_of_ker {k i j : ℕ} (h2k : 2 * k ≤ Module.finrank F V)
    (hji : j ≤ i) (hik : i ≤ k) {y : Space F V j}
    (hy : ∀ m < j, inclOpAdj F V m j y = 0) :
    inclOpAdj F V i k (inclOp F V j k y) =
      ((Nat.card F : ℝ) ^ (j * (k - i)) *
        (qBinom (Nat.card F) (Module.finrank F V - i - j) (k - i) : ℝ)) •
        inclOp F V j i y := by
  classical
  ext S
  simp only [inclOpAdj_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hswap : ∀ A : Slice F V k,
      @ite ℝ (S.val ≤ A.val) (Classical.propDecidable _) (inclOp F V j k y A) 0 =
        ∑ T : Slice F V j, if S.val ⊔ T.val ≤ A.val then y T else 0 := fun A ↦ by
    rw [inclOp_apply]
    by_cases hSA : S.val ≤ A.val
    · simp only [hSA, ↓reduceIte]
      exact sum_congr rfl fun T _ ↦ by by_cases hTA : T.val ≤ A.val <;> simp [hSA, hTA, sup_le_iff]
    · simp only [hSA, ↓reduceIte]
      exact (sum_eq_zero fun T _ ↦ by
        simp [show ¬ S.val ⊔ T.val ≤ A.val from fun h ↦ hSA (le_sup_left.trans h)]).symm
  simp_rw [hswap]
  rw [sum_comm]
  have hcount : ∀ T : Slice F V j,
      (∑ A : Slice F V k, if S.val ⊔ T.val ≤ A.val then y T else 0) =
        ∑ m ∈ range (j + 1),
          ((Nat.card F : ℝ) ^
              (((Module.finrank F V - i - j) - ((Module.finrank F V - k) - m)) * m) *
            (qBinom (Nat.card F) (Module.finrank F V - i - j) (Module.finrank F V - k - m) : ℝ)) *
            (qBinom (Nat.card F) (Module.finrank F ↥(S.val ⊓ T.val)) m : ℝ) * y T := fun T ↦ by
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_univ_eq_natCard,
      natCard_slice_sup_le h2k hik (hji.trans hik) S T, qBinom_natCast (R := ℝ)]
    have hvan :
        qBinom (Nat.card F : ℝ)
            ((Module.finrank F V - i - j) + Module.finrank F ↥(S.val ⊓ T.val))
            (Module.finrank F V - k) =
          ∑ m ∈ range (j + 1),
            (Nat.card F : ℝ) ^
                (((Module.finrank F V - i - j) - ((Module.finrank F V - k) - m)) * m) *
              qBinom (Nat.card F : ℝ) (Module.finrank F V - i - j) (Module.finrank F V - k - m) *
              qBinom (Nat.card F : ℝ) (Module.finrank F ↥(S.val ⊓ T.val)) m := by
      rw [qBinom_add_eq_sum]
      have hu_le : Module.finrank F ↥(S.val ⊓ T.val) ≤ j :=
        (Submodule.finrank_mono inf_le_right).trans_eq T.property
      exact (sum_subset (range_mono (by omega : j + 1 ≤ Module.finrank F V - k + 1))
        (fun m _ hmj ↦ by
          have hm_gt : Module.finrank F ↥(S.val ⊓ T.val) < m := by rw [mem_range] at hmj; omega
          rw [qBinom_eq_zero_of_lt _ hm_gt, mul_zero])).symm
    rw [hvan, sum_mul]
  simp_rw [hcount]; rw [sum_comm]
  have hm_term : ∀ m ∈ range (j + 1),
      ∑ T : Slice F V j,
        ((Nat.card F : ℝ) ^
            (((Module.finrank F V - i - j) - ((Module.finrank F V - k) - m)) * m) *
          (qBinom (Nat.card F) (Module.finrank F V - i - j) (Module.finrank F V - k - m) : ℝ)) *
          (qBinom (Nat.card F) (Module.finrank F ↥(S.val ⊓ T.val)) m : ℝ) * y T =
        ((Nat.card F : ℝ) ^
            (((Module.finrank F V - i - j) - ((Module.finrank F V - k) - m)) * m) *
          (qBinom (Nat.card F) (Module.finrank F V - i - j) (Module.finrank F V - k - m) : ℝ)) *
          ∑ Q : Slice F V m, if Q.val ≤ S.val then inclOpAdj F V m j y Q else 0 := fun m _ ↦ by
    have hch : ∀ T : Slice F V j,
        ((Nat.card F : ℝ) ^
            (((Module.finrank F V - i - j) - ((Module.finrank F V - k) - m)) * m) *
          (qBinom (Nat.card F) (Module.finrank F V - i - j) (Module.finrank F V - k - m) : ℝ)) *
          (qBinom (Nat.card F) (Module.finrank F ↥(S.val ⊓ T.val)) m : ℝ) * y T =
        ((Nat.card F : ℝ) ^
            (((Module.finrank F V - i - j) - ((Module.finrank F V - k) - m)) * m) *
          (qBinom (Nat.card F) (Module.finrank F V - i - j) (Module.finrank F V - k - m) : ℝ)) *
          ∑ Q : Slice F V m, if Q.val ≤ S.val ∧ Q.val ≤ T.val then y T else 0 := fun T ↦ by
      rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_univ_eq_natCard]
      have hcard : Nat.card {Q : Slice F V m // Q.val ≤ S.val ∧ Q.val ≤ T.val} =
          Nat.card {Q : Submodule F V // Q ≤ S.val ⊓ T.val ∧ Module.finrank F Q = m} :=
        Nat.card_congr
          { toFun := fun Q ↦ ⟨Q.val.val, le_inf Q.property.1 Q.property.2, Q.val.property⟩
            invFun := fun Q ↦ ⟨⟨Q.val, Q.property.2⟩, (le_inf_iff.mp Q.property.1)⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [hcard, Submodule.natCard_le_and_finrank_eq (S.val ⊓ T.val) m, qBinom_natCast (R :=
          ℝ)]; ring
    simp_rw [hch, ← mul_sum]; congr 1; rw [sum_comm]
    exact sum_congr rfl fun Q _ ↦ by by_cases hQS : Q.val ≤ S.val <;> simp [hQS, inclOpAdj_apply]
  rw [sum_congr rfl hm_term, sum_eq_single j]
  · rw [inclOpAdj_self_eq_id, ← inclOp_apply,
      show Module.finrank F V - i - j - (Module.finrank F V - k - j) = k - i by omega,
      mul_comm (k - i) j, ← qBinom_symm (Nat.card F : ℝ)
        (by omega : Module.finrank F V - k - j ≤ Module.finrank F V - i - j),
      show Module.finrank F V - i - j - (Module.finrank F V - k - j) = k - i by omega]
  · intro m hm hmj; have hlt : m < j := by have := mem_range.mp hm; omega
    simp [hy m hlt]
  · intro hj; exact absurd (mem_range.mpr (Nat.lt_succ_self j)) hj

/-- Exact eigenvalue of the Gram inclusion operator `inclOp F V i k ∘ inclOpAdj F V i k` on
`harmonicSubspace F V k j` for `2 * k ≤ Module.finrank F V` and `j ≤ i ≤ k`. -/
theorem inclOp_comp_inclOpAdj_apply_of_mem_harmonicSubspace {k i j : ℕ}
    (h2k : 2 * k ≤ Module.finrank F V) (hji : j ≤ i) (hik : i ≤ k) {v : Space F V k}
    (hv : v ∈ harmonicSubspace F V k j) :
    inclOp F V i k (inclOpAdj F V i k v) =
      ((Nat.card F : ℝ) ^ (j * (k - i)) *
        (qBinom (Nat.card F) (k - j) (k - i) : ℝ) *
        (qBinom (Nat.card F) (Module.finrank F V - i - j) (k - i) : ℝ)) • v := by
  have hy_exists : ∃ y : Space F V j, (∀ m < j, inclOpAdj F V m j y = 0) ∧
      v = inclOp F V j k y := by
    cases j with
    | zero => rcases hv with ⟨y, rfl⟩; exact ⟨y, fun m hm ↦ by omega, rfl⟩
    | succ j' =>
      obtain ⟨y, hyker, rfl⟩ := mem_harmonicSubspace_succ_exists_ker (Nat.succ_pos j') hv
      exact ⟨y, fun m hm ↦ ker_inclOpAdj_mono (by omega) (by omega) hyker, rfl⟩
  obtain ⟨y, hyker, rfl⟩ := hy_exists
  rw [inclOpAdj_comp_inclOp_of_ker h2k hji hik hyker, map_smul, inclOp_comp_inclOp F V hji,
    smul_smul, ← qBinom_symm (Nat.card F : ℝ) (by omega : i - j ≤ k - j),
    show k - j - (i - j) = k - i by omega]
  congr 1; ring

/-- Spectral formula for the squared norm `‖inclOpAdj F V i k v‖ ^ 2` in terms of
`harmonicProj`. -/
theorem norm_sq_inclOpAdj_eq_sum_harmonicProj {k i : ℕ} (h2k : 2 * k ≤ Module.finrank F V)
    (hik : i ≤ k) (v : Space F V k) :
    ‖inclOpAdj F V i k v‖ ^ 2 =
      ∑ j ∈ range (i + 1),
        (Nat.card F : ℝ) ^ (j * (k - i)) * (qBinom (Nat.card F) (k - j) (k - i) : ℝ) *
          (qBinom (Nat.card F) (Module.finrank F V - i - j) (k - i) : ℝ) *
          ‖harmonicProj k j v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← inner_inclOp_eq_inner_inclOpAdj]
  conv_lhs => rw [← sum_harmonicProj_eq k v]
  rw [map_sum, map_sum, sum_inner]
  have hdiag : ∀ r ∈ range (k + 1),
      ⟪inclOp F V i k (inclOpAdj F V i k (harmonicProj k r v)),
          ∑ j ∈ range (k + 1), harmonicProj k j v⟫ =
        ⟪inclOp F V i k (inclOpAdj F V i k (harmonicProj k r v)), harmonicProj k r v⟫ :=
      fun r hr ↦ by
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [inner_sum, sum_eq_single r]
    · intro j hj hjr; have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      by_cases hri : r ≤ i
      · rw [inclOp_comp_inclOpAdj_apply_of_mem_harmonicSubspace h2k hri hik
            (harmonicProj_mem k r v), inner_smul_left, conj_trivial,
          harmonicSubspace_orthogonal hrk hjk (Ne.symm hjr)
            (harmonicProj_mem k r v) (harmonicProj_mem k j v), mul_zero]
      · rw [inclOp_comp_inclOpAdj_eq_zero_of_lt hrk (by omega) (harmonicProj_mem k r v),
          inner_zero_left]
    · intro h; exact absurd hr h
  rw [sum_congr rfl hdiag, ← sum_subset (range_mono (Nat.succ_le_succ hik))]
  · refine sum_congr rfl fun j hj ↦ ?_
    have hji : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [inclOp_comp_inclOpAdj_apply_of_mem_harmonicSubspace h2k hji hik (harmonicProj_mem k j v),
      inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  · intro j hj hji; have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [inclOp_comp_inclOpAdj_eq_zero_of_lt hjk (by have := mem_range.not.mp hji; omega)
      (harmonicProj_mem k j v), inner_zero_left]

/-- Spectral quadratic-form expansion of `⟪v, kneserOp F V k v⟫` in terms of `harmonicProj`. -/
theorem inner_kneserOp_eq_sum_harmonicProj (k : ℕ) (v : Space F V k) :
    ⟪v, kneserOp F V k v⟫ =
      ∑ i ∈ range (k + 1),
        (-1 : ℝ) ^ i * (Nat.card F : ℝ) ^ (k * (k - i) + i.choose 2) *
          (qBinom (Nat.card F) (Module.finrank F V - k - i) (k - i) : ℝ) *
          ‖harmonicProj k i v‖ ^ 2 := by
  conv_lhs => rw [← sum_harmonicProj_eq k v]
  rw [map_sum, sum_inner]
  refine sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [inner_sum, sum_eq_single i]
  · rw [kneserOp_apply_of_mem_harmonicSubspace (harmonicProj_mem k i v), inner_smul_right,
      real_inner_self_eq_norm_sq]
  · intro j hj hji; have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [kneserOp_apply_of_mem_harmonicSubspace (harmonicProj_mem k j v), inner_smul_right,
      harmonicSubspace_orthogonal hik hjk (Ne.symm hji)
        (harmonicProj_mem k i v) (harmonicProj_mem k j v), mul_zero]
  · intro h; exact absurd hi h

end DisjInclusionAndGramEigenvalues

end Grassmann

/-! ### 4. Vector-space EKR strict star equality rigidity -/

namespace Submodule

section EKRStarRigidity

open Finset
open scoped RealInnerProductSpace

private lemma qBinom_le_of_step {q a b i : ℕ} (hi : 1 ≤ i) (hba : b ≤ a) :
    qBinom q (a - i) (b - i) ≤ qBinom q (a - 1) (b - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : qBinom q (a - (1 + (d + 1))) (b - (1 + (d + 1))) ≤
        qBinom q (a - (1 + d)) (b - (1 + d)) := by
      rcases lt_or_ge b (1 + (d + 1)) with hltb | hleb
      · rw [show b - (1 + (d + 1)) = 0 by omega, qBinom_zero_right]
        exact Nat.qBinom_pos q (by omega)
      · rw [show a - (1 + d) = (a - (1 + (d + 1))) + 1 by omega,
          show b - (1 + d) = (b - (1 + (d + 1))) + 1 by omega]
        exact qBinom_le_succ_succ q _ _
    exact hstep.trans (ih (by omega))

private lemma sliceIndicator_mem_inclSubspace_one_of_ekr_eq
    {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {k : ℕ} (hk : 2 ≤ k) (hkV : 2 * k + 1 ≤ Module.finrank F V)
    {ℱ : Set (Submodule F V)} (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ¬ Disjoint A₁ A₂)
    (hCard : Nat.card ℱ = qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1)) :
    Grassmann.sliceIndicator (F := F) (V := V) k ℱ ∈ Grassmann.inclSubspace F V k 1 := by
  set q := Nat.card F
  set v := Module.finrank F V
  set N := qBinom q v k
  set B := qBinom q (v - 1) (k - 1)
  set u := Grassmann.sliceIndicator (F := F) (V := V) k ℱ
  set p := fun i : ℕ ↦ Grassmann.harmonicProj (F := F) (V := V) k i u
  have hq2 : 2 ≤ q := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.qBinom_pos q (by omega)
  let lamN : ℕ → ℕ := fun i ↦ q ^ (k * (k - i) + i.choose 2) * qBinom q (v - k - i) (k - i)
  let lam : ℕ → ℝ := fun i ↦ (-1 : ℝ) ^ i * (lamN i : ℝ)
  set mu1N : ℕ := lamN 1
  have hc0 : Nat.choose 0 2 = 0 := rfl
  have hquad : ∑ i ∈ range (k + 1), lam i * ‖p i‖ ^ 2 = 0 := by
    have h0 := Grassmann.inner_sliceIndicator_kneserOp_eq_zero (F := F) (V := V) (k := k) hInt
    rw [Grassmann.inner_kneserOp_eq_sum_harmonicProj] at h0
    rw [← h0]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [lam, lamN, Nat.cast_mul, Nat.cast_pow, qBinom_natCast, mul_assoc]
    rfl
  have hnorm : ∑ i ∈ range (k + 1), ‖p i‖ ^ 2 = (B : ℝ) := by
    rw [← Grassmann.norm_sq_eq_sum_harmonicProj, Grassmann.norm_sq_sliceIndicator hℱ, hCard]
  have hp0 : ‖p 0‖ ^ 2 = (B : ℝ) ^ 2 / (N : ℝ) := by
    rw [Grassmann.norm_sq_harmonicProj_zero (by omega), Grassmann.sum_sliceIndicator hℱ,
      hCard, ← qBinom_natCast (R := ℝ)]
  have hhoff : (lamN 0 + mu1N : ℝ) * ((B : ℝ) ^ 2 / (N : ℝ)) = (mu1N : ℝ) * (B : ℝ) := by
    have h1 := qBinom_hoffman_bipartite_eq (q := q) (v := v) (a := k) (b := k)
      hq2 (by omega) (by omega) (by omega)
    have hBN : B ≤ N := by
      have := qBinom_le_succ_succ q (v - 1) (k - 1)
      rwa [show v - 1 + 1 = v by omega, show k - 1 + 1 = k by omega] at this
    have h1' : (mu1N : ℤ) * ((N : ℤ) - B) = (lamN 0 : ℤ) * B := by
      rw [← Nat.cast_sub hBN]; simp only [mu1N, lamN, hc0, add_zero, Nat.sub_zero]
      exact_mod_cast h1
    have h2 : (lamN 0 + mu1N : ℝ) * (B : ℝ) = (mu1N : ℝ) * (N : ℝ) := by
      exact_mod_cast (by linarith : (lamN 0 + mu1N : ℤ) * B = (mu1N : ℤ) * N)
    calc (lamN 0 + mu1N : ℝ) * ((B : ℝ) ^ 2 / (N : ℝ))
        = ((lamN 0 + mu1N : ℝ) * (B : ℝ)) * (B : ℝ) / (N : ℝ) := by ring
      _ = ((mu1N : ℝ) * (N : ℝ)) * (B : ℝ) / (N : ℝ) := by rw [h2]
      _ = (mu1N : ℝ) * (B : ℝ) := by field_simp [hNpos.ne']
  have hcomb : ∑ i ∈ range (k + 1), (lam i + (mu1N : ℝ)) * ‖p i‖ ^ 2 = (mu1N : ℝ) * (B : ℝ) := by
    have hadd : ∑ i ∈ range (k + 1), (lam i + (mu1N : ℝ)) * ‖p i‖ ^ 2 =
        (∑ i ∈ range (k + 1), lam i * ‖p i‖ ^ 2) +
          (mu1N : ℝ) * (∑ i ∈ range (k + 1), ‖p i‖ ^ 2) := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ by ring
    rw [hadd, hquad, hnorm, zero_add]
  have htail : ∑ i ∈ Ico 2 (k + 1), (lam i + (mu1N : ℝ)) * ‖p i‖ ^ 2 = 0 := by
    have h1 : range (k + 1) = insert 0 (insert 1 (Ico 2 (k + 1))) := by
      ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [h1, sum_insert (by simp), sum_insert (by simp)] at hcomb
    have hlam0 : lam 0 = (lamN 0 : ℝ) := by simp [lam]
    have hlam1 : lam 1 = -(mu1N : ℝ) := by simp [lam, mu1N]
    rw [hlam0, hlam1, hp0, hhoff] at hcomb; linarith
  have hterm_pos : ∀ i ∈ Ico 2 (k + 1), 0 < lam i + (mu1N : ℝ) := fun i hi ↦ by
    have hi2 : 2 ≤ i := (mem_Ico.mp hi).1
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_Ico.mp hi).2
    have hexp_lt : k * (k - i) + i.choose 2 < k * (k - 1) := by
      have hch2 : 2 * i.choose 2 ≤ i * (i - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_le _ 2
      have := Nat.mul_le_mul_right (i - 1) hik
      have := Nat.mul_pos (by omega : 0 < k) (by omega : 0 < i - 1)
      have hch_lt : i.choose 2 < k * (i - 1) := by omega
      calc k * (k - i) + i.choose 2 < k * (k - i) + k * (i - 1) := by omega
        _ = k * (k - 1) := by rw [← mul_add, show k - i + (i - 1) = k - 1 by omega]
    have hpow_lt : q ^ (k * (k - i) + i.choose 2) < q ^ (k * (k - 1)) :=
      Nat.pow_lt_pow_right (by omega : 1 < q) (by have hc1 : Nat.choose 1 2 = 0 := rfl; omega)
    have hqb_le : qBinom q (v - k - i) (k - i) ≤ qBinom q (v - k - 1) (k - 1) := by
      rw [show v - k - i = (v - k) - i by omega, show v - k - 1 = (v - k) - 1 by omega]
      exact qBinom_le_of_step (by omega) (by omega)
    have hlt_nat : lamN i < mu1N := by
      dsimp only [lamN, mu1N]; have h1c : Nat.choose 1 2 = 0 := rfl; rw [h1c, add_zero]
      exact (Nat.mul_le_mul_left _ hqb_le).trans_lt
        (Nat.mul_lt_mul_of_pos_right hpow_lt (Nat.qBinom_pos q (by omega)))
    have hlt_real : (lamN i : ℝ) < (mu1N : ℝ) := by exact_mod_cast hlt_nat
    dsimp only [lam]
    rcases neg_one_pow_eq_or ℝ i with hpos | hneg
    · rw [hpos, one_mul]; linarith [(Nat.cast_nonneg (lamN i) : (0 : ℝ) ≤ lamN i)]
    · rw [hneg, neg_one_mul]; linarith
  have hzero_tail : ∀ i ∈ Ico 2 (k + 1), p i = 0 := fun i hi ↦ by
    have hprod_zero := (sum_eq_zero_iff_of_nonneg fun j hj ↦
      mul_nonneg (hterm_pos j hj).le (sq_nonneg _)).mp htail i hi
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hprod_zero).resolve_left (hterm_pos i hi).ne'))
  have hu_eq : u = p 0 + p 1 := by
    rw [← Grassmann.sum_harmonicProj_eq k u]
    have h1 : range (k + 1) = insert 0 (insert 1 (Ico 2 (k + 1))) := by
      ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [h1, sum_insert (by simp), sum_insert (by simp), sum_eq_zero hzero_tail, add_zero]
  rw [hu_eq]
  exact Submodule.add_mem _
    ((Grassmann.inclSubspace_mono (by omega : 0 ≤ 1) (by omega : 1 ≤ k))
      (Grassmann.harmonicSubspace_le_inclSubspace k 0 (Grassmann.harmonicProj_mem k 0 u)))
    (Grassmann.harmonicSubspace_le_inclSubspace k 1 (Grassmann.harmonicProj_mem k 1 u))

private lemma disjoint_of_finrank_one_not_le {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {E A : Submodule F V}
    (hE : Module.finrank F E = 1) (hnot : ¬ E ≤ A) : Disjoint E A := by
  rw [disjoint_iff, Submodule.eq_bot_iff]; intro x ⟨hxE, hxA⟩; by_contra hx0
  have hspan : F ∙ x = E := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxE))
    (by rw [finrank_span_singleton hx0, hE])
  exact hnot (hspan ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxA))

private lemma line_weight_zero_of_no_mem_subspace
    {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {k : ℕ} (hk : 2 ≤ k) {ℱ : Set (Submodule F V)}
    {w : Grassmann.Slice F V 1 → ℝ}
    (hw : ∀ A : Grassmann.Slice F V k,
      Grassmann.sliceIndicator (F := F) (V := V) k ℱ A =
        ∑ L : Grassmann.Slice F V 1, @ite ℝ (L.val ≤ A.val) (Classical.propDecidable _) (w L) 0)
    {H : Submodule F V} (hH : Module.finrank F H = k + 1)
    (hno : ∀ B : Submodule F V, B ≤ H → Module.finrank F B = k → B ∉ ℱ)
    {E : Grassmann.Slice F V 1} (hEH : E.val ≤ H) : w E = 0 := by
  classical
  set q := Nat.card F
  have hBzero : ∀ B : Grassmann.Slice F V k, B.val ≤ H →
      ∑ L : Grassmann.Slice F V 1, @ite ℝ (L.val ≤ B.val) (Classical.propDecidable _) (w L) 0 = 0 :=
    fun B hBH ↦ by
      rw [← hw B, Grassmann.sliceIndicator_apply]
      have hBnot := hno B.val hBH B.property
      change (if B.val ∈ ℱ then (1 : ℝ) else 0) = 0; simp [hBnot]
  have hcount_LH : ∀ L : Grassmann.Slice F V 1, L.val ≤ H →
      Nat.card {B : Grassmann.Slice F V k // B.val ≤ H ∧ L.val ≤ B.val} = qBinom q k 1 :=
          fun L hLH ↦ by
    have hbij : Nat.card {B : Grassmann.Slice F V k // B.val ≤ H ∧ L.val ≤ B.val} =
        Nat.card {B : Submodule F V //
          L.val ≤ B ∧ B ≤ H ∧ Module.finrank F B = Module.finrank F L.val + (k - 1)} :=
      Nat.card_congr
        { toFun := fun B ↦ ⟨B.val.val, B.property.2, B.property.1, by
            rw [B.val.property, L.property]; omega⟩
          invFun := fun B ↦ ⟨⟨B.val, by rw [B.property.2.2, L.property]; omega⟩,
            B.property.2.1, B.property.1⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [hbij, Submodule.natCard_le_and_le_and_finrank_eq hLH (k - 1), hH, L.property,
      Nat.add_sub_cancel, ← qBinom_symm q (by omega : 1 ≤ k)]
  have hsum_all : ((qBinom q k 1 : ℕ) : ℝ) *
      ∑ L : Grassmann.Slice F V 1, (if L.val ≤ H then w L else 0) = 0 := by
    have h0 : (∑ B : Grassmann.Slice F V k, ∑ L : Grassmann.Slice F V 1,
        if B.val ≤ H ∧ L.val ≤ B.val then w L else 0) = 0 := sum_eq_zero fun B _ ↦ by
      by_cases hBH : B.val ≤ H
      · simpa [hBH] using hBzero B hBH
      · exact sum_eq_zero fun L _ ↦ by simp [hBH]
    rw [sum_comm] at h0
    have hcoeff : ∀ L : Grassmann.Slice F V 1,
        (∑ B : Grassmann.Slice F V k, if B.val ≤ H ∧ L.val ≤ B.val then w L else 0) =
          ((qBinom q k 1 : ℕ) : ℝ) * (if L.val ≤ H then w L else 0) := fun L ↦ by
      by_cases hLH : L.val ≤ H
      · simp only [hLH, ↓reduceIte, ← sum_filter, sum_const, nsmul_eq_mul,
          card_filter_univ_eq_natCard, hcount_LH L hLH]
      · simp [hLH, show ∀ B : Grassmann.Slice F V k, ¬ (B.val ≤ H ∧ L.val ≤ B.val) from
          fun B ⟨h1, h2⟩ ↦ hLH (h2.trans h1)]
    simp_rw [hcoeff, ← mul_sum] at h0; exact h0
  have hqb_pos : (0 : ℝ) < ((qBinom q k 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.qBinom_pos q (by omega : 1 ≤ k)
  have hsum_H : ∑ L : Grassmann.Slice F V 1, (if L.val ≤ H then w L else 0) = 0 :=
    (mul_eq_zero.mp hsum_all).resolve_left hqb_pos.ne'
  have hstar : (∑ B : Grassmann.Slice F V k, ∑ L : Grassmann.Slice F V 1,
      if B.val ≤ H ∧ E.val ≤ B.val ∧ L.val ≤ B.val then w L else 0) = 0 := sum_eq_zero fun B _ ↦ by
    by_cases hB : B.val ≤ H ∧ E.val ≤ B.val
    · simpa [hB.1, hB.2] using hBzero B hB.1
    · exact sum_eq_zero fun L _ ↦ by
        split_ifs with h12
        · exact absurd ⟨h12.1, h12.2.1⟩ hB
        · rfl
  rw [sum_comm] at hstar
  have hcoeff2 : ∀ L : Grassmann.Slice F V 1,
      (∑ B : Grassmann.Slice F V k, if B.val ≤ H ∧ E.val ≤ B.val ∧ L.val ≤ B.val then w L else 0) =
        (if L = E then (((qBinom q k 1 : ℕ) : ℝ) - ((qBinom q (k - 1) 1 : ℕ) : ℝ)) * w E else 0) +
          ((qBinom q (k - 1) 1 : ℕ) : ℝ) * (if L.val ≤ H then w L else 0) := fun L ↦ by
    by_cases hLE : L = E
    · subst hLE; simp only [↓reduceIte, hEH, and_self, ← sum_filter, sum_const, nsmul_eq_mul,
        card_filter_univ_eq_natCard, hcount_LH L hEH]; ring
    · rw [ite_eq_right hLE, zero_add]
      by_cases hLH : L.val ≤ H
      · simp only [hLH, ↓reduceIte, ← sum_filter, sum_const, nsmul_eq_mul,
          card_filter_univ_eq_natCard]
        have hdisj : Disjoint E.val L.val := disjoint_of_finrank_one_not_le E.property fun hle ↦
          hLE (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle
              (by rw [E.property, L.property])).symm)
        have hdimEL : Module.finrank F ↥(E.val ⊔ L.val) = 2 := by
          have hgrass := Submodule.finrank_sup_add_finrank_inf_eq E.val L.val
          rw [disjoint_iff.mp hdisj, finrank_bot, E.property, L.property] at hgrass; omega
        have hbij : Nat.card {B : Grassmann.Slice F V k // B.val ≤ H ∧ E.val ≤ B.val ∧
            L.val ≤ B.val} =
            Nat.card {B : Submodule F V // E.val ⊔ L.val ≤ B ∧ B ≤ H ∧
              Module.finrank F B = Module.finrank F ↥(E.val ⊔ L.val) + (k - 2)} :=
          Nat.card_congr
            { toFun := fun B ↦ ⟨B.val.val, sup_le B.property.2.1 B.property.2.2, B.property.1, by
                rw [B.val.property, hdimEL]; omega⟩
              invFun := fun B ↦ ⟨⟨B.val, by rw [B.property.2.2, hdimEL]; omega⟩,
                B.property.2.1, le_sup_left.trans B.property.1, le_sup_right.trans B.property.1⟩
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        rw [hbij, Submodule.natCard_le_and_le_and_finrank_eq (sup_le hEH hLH) (k - 2), hH, hdimEL,
          show k + 1 - 2 = k - 1 by omega, ← qBinom_symm q (by omega : 1 ≤ k - 1),
          show k - 1 - 1 = k - 2 by omega, mul_comm]
      · simp [hLH, show ∀ B : Grassmann.Slice F V k, ¬ (B.val ≤ H ∧ E.val ≤ B.val ∧
          L.val ≤ B.val) from
          fun B ⟨h1, _, h3⟩ ↦ hLH (h3.trans h1)]
  simp_rw [hcoeff2, sum_add_distrib, ← mul_sum, hsum_H, mul_zero, add_zero] at hstar
  rw [sum_eq_single E (fun L _ hLE ↦ ite_eq_right hLE) (fun h ↦ absurd (mem_univ E) h),
    ite_eq_left rfl] at hstar
  have hsub_pos : (0 : ℝ) < ((qBinom q k 1 : ℕ) : ℝ) - ((qBinom q (k - 1) 1 : ℕ) : ℝ) := by
    have hdiff := qBinom_succ_succ_dual q (k - 1) 0
    rw [show k - 1 + 1 = k by omega, Nat.sub_zero, qBinom_zero_right, mul_one] at hdiff
    have hpow : (q : ℝ) ^ (k - 1) =
        ((qBinom q k 1 : ℕ) : ℝ) - ((qBinom q (k - 1) 1 : ℕ) : ℝ) := by
      have : ((q ^ (k - 1) + qBinom q (k - 1) 1 : ℕ) : ℝ) = ((qBinom q k 1 : ℕ) : ℝ) := by
        exact_mod_cast hdiff.symm
      push_cast at this; linarith
    rw [← hpow]
    have hqpos : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2)
        (Nat.lt_iff_add_one_le.mp (Finite.one_lt_card (α := F)))
    exact pow_pos hqpos (k - 1)
  exact (mul_eq_zero.mp hstar).resolve_left hsub_pos.ne'

/-- **Vector-Space EKR Strict Star Equality Rigidity**: over any finite division ring `F` and
finite-dimensional left `F`-vector space `V`, for `1 ≤ k` and `2 * k + 1 ≤ Module.finrank F V`, a
pairwise non-disjoint family `ℱ` of `k`-dimensional subspaces attains the Frankl–Wilson bound
`qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1)` if and only if `ℱ` is a point star
`{A : Submodule F V | Module.finrank F A = k ∧ E ≤ A}` for some `1`-dimensional subspace
`E ≤ V`. -/
theorem natCard_eq_qBinom_pred_iff_exists_pointStar
    {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {k : ℕ} (hk : 1 ≤ k) (hkV : 2 * k + 1 ≤ Module.finrank F V)
    {ℱ : Set (Submodule F V)} (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ¬ Disjoint A₁ A₂) :
    Nat.card ℱ = qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) ↔
      ∃ E : Submodule F V, Module.finrank F E = 1 ∧
        ℱ = {A : Submodule F V | Module.finrank F A = k ∧ E ≤ A} := by
  classical
  have hstar_card : ∀ E : Submodule F V, Module.finrank F E = 1 →
      Nat.card {A : Submodule F V | Module.finrank F A = k ∧ E ≤ A} =
        qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) := fun E hE ↦ by
    change Nat.card {A : Submodule F V // Module.finrank F A = k ∧ E ≤ A} = _
    have heq : {A : Submodule F V // Module.finrank F A = k ∧ E ≤ A} ≃
        {A : Submodule F V //
          E ≤ A ∧ A ≤ (⊤ : Submodule F V) ∧ Module.finrank F A = Module.finrank F E + (k - 1)} :=
      Equiv.subtypeEquivRight fun A ↦ by
        simp only [le_top, true_and, hE]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩, fun ⟨h2, h1⟩ ↦ ⟨by omega, h2⟩⟩
    rw [Nat.card_congr heq, Submodule.natCard_le_and_le_and_finrank_eq (le_top : E ≤ ⊤) (k - 1),
      finrank_top, hE]
  constructor
  · intro hCard
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have h1 : Nat.card ↥ℱ = 1 := by simpa using hCard
      have : Finite V := Module.finite_of_finite F; have : Fintype ↥ℱ := Fintype.ofFinite ↥ℱ
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff] at h1
      obtain ⟨⟨E, hEmem⟩, huniq⟩ := h1
      refine ⟨E, hℱ E hEmem, Set.ext fun A ↦ ⟨fun hA ↦ ⟨hℱ A hA, ?_⟩, fun ⟨hA, hEA⟩ ↦ ?_⟩⟩
      · have hAE : A = E := congrArg Subtype.val (huniq ⟨A, hA⟩); rw [hAE]
      · exact (Submodule.eq_of_le_of_finrank_eq hEA (by rw [hℱ E hEmem, hA])) ▸ hEmem
    · have hu := sliceIndicator_mem_inclSubspace_one_of_ekr_eq hk2 hkV hℱ hInt hCard
      obtain ⟨w, hw⟩ := Grassmann.mem_inclSubspace_one_iff.mp hu
      have hpos : 0 < Nat.card ℱ := hCard ▸ Nat.qBinom_pos (Nat.card F) (by omega)
      have : Finite V := Module.finite_of_finite F
      obtain ⟨A₀, hA₀⟩ := (Nat.card_pos_iff.mp hpos).1
      let A₀' : Grassmann.Slice F V k := ⟨A₀, hℱ A₀ hA₀⟩
      have hsumA₀ : ∑ L : Grassmann.Slice F V 1,
          @ite ℝ (L.val ≤ A₀'.val) (Classical.propDecidable _) (w L) 0 = 1 := by
        rw [← hw A₀', Grassmann.sliceIndicator_apply]; simp only [A₀', hA₀, ↓reduceIte]
      have hex_E : ∃ E : Grassmann.Slice F V 1, w E ≠ 0 := by
        by_contra hall0; push Not at hall0; simp [hall0] at hsumA₀
      obtain ⟨E, hEw⟩ := hex_E
      have hEA : ∀ A₁ ∈ ℱ, E.val ≤ A₁ := fun A₁ hA₁ ↦ by
        by_contra hnot
        have hdisjEA : Disjoint E.val A₁ := disjoint_of_finrank_one_not_le E.property hnot
        have hdim_sup : Module.finrank F ↥(A₁ ⊔ E.val) = k + 1 := by
          have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A₁ E.val
          rw [disjoint_iff.mp hdisjEA.symm, finrank_bot, hℱ A₁ hA₁, E.property] at hgrass; omega
        obtain ⟨D, hD⟩ := Submodule.exists_isCompl (A₁ ⊔ E.val)
        have hdimD : Module.finrank F D = Module.finrank F V - (k + 1) := by
          have := Submodule.finrank_add_eq_of_isCompl hD; omega
        obtain ⟨D₀, hD₀D, hdimD₀⟩ := Submodule.exists_le_and_finrank_eq D (h := k) (by omega)
        let H := E.val ⊔ D₀
        have hdisjED₀ : Disjoint E.val D₀ := by
          rw [disjoint_iff, Submodule.eq_bot_iff]; intro x ⟨hxE, hxD₀⟩
          exact (Submodule.mem_bot F).mp
            (hD.inf_eq_bot ▸ ⟨Submodule.mem_sup_right hxE, hD₀D hxD₀⟩)
        have hH : Module.finrank F H = k + 1 := by
          dsimp only [H]
          have hgrass := Submodule.finrank_sup_add_finrank_inf_eq E.val D₀
          rw [disjoint_iff.mp hdisjED₀, finrank_bot, E.property, hdimD₀] at hgrass; omega
        have hdisjHA₁ : Disjoint H A₁ := by
          rw [disjoint_iff, Submodule.eq_bot_iff]; intro x ⟨hxH, hxA₁⟩
          obtain ⟨e, heE, d, hdD₀, rfl⟩ := Submodule.mem_sup.mp hxH
          have hd_sup : d ∈ A₁ ⊔ E.val := by
            rw [show d = (e + d) - e by abel]
            exact Submodule.sub_mem _ (Submodule.mem_sup_left hxA₁) (Submodule.mem_sup_right heE)
          have hd0 : d = 0 := (Submodule.mem_bot F).mp (hD.inf_eq_bot ▸ ⟨hd_sup, hD₀D hdD₀⟩)
          have he0 : e = 0 := hdisjEA.le_bot ⟨heE, by simpa [hd0] using hxA₁⟩
          simp [he0, hd0]
        have hno : ∀ B : Submodule F V, B ≤ H → Module.finrank F B = k → B ∉ ℱ :=
          fun B hBH _ hBℱ ↦ hInt B hBℱ A₁ hA₁ (hdisjHA₁.mono_left hBH)
        exact hEw (line_weight_zero_of_no_mem_subspace hk2 hw hH hno le_sup_left)
      refine ⟨E.val, E.property, ?_⟩
      let 𝒮 : Set (Submodule F V) := {A : Submodule F V | Module.finrank F A = k ∧ E.val ≤ A}
      have hsub : ℱ ⊆ 𝒮 := fun A hA ↦ ⟨hℱ A hA, hEA A hA⟩
      have : Fintype (Submodule F V) := Fintype.ofFinite _; have : Fintype ↥𝒮 := Fintype.ofFinite _
      have hfin : (Finset.univ.filter (· ∈ ℱ)) = (Finset.univ.filter (· ∈ 𝒮)) :=
        Finset.eq_of_subset_of_card_le
          (fun A hA ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ A, hsub (Finset.mem_filter.mp hA).2⟩)
          (by rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
            ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hCard, hstar_card E.val E.property])
      ext A; simpa [𝒮] using Finset.ext_iff.mp hfin A
  · rintro ⟨E, hE, rfl⟩; exact hstar_card E hE

end EKRStarRigidity

end Submodule

/-! ### 5. Non-vacuity witnesses on `Fin 5 → ZMod 2` -/

section FinFiveZModTwoWitnesses

private abbrev V₂₅ := Fin 5 → ZMod 2

private def stdVec₂₅ (i : Fin 5) : V₂₅ := Pi.single i 1

private def coordLine₂₅ (i : Fin 5) : Submodule (ZMod 2) V₂₅ := ZMod 2 ∙ stdVec₂₅ i

private def coordPlane₂₅ (i j : Fin 5) : Submodule (ZMod 2) V₂₅ := coordLine₂₅ i ⊔ coordLine₂₅ j

private lemma stdVec₂₅_ne_zero (i : Fin 5) : stdVec₂₅ i ≠ 0 := fun h ↦ by
  simpa [stdVec₂₅] using congr_fun h i

private lemma finrank_coordLine₂₅ (i : Fin 5) : Module.finrank (ZMod 2) (coordLine₂₅ i) = 1 :=
  finrank_span_singleton (stdVec₂₅_ne_zero i)

private lemma notMem_coordLine₂₅ {i j : Fin 5} (hij : i ≠ j) : stdVec₂₅ i ∉ coordLine₂₅ j := by
  intro h; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  simpa [stdVec₂₅, Pi.single_eq_of_ne hij] using congr_fun hc i

private lemma finrank_coordPlane₂₅ {i j : Fin 5} (hij : i ≠ j) :
    Module.finrank (ZMod 2) (coordPlane₂₅ i j) = 2 :=
  (Submodule.finrank_sup_span_singleton (notMem_coordLine₂₅ hij.symm)).trans
    (by rw [finrank_coordLine₂₅ i])

private lemma not_coordLine₂₅_le_coordPlane₂₅ {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) :
    ¬ coordLine₂₅ i ≤ coordPlane₂₅ j k := by
  intro hle
  obtain ⟨u, hu, w, hw, huw⟩ :=
    Submodule.mem_sup.mp (hle (Submodule.mem_span_singleton_self (stdVec₂₅ i)))
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hi := congr_fun huw i
  simp [stdVec₂₅, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik] at hi

/-- Non-vacuity witness on `Fin 5 → ZMod 2` for minimum `1`-degree, double counting, and
Frankl–Wilson point-star cardinality. -/
theorem Submodule.minDegreeAt_witness_fin_five_zmod_two :
    ∃ (E : Submodule (ZMod 2) (Fin 5 → ZMod 2))
      (ℱ : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))),
      Module.finrank (ZMod 2) E = 1 ∧
      (∀ A ∈ ℱ, Module.finrank (ZMod 2) A = 2) ∧
      (∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ¬ Disjoint A₁ A₂) ∧
      Submodule.minDegreeAt (ZMod 2) ℱ 1 = 1 ∧
      Nat.card ℱ = 15 ∧
      (∑ S : Grassmann.Slice (ZMod 2) (Fin 5 → ZMod 2) 1,
        Submodule.subspaceDeg ℱ S.val) = 45 := by
  let E := coordLine₂₅ 0
  let ℱ : Set (Submodule (ZMod 2) V₂₅) := {A | Module.finrank (ZMod 2) A = 2 ∧ E ≤ A}
  have hE : Module.finrank (ZMod 2) E = 1 := finrank_coordLine₂₅ 0
  have hℱ : ∀ A ∈ ℱ, Module.finrank (ZMod 2) A = 2 := fun _ h ↦ h.1
  have hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ¬ Disjoint A₁ A₂ := fun A₁ h₁ A₂ h₂ hd ↦ by
    have hbot : E ≤ ⊥ := hd.le_bot.trans' (le_inf h₁.2 h₂.2)
    have : Module.finrank (ZMod 2) E = 0 := by rw [le_bot_iff.mp hbot, finrank_bot]
    omega
  have hCard : Nat.card ℱ = 15 := by
    have h := (Submodule.natCard_eq_qBinom_pred_iff_exists_pointStar (F := ZMod 2) (V := V₂₅)
      (k := 2) (by decide) (by rw [Module.finrank_fin_fun]) hℱ hInt).mpr ⟨E, hE, rfl⟩
    rw [Nat.card_zmod, Module.finrank_fin_fun] at h; exact h.trans (by decide)
  have hSum : (∑ S : Grassmann.Slice (ZMod 2) V₂₅ 1, Submodule.subspaceDeg ℱ S.val) = 45 := by
    rw [Submodule.sum_subspaceDeg_slice hℱ, hCard, Nat.card_zmod]; decide
  have hMin : Submodule.minDegreeAt (ZMod 2) ℱ 1 = 1 := by
    apply le_antisymm
    · refine (Submodule.minDegreeAt_le_iff (F := ZMod 2) (V := V₂₅)
        (by rw [Module.finrank_fin_fun]; decide)).mpr ⟨coordLine₂₅ 1, finrank_coordLine₂₅ 1, ?_⟩
      have : Fintype {A : Submodule (ZMod 2) V₂₅ // A ∈ ℱ ∧ coordLine₂₅ 1 ≤ A} :=
        Fintype.ofFinite _
      rw [Submodule.subspaceDeg_def, Nat.card_eq_fintype_card, Fintype.card_le_one_iff]
      rintro ⟨A₁, h₁, hS₁⟩ ⟨A₂, h₂, hS₂⟩; refine Subtype.ext ?_
      have hdisj : Disjoint E (coordLine₂₅ 1) :=
        Submodule.disjoint_of_finrank_one_not_le hE fun hle1 ↦
          notMem_coordLine₂₅ (by decide : (0 : Fin 5) ≠ 1)
            (hle1 (Submodule.mem_span_singleton_self (stdVec₂₅ 0)))
      have hdim_sup : Module.finrank (ZMod 2) ↥(E ⊔ coordLine₂₅ 1) = 2 := by
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq E (coordLine₂₅ 1)
        rw [disjoint_iff.mp hdisj, finrank_bot, hE, finrank_coordLine₂₅ 1] at hgrass; omega
      exact (Submodule.eq_of_le_of_finrank_eq (sup_le h₁.2 hS₁) (by rw [hdim_sup, h₁.1])).symm.trans
        (Submodule.eq_of_le_of_finrank_eq (sup_le h₂.2 hS₂) (by rw [hdim_sup, h₂.1]))
    · refine (Submodule.le_minDegreeAt_iff (F := ZMod 2) (V := V₂₅)
        (by rw [Module.finrank_fin_fun]; decide)).mpr fun S hS ↦ ?_
      rw [Submodule.subspaceDeg_def]
      refine Nat.succ_le_of_lt (Nat.card_pos_iff.mpr ⟨?_, Subtype.finite⟩)
      by_cases hES : E ≤ S
      · have hEeqS : E = S := Submodule.eq_of_le_of_finrank_eq hES (by rw [hE, hS])
        exact ⟨⟨coordPlane₂₅ 0 1, ⟨finrank_coordPlane₂₅ (by decide), le_sup_left⟩,
          hEeqS ▸ le_sup_left⟩⟩
      · have hdisj : Disjoint E S := Submodule.disjoint_of_finrank_one_not_le hE hES
        have hdim_sup : Module.finrank (ZMod 2) ↥(E ⊔ S) = 2 := by
          have hgrass := Submodule.finrank_sup_add_finrank_inf_eq E S
          rw [disjoint_iff.mp hdisj, finrank_bot, hE, hS] at hgrass; omega
        exact ⟨⟨E ⊔ S, ⟨hdim_sup, le_sup_left⟩, le_sup_right⟩⟩
  exact ⟨E, ℱ, hE, hℱ, hInt, hMin, hCard, hSum⟩

/-- Non-vacuity and eigenvalue witness for `Grassmann.kneserOp` and the Gram inclusion operator
`Grassmann.inclOp ∘ Grassmann.inclOpAdj` on `Fin 5 → ZMod 2`. -/
theorem Grassmann.kneserOp_inclOp_comp_inclOpAdj_witness_fin_five_zmod_two :
    ∃ v : Grassmann.Space (ZMod 2) (Fin 5 → ZMod 2) 2, v ≠ 0 ∧
      v ∈ Grassmann.harmonicSubspace (ZMod 2) (Fin 5 → ZMod 2) 2 1 ∧
      Grassmann.kneserOp (ZMod 2) (Fin 5 → ZMod 2) 2 v = (-12 : ℝ) • v ∧
      Grassmann.inclOp (ZMod 2) (Fin 5 → ZMod 2) 1 2
        (Grassmann.inclOpAdj (ZMod 2) (Fin 5 → ZMod 2) 1 2 v) = (14 : ℝ) • v ∧
      Grassmann.inclOp (ZMod 2) (Fin 5 → ZMod 2) 0 2
        (Grassmann.inclOpAdj (ZMod 2) (Fin 5 → ZMod 2) 0 2 v) = 0 := by
  classical
  let L₀ : Grassmann.Slice (ZMod 2) V₂₅ 1 := ⟨coordLine₂₅ 0, finrank_coordLine₂₅ 0⟩
  let L₁ : Grassmann.Slice (ZMod 2) V₂₅ 1 := ⟨coordLine₂₅ 1, finrank_coordLine₂₅ 1⟩
  let P₀₂ : Grassmann.Slice (ZMod 2) V₂₅ 2 := ⟨coordPlane₂₅ 0 2, finrank_coordPlane₂₅ (by decide)⟩
  let f₀ : Grassmann.Slice (ZMod 2) V₂₅ 1 → ℝ := Pi.single (M := fun _ ↦ ℝ) L₀ 1
  let f₁ : Grassmann.Slice (ZMod 2) V₂₅ 1 → ℝ := Pi.single (M := fun _ ↦ ℝ) L₁ 1
  let v : Grassmann.Space (ZMod 2) V₂₅ 2 :=
    Grassmann.inclOp (ZMod 2) V₂₅ 1 2 (WithLp.toLp 2 f₀ - WithLp.toLp 2 f₁)
  have hyker : Grassmann.inclOpAdj (ZMod 2) V₂₅ 0 1 (WithLp.toLp 2 f₀ - WithLp.toLp 2 f₁) = 0 := by
    ext B; rw [Grassmann.inclOpAdj_apply]
    have hbot : B.val = ⊥ := Submodule.finrank_eq_zero.mp B.property
    have hsum1 : ∀ L : Grassmann.Slice (ZMod 2) V₂₅ 1,
        ∑ A : Grassmann.Slice (ZMod 2) V₂₅ 1,
          @ite ℝ (B.val ≤ A.val) (Classical.propDecidable _) (Pi.single (M := fun _ ↦ ℝ) L 1 A) 0 =
          1 := fun L ↦ by
      rw [Finset.sum_eq_single L]
      · simp [hbot]
      · intro A _ hAL; simp [Pi.single_eq_of_ne hAL]
      · intro h; exact absurd (Finset.mem_univ L) h
    have hsplit : (∑ A : Grassmann.Slice (ZMod 2) V₂₅ 1,
        @ite ℝ (B.val ≤ A.val) (Classical.propDecidable _) (f₀ A - f₁ A) 0) =
        (∑ A : Grassmann.Slice (ZMod 2) V₂₅ 1,
          @ite ℝ (B.val ≤ A.val) (Classical.propDecidable _) (f₀ A) 0) -
        (∑ A : Grassmann.Slice (ZMod 2) V₂₅ 1,
          @ite ℝ (B.val ≤ A.val) (Classical.propDecidable _) (f₁ A) 0) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> ring
    change (∑ A, @ite ℝ (B.val ≤ A.val) (Classical.propDecidable _) (f₀ A - f₁ A) 0) = 0
    rw [hsplit, hsum1 L₀, hsum1 L₁, sub_self]
  have hv_mem : v ∈ Grassmann.harmonicSubspace (ZMod 2) V₂₅ 2 1 :=
    Grassmann.inclOp_mem_harmonicSubspace_of_ker (by decide : 1 ≤ 1) hyker
  have hd_apply : ∀ (L : Grassmann.Slice (ZMod 2) V₂₅ 1) (A : Grassmann.Slice (ZMod 2) V₂₅ 2),
      Grassmann.inclOp (ZMod 2) V₂₅ 1 2
        (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) L 1)) A =
        if L.val ≤ A.val then 1 else 0 := fun L A ↦ by
    rw [Grassmann.inclOp_apply, Finset.sum_eq_single L]
    · simp
    · intro J _ hJL; simp [Pi.single_eq_of_ne hJL]
    · intro hL; exact absurd (Finset.mem_univ L) hL
  have hvP : v P₀₂ = 1 := by
    dsimp only [v]; rw [map_sub, PiLp.sub_apply, hd_apply L₀ P₀₂, hd_apply L₁ P₀₂]
    have h0 : L₀.val ≤ P₀₂.val := le_sup_left
    have h1 : ¬ L₁.val ≤ P₀₂.val := not_coordLine₂₅_le_coordPlane₂₅ (by decide) (by decide)
    simp [h0, h1]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h0 : v P₀₂ = 0 := congr_fun (congr_arg WithLp.ofLp hv0) P₀₂; linarith
  have hkneser : Grassmann.kneserOp (ZMod 2) V₂₅ 2 v = (-12 : ℝ) • v := by
    rw [Grassmann.kneserOp_apply_of_mem_harmonicSubspace hv_mem, Nat.card_zmod,
      Module.finrank_fin_fun]
    congr 1; rw [show (5 - 2 - 1 : ℕ) = 2 by rfl, show (2 - 1 : ℕ) = 1 by rfl,
      ← qBinom_natCast (R := ℝ), show qBinom 2 2 1 = 3 by decide]; norm_num
  have hgram : Grassmann.inclOp (ZMod 2) V₂₅ 1 2
      (Grassmann.inclOpAdj (ZMod 2) V₂₅ 1 2 v) = (14 : ℝ) • v := by
    rw [Grassmann.inclOp_comp_inclOpAdj_apply_of_mem_harmonicSubspace
      (by rw [Module.finrank_fin_fun]; decide) (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) hv_mem,
      Nat.card_zmod, Module.finrank_fin_fun]
    congr 1; rw [show (2 - 1 : ℕ) = 1 by rfl, show (5 - 1 - 1 : ℕ) = 3 by rfl, qBinom_self,
      ← qBinom_natCast (R := ℝ), show qBinom 2 3 1 = 7 by decide]; norm_num
  exact ⟨v, hv_ne, hv_mem, hkneser, hgram,
    Grassmann.inclOp_comp_inclOpAdj_eq_zero_of_lt (by decide : 1 ≤ 2) (by decide : 0 < 1) hv_mem⟩

end FinFiveZModTwoWitnesses

end

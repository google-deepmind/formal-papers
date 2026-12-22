module

public import PaperLib.Combinatorics.AssociationScheme.JordanConfig

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Symmetric Regularity and Nonregular Bipartition of Jordan Schemes

Foundational structural theorems of Muzychuk, Reichard, and Klin (`[MuzReiKli22]`) for finite
relational and matrix Jordan schemes:
1. Out-degree plus in-degree constancy
   $d_s(x) + d_{s^{\mathsf{T}}}(x) = p_{\{s, s^{\mathsf{T}}\}}^{1_X}$
   for every basic relation $s$ of a relational Jordan scheme, and immediate regularity of every
   symmetric relational and matrix Jordan scheme (`IsRelJordanScheme.isRegular_of_isSymmetric`).
2. Canonical balanced bipartition theorem (`IsRelJordanScheme.exists_bipartition_of_not_isRegular`,
   `[MuzReiKli22, Prop. 2.2]`): every nonregular relational Jordan scheme $(X, S)$ admits a
   partition $X = X_0 \sqcup X_1$ with $|X_0| = |X_1|$ such that every regular basis relation lies
   in $(X_0 \times X_0) \cup (X_1 \times X_1)$ while every nonregular basis relation lies in
   either $X_0 \times X_1$ or $X_1 \times X_0$, together with bipartite degree and cardinality laws.
3. Non-degenerate finite witnesses on `trivialRelRainbow` and `finTwoNonregularRainbow`.

## Main declarations

* `AssociationScheme.IsRelJordanScheme.ncard_relNbhd_add_relTranspose`,
  `AssociationScheme.IsRelJordanScheme.two_mul_ncard_relNbhd_of_isSymmetric`,
  `AssociationScheme.IsRelJordanScheme.isRegular_of_isSymmetric`,
  `AssociationScheme.IsJordanScheme.isRegular_of_isSymmetric`,
  `AssociationScheme.IsJordanScheme.isColRegular_of_isSymmetric`: out/in-degree sum constancy and
  regularity of symmetric Jordan schemes.
* `AssociationScheme.IsRelJordanScheme.exists_bipartition_of_not_isRegular`,
  `AssociationScheme.IsRelJordanScheme.ncard_relNbhd_of_subset_bipartite`,
  `AssociationScheme.IsRelJordanScheme.ncard_of_subset_bipartite`: balanced bipartition of
  nonregular Jordan schemes and bipartite valency/cardinality identities.
* `AssociationScheme.isRegularRelRainbow_of_trivialRelRainbow`,
  `AssociationScheme.bipartition_finTwoNonregularRainbow`: concrete symmetric and nonregular
  witnesses.

## References

* Mikhail Muzychuk, Christian Pech, Andrew Woldar, *Classification of thin Jordan schemes*,
  arXiv:2509.04068 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix
namespace AssociationScheme

/-! ### Section 1: Degree-Sum Constancy and Symmetric Jordan Scheme Regularity -/

section SymmetricRegularity
universe u
variable {X : Type u}

/-- In any relational Jordan scheme on $X$, the sum of out-degree and in-degree
of a vertex $x$ in any basic relation $s \in S$ is constant and equals
$p_{\{s, s^{\mathsf{T}}\}}^{1_X}$. -/
theorem IsRelJordanScheme.ncard_relNbhd_add_relTranspose {S : Set (Set (X × X))}
    (hS : IsRelJordanScheme S) {s : Set (X × X)} (hs : s ∈ S) (x : X) :
    (relNbhd s x).ncard + (relNbhd (relTranspose s) x).ncard =
      jordanIntersectionNumber s (relTranspose s) (fullDiagRel X) := by
  have hst : relTranspose s ∈ S := hS.isRelJordanConfig.isRelRainbow.relTranspose_mem hs
  have heq := hS.isRelJordanConfig.jordanInterCount_eq hs hst hS.isHomogeneous
    (mem_fullDiagRel_iff.mpr rfl : (x, x) ∈ fullDiagRel X)
  rw [← heq, jordanInterCount_def, relTranspose_relTranspose, Set.inter_self, Set.inter_self]

/-- In a symmetric relational Jordan scheme on $X$, twice the out-degree of any vertex $x$ in a
basic relation $s \in S$ equals $p_{\{s, s^{\mathsf{T}}\}}^{1_X}$. -/
theorem IsRelJordanScheme.two_mul_ncard_relNbhd_of_isSymmetric {S : Set (Set (X × X))}
    (hS : IsRelJordanScheme S) (hsym : IsSymmetricRelRainbow S) {s : Set (X × X)} (hs : s ∈ S)
    (x : X) :
    2 * (relNbhd s x).ncard = jordanIntersectionNumber s (relTranspose s) (fullDiagRel X) := by
  have hsum := hS.ncard_relNbhd_add_relTranspose hs x
  conv_lhs at hsum => rw [hsym s hs]
  omega

/-- Every symmetric relational Jordan scheme is regular. -/
theorem IsRelJordanScheme.isRegular_of_isSymmetric {S : Set (Set (X × X))}
    (hS : IsRelJordanScheme S) (hsym : IsSymmetricRelRainbow S) : IsRegularRelRainbow S := by
  intro s hs
  refine ⟨jordanIntersectionNumber s (relTranspose s) (fullDiagRel X) / 2, fun x ↦ ?_⟩
  have htwo := hS.two_mul_ncard_relNbhd_of_isSymmetric hsym hs x
  omega

/-- Every symmetric complex matrix Jordan scheme is row-regular (and hence column-regular by
symmetry; see `IsJordanScheme.isColRegular_of_isSymmetric`). -/
theorem IsJordanScheme.isRegular_of_isSymmetric {I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    {i₀ : I} {A : I → Matrix X X ℂ} (hJ : IsJordanScheme i₀ A) (hsym : ∀ i, (A i)ᵀ = A i) :
    ∀ i, ∃ n : ℕ, ∀ x : X, (Finset.univ.filter fun y : X ↦ A i x y = 1).card = n := by
  classical
  intro i
  obtain ⟨p, hp⟩ := hJ.1.2.2.2.2.2 i i
  rw [jordanMul_self] at hp
  have hdiag : ∀ x : X, (A i * A i) x x = p i₀ := fun x ↦ by
    have hev := congr_fun (congr_fun hp x) x
    rw [Matrix.sum_apply, Finset.sum_eq_single i₀] at hev
    · have h1 : A i₀ x x = 1 := by rw [hJ.2, Matrix.one_apply_eq]
      simpa [h1] using hev
    · intro k _ hki
      have h0 : A k x x = 0 :=
        apply_eq_zero_of_ne_of_sum_allOnes hJ.1.1 hJ.1.2.2.2.1 (by rw [hJ.2, Matrix.one_apply_eq])
          hki
      simp [h0]
    · exact fun habs ↦ absurd (Finset.mem_univ i₀) habs
  rcases isEmpty_or_nonempty X with hemp | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ hemp.elim x⟩
  · refine ⟨(Finset.univ.filter fun y : X ↦ A i x₀ y = 1).card, fun x ↦ ?_⟩
    have hmul : ∀ u : X, ((Finset.univ.filter fun y : X ↦ A i u y = 1).card : ℂ) = p i₀ :=
      fun u ↦ by
        have hm := mul_transpose_diag_eq_card_filter (hJ.1.1 i) u
        rw [hsym i] at hm
        exact hm.symm.trans (hdiag u)
    exact Nat.cast_injective ((hmul x).trans (hmul x₀).symm)

/-- Every symmetric complex matrix Jordan scheme is column-regular (immediate from row-regularity
and `(A i)ᵀ = A i`). -/
theorem IsJordanScheme.isColRegular_of_isSymmetric {I : Type*} [Fintype X] [DecidableEq X]
    [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ} (hJ : IsJordanScheme i₀ A)
    (hsym : ∀ i, (A i)ᵀ = A i) :
    ∀ i, ∃ n : ℕ, ∀ y : X, (Finset.univ.filter fun x : X ↦ A i x y = 1).card = n := by
  intro i
  obtain ⟨n, hn⟩ := hJ.isRegular_of_isSymmetric hsym i
  refine ⟨n, fun y ↦ ?_⟩
  rw [← hn y]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hxy : A i x y = A i y x := by
    have h := congr_fun (congr_fun (hsym i) y) x
    rwa [Matrix.transpose_apply] at h
  rw [hxy]

end SymmetricRegularity

/-! ### Section 2: Balanced Bipartition of Nonregular Jordan Schemes -/

section NonregularBipartition
universe u
variable {X : Type u}

private def relOutDeg [Fintype X] (s : Set (X × X)) [DecidableRel fun x y : X ↦ (x, y) ∈ s]
    (x : X) : ℕ :=
  (Finset.univ.filter fun y : X ↦ (x, y) ∈ s).card

private def relInDeg [Fintype X] (s : Set (X × X)) [DecidableRel fun x y : X ↦ (x, y) ∈ s]
    (x : X) : ℕ :=
  (Finset.univ.filter fun y : X ↦ (y, x) ∈ s).card

private def degDiffInt [Fintype X] (s : Set (X × X)) [DecidableRel fun x y : X ↦ (x, y) ∈ s]
    (x : X) : ℤ :=
  (relOutDeg s x : ℤ) - (relInDeg s x : ℤ)

private lemma sum_relOutDeg_eq_sum_relInDeg [Fintype X] (s : Set (X × X))
    [DecidableRel fun x y : X ↦ (x, y) ∈ s] :
    ∑ x : X, relOutDeg s x = ∑ x : X, relInDeg s x := by
  simp only [relOutDeg, relInDeg, Finset.card_filter]
  exact Finset.sum_comm

private lemma sum_degDiffInt_eq_zero [Fintype X] (s : Set (X × X))
    [DecidableRel fun x y : X ↦ (x, y) ∈ s] :
    ∑ x : X, degDiffInt s x = 0 := by
  simp only [degDiffInt, Finset.sum_sub_distrib, ← Nat.cast_sum, sum_relOutDeg_eq_sum_relInDeg,
    sub_self]

private lemma relOutDeg_add_relInDeg [Fintype X] {S : Set (Set (X × X))}
    (hS : IsRelJordanScheme S) {s : Set (X × X)} (hs : s ∈ S)
    [DecidableRel fun x y : X ↦ (x, y) ∈ s] (x : X) :
    relOutDeg s x + relInDeg s x = jordanIntersectionNumber s (relTranspose s) (fullDiagRel X) := by
  classical
  have hout : relOutDeg s x = (relNbhd s x).ncard := by
    rw [relOutDeg, ← Set.ncard_coe_finset]; congr 1; ext y; simp
  have hin : relInDeg s x = (relNbhd (relTranspose s) x).ncard := by
    rw [relInDeg, ← Set.ncard_coe_finset]; congr 1; ext y; simp
  rw [hout, hin]
  exact hS.ncard_relNbhd_add_relTranspose hs x

private lemma degDiffInt_eq_zero_iff_isRegularRel [Fintype X] [Nonempty X] {S : Set (Set (X × X))}
    (hS : IsRelJordanScheme S) {s : Set (X × X)} (hs : s ∈ S)
    [DecidableRel fun x y : X ↦ (x, y) ∈ s] :
    (∀ x : X, degDiffInt s x = 0) ↔ IsRegularRel s := by
  classical
  refine ⟨fun h ↦ ?_, fun hreg x ↦ ?_⟩
  · let k := jordanIntersectionNumber s (relTranspose s) (fullDiagRel X)
    refine ⟨k / 2, fun x ↦ ?_⟩
    have hsum := relOutDeg_add_relInDeg hS hs x
    have hx := h x; dsimp only [degDiffInt] at hx
    have heq : relOutDeg s x = relInDeg s x := by omega
    rw [← card_filter_eq_ncard_relNbhd]; change relOutDeg s x = k / 2; omega
  · obtain ⟨n, hn⟩ := hreg
    have hout : ∀ u : X, relOutDeg s u = n := fun u ↦ by
      rw [relOutDeg, card_filter_eq_ncard_relNbhd, hn u]
    have hsum1 : ∑ u : X, relInDeg s u = Fintype.card X * n := by
      rw [← sum_relOutDeg_eq_sum_relInDeg]
      simp [hout, Finset.sum_const]
    have hsum2 : ∑ u : X, (relOutDeg s u + relInDeg s u) =
        Fintype.card X * jordanIntersectionNumber s (relTranspose s) (fullDiagRel X) := by
      simp_rw [relOutDeg_add_relInDeg hS hs, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Finset.sum_add_distrib, show ∑ u : X, relOutDeg s u = Fintype.card X * n from by
      simp [hout, Finset.sum_const], hsum1] at hsum2
    have hcard : 0 < Fintype.card X := Fintype.card_pos
    have hkn : 2 * n = jordanIntersectionNumber s (relTranspose s) (fullDiagRel X) := by nlinarith
    have hsumx := relOutDeg_add_relInDeg hS hs x
    have hox := hout x
    dsimp only [degDiffInt]; omega

private lemma diffMatrix_mem_algebra [Fintype X] [DecidableEq X] {S : Set (Set (X × X))}
    (hS : IsRelJordanScheme S) {s : Set (X × X)} (hs : s ∈ S)
    [DecidableRel fun x y : X ↦ (x, y) ∈ s] :
    Matrix.of (fun x y : X ↦ (degDiffInt s x : ℂ) - (degDiffInt s y : ℂ)) ∈
      coherentJordanAlgebra ℂ hS.isRelJordanConfig := by
  classical
  let A := coherentJordanAlgebra ℂ hS.isRelJordanConfig
  let M : Matrix X X ℂ := relAdjMatrix ℂ s - relAdjMatrix ℂ (relTranspose s)
  have hM : M ∈ A :=
    A.sub_mem
      (CoherentJordanAlgebra.mem_toRainbowAlgebra.mp
        ((toRainbowAlgebra_coherentJordanAlgebra ℂ hS.isRelJordanConfig).symm ▸
          relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelJordanConfig.isRelRainbow hs))
      (CoherentJordanAlgebra.mem_toRainbowAlgebra.mp
        ((toRainbowAlgebra_coherentJordanAlgebra ℂ hS.isRelJordanConfig).symm ▸
          relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelJordanConfig.isRelRainbow
            (hS.isRelJordanConfig.isRelRainbow.relTranspose_mem hs)))
  have hJ : (2 : ℂ) • jordanMul M (allOnes X ℂ) ∈ A :=
    A.smul_mem 2 (A.jordanMul_mem hM A.allOnes_mem)
  have heq : (2 : ℂ) • jordanMul M (allOnes X ℂ) =
      Matrix.of (fun x y : X ↦ (degDiffInt s x : ℂ) - (degDiffInt s y : ℂ)) := by
    rw [two_smul_jordanMul]
    ext x y
    have hrow : ∀ (r : Set (X × X)) [DecidableRel fun a b : X ↦ (a, b) ∈ r] (u v : X),
        (relAdjMatrix ℂ r * allOnes X ℂ) u v =
          ((Finset.univ.filter fun z : X ↦ (u, z) ∈ r).card : ℂ) := fun r _ u v ↦ by
      rw [Matrix.mul_apply]
      have hterm : ∀ z : X, relAdjMatrix ℂ r u z * allOnes X ℂ z v =
          if (u, z) ∈ r then (1 : ℂ) else 0 := fun z ↦ by
        by_cases hzu : (u, z) ∈ r <;> simp [hzu]
      simp_rw [hterm, Finset.sum_boole]
    have hcol : ∀ (r : Set (X × X)) [DecidableRel fun a b : X ↦ (a, b) ∈ r] (u v : X),
        (allOnes X ℂ * relAdjMatrix ℂ r) u v =
          ((Finset.univ.filter fun z : X ↦ (z, v) ∈ r).card : ℂ) := fun r _ u v ↦ by
      rw [Matrix.mul_apply]
      have hterm : ∀ z : X, allOnes X ℂ u z * relAdjMatrix ℂ r z v =
          if (z, v) ∈ r then (1 : ℂ) else 0 := fun z ↦ by
        by_cases hzv : (z, v) ∈ r <;> simp [hzv]
      simp_rw [hterm, Finset.sum_boole]
    simp only [M, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_apply, Matrix.sub_apply,
      Matrix.of_apply, hrow s x y, hrow (relTranspose s) x y, hcol s x y,
      hcol (relTranspose s) x y]
    have hin_eq : (Finset.univ.filter fun z : X ↦ (x, z) ∈ relTranspose s).card = relInDeg s x := by
      congr 1; ext z; simp [mem_relTranspose_iff]
    have hout_eq :
        (Finset.univ.filter fun z : X ↦ (z, y) ∈ relTranspose s).card = relOutDeg s y := by
      congr 1; ext z; simp [mem_relTranspose_iff]
    rw [hin_eq, hout_eq]
    change ((relOutDeg s x : ℂ) - (relInDeg s x : ℂ)) +
        ((relInDeg s y : ℂ) - (relOutDeg s y : ℂ)) =
      (degDiffInt s x : ℂ) - (degDiffInt s y : ℂ)
    simp only [degDiffInt, Int.cast_sub, Int.cast_natCast]; ring
  exact heq ▸ hJ

private lemma exists_pos_sign_of_not_isRegularRel [Fintype X] [DecidableEq X] [Nonempty X]
    {S : Set (Set (X × X))} (hS : IsRelJordanScheme S) {s : Set (X × X)} (hs : s ∈ S)
    (hnreg : ¬ IsRegularRel s) [DecidableRel fun x y : X ↦ (x, y) ∈ s] :
    ∃ (m : ℤ) (χ : X → ℤ), 0 < m ∧ (∀ x, χ x = 1 ∨ χ x = -1) ∧
      (∀ x, degDiffInt s x = m * χ x) ∧ (∑ x : X, χ x = 0) ∧
      Matrix.of (fun x y : X ↦ (χ x : ℂ) - (χ y : ℂ)) ∈
        coherentJordanAlgebra ℂ hS.isRelJordanConfig ∧
      Matrix.of (fun x y : X ↦ (χ x : ℂ) * (χ y : ℂ)) ∈
        coherentJordanAlgebra ℂ hS.isRelJordanConfig := by
  classical
  let A := coherentJordanAlgebra ℂ hS.isRelJordanConfig
  let D : Matrix X X ℂ := Matrix.of fun x y ↦ (degDiffInt s x : ℂ) - (degDiffInt s y : ℂ)
  have hD : D ∈ A := diffMatrix_mem_algebra hS hs
  have hD2 : D * D ∈ A := A.mul_self_mem hD
  let sqSum : ℂ := ∑ z : X, (degDiffInt s z : ℂ) ^ 2
  have hsum0 : ∑ z : X, (degDiffInt s z : ℂ) = 0 := by
    rw [← Int.cast_sum, sum_degDiffInt_eq_zero, Int.cast_zero]
  have hDD_eq : D * D = -(sqSum • allOnes X ℂ) -
      (Fintype.card X : ℂ) •
        Matrix.of fun x y : X ↦ (degDiffInt s x : ℂ) * (degDiffInt s y : ℂ) := by
    ext x y
    rw [Matrix.mul_apply]
    have hexp : ∀ z : X, D x z * D z y =
        ((degDiffInt s x : ℂ) * (degDiffInt s z : ℂ) - (degDiffInt s z : ℂ) ^ 2) -
        ((degDiffInt s x : ℂ) * (degDiffInt s y : ℂ) -
          (degDiffInt s y : ℂ) * (degDiffInt s z : ℂ)) := fun z ↦ by
      simp only [D, Matrix.of_apply]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hsum0, mul_zero, zero_sub]
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, allOnes_apply,
      Matrix.of_apply, smul_eq_mul, mul_one, sqSum]
    ring
  let P : Matrix X X ℂ := Matrix.of fun x y : X ↦ (degDiffInt s x : ℂ) * (degDiffInt s y : ℂ)
  have hP_eq : P = (-(Fintype.card X : ℂ))⁻¹ • (D * D + sqSum • allOnes X ℂ) := by
    have hcard : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hDD_eq]
    ext x y
    simp only [P, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      allOnes_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    field_simp
    ring
  have hP : P ∈ A := by
    rw [hP_eq]
    exact A.smul_mem _ (A.add_mem hD2 (A.smul_mem _ A.allOnes_mem))
  have hhom : A.toRainbowAlgebra.IsHomogeneous := by
    rw [toRainbowAlgebra_coherentJordanAlgebra]
    exact (isHomogeneous_rainbowAlgebra_iff (F := ℂ) hS.isRelJordanConfig.isRelRainbow).mpr
      hS.isHomogeneous
  obtain ⟨c, hc⟩ := RainbowAlgebra.isHomogeneous_iff_exists_diag_eq.mp hhom P
    (CoherentJordanAlgebra.mem_toRainbowAlgebra.mpr hP)
  have hne_zero : ∃ x₀ : X, degDiffInt s x₀ ≠ 0 := by
    by_contra! hall; exact hnreg ((degDiffInt_eq_zero_iff_isRegularRel hS hs).mp hall)
  obtain ⟨x₀, hx₀⟩ := hne_zero
  let m : ℤ := |degDiffInt s x₀|
  have hm_pos : 0 < m := abs_pos.mpr hx₀
  have hsq_eq : ∀ x : X, degDiffInt s x * degDiffInt s x = m * m := fun x ↦ by
    have hcx := (hc x).trans (hc x₀).symm
    simp only [P, Matrix.of_apply] at hcx
    have hcz : degDiffInt s x * degDiffInt s x = degDiffInt s x₀ * degDiffInt s x₀ :=
      Int.cast_injective (α := ℂ) (by simpa [Int.cast_mul] using hcx)
    have hm2 : m * m = degDiffInt s x₀ * degDiffInt s x₀ := by
      dsimp only [m]; rw [← sq, sq_abs, sq]
    exact hcz.trans hm2.symm
  let χ : X → ℤ := fun x ↦ if degDiffInt s x = m then 1 else -1
  have hχ_pm : ∀ x, χ x = 1 ∨ χ x = -1 := fun x ↦ by
    dsimp only [χ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hdeg_eq : ∀ x, degDiffInt s x = m * χ x := fun x ↦ by
    have hsq : (degDiffInt s x - m) * (degDiffInt s x + m) = 0 := by
      have := hsq_eq x; nlinarith
    rcases mul_eq_zero.mp hsq with hpos | hneg
    · have hxm : degDiffInt s x = m := sub_eq_zero.mp hpos
      simp [χ, hxm]
    · have hxm : degDiffInt s x = -m := eq_neg_of_add_eq_zero_left hneg
      have hne : degDiffInt s x ≠ m := by omega
      simp [χ, hxm]
  have hχ_sum : ∑ x : X, χ x = 0 := by
    have hm0 : m ≠ 0 := hm_pos.ne'
    have hmul : m * ∑ x : X, χ x = 0 := by
      rw [Finset.mul_sum]; simp_rw [← hdeg_eq, sum_degDiffInt_eq_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hm0
  have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm_pos.ne'
  have hB : Matrix.of (fun x y : X ↦ (χ x : ℂ) - (χ y : ℂ)) ∈ A := by
    have heq : Matrix.of (fun x y : X ↦ (χ x : ℂ) - (χ y : ℂ)) = (m : ℂ)⁻¹ • D := by
      ext x y
      simp only [D, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hdeg_eq, Int.cast_mul]
      field_simp
    exact heq ▸ A.smul_mem _ hD
  have hU : Matrix.of (fun x y : X ↦ (χ x : ℂ) * (χ y : ℂ)) ∈ A := by
    have heq : Matrix.of (fun x y : X ↦ (χ x : ℂ) * (χ y : ℂ)) = ((m : ℂ) ^ 2)⁻¹ • P := by
      ext x y
      simp only [P, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hdeg_eq, Int.cast_mul]
      field_simp
    exact heq ▸ A.smul_mem _ hP
  exact ⟨m, χ, hm_pos, hχ_pm, hdeg_eq, hχ_sum, hB, hU⟩

private lemma sign_eq_pm_of_both_mem [Fintype X] [DecidableEq X] [Nonempty X]
    {S : Set (Set (X × X))} (hS : IsRelJordanScheme S)
    {χ₁ χ₂ : X → ℤ} (hpm₁ : ∀ x, χ₁ x = 1 ∨ χ₁ x = -1) (hpm₂ : ∀ x, χ₂ x = 1 ∨ χ₂ x = -1)
    (hsum₁ : ∑ x : X, χ₁ x = 0) (hsum₂ : ∑ x : X, χ₂ x = 0)
    (hB₁ : Matrix.of (fun x y : X ↦ (χ₁ x : ℂ) - (χ₁ y : ℂ)) ∈
      coherentJordanAlgebra ℂ hS.isRelJordanConfig)
    (hB₂ : Matrix.of (fun x y : X ↦ (χ₂ x : ℂ) - (χ₂ y : ℂ)) ∈
      coherentJordanAlgebra ℂ hS.isRelJordanConfig) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ x : X, χ₂ x = ε * χ₁ x := by
  classical
  let A := coherentJordanAlgebra ℂ hS.isRelJordanConfig
  let B₁ : Matrix X X ℂ := Matrix.of fun x y ↦ (χ₁ x : ℂ) - (χ₁ y : ℂ)
  let B₂ : Matrix X X ℂ := Matrix.of fun x y ↦ (χ₂ x : ℂ) - (χ₂ y : ℂ)
  have hJ : (2 : ℂ) • jordanMul B₁ B₂ ∈ A := A.smul_mem 2 (A.jordanMul_mem hB₁ hB₂)
  let dot : ℂ := ∑ z : X, (χ₁ z : ℂ) * (χ₂ z : ℂ)
  have hs₁ : ∑ z : X, (χ₁ z : ℂ) = 0 := by rw [← Int.cast_sum, hsum₁, Int.cast_zero]
  have hs₂ : ∑ z : X, (χ₂ z : ℂ) = 0 := by rw [← Int.cast_sum, hsum₂, Int.cast_zero]
  have hmul₁₂ : B₁ * B₂ = -(dot • allOnes X ℂ) -
      (Fintype.card X : ℂ) • Matrix.of fun x y : X ↦ (χ₁ x : ℂ) * (χ₂ y : ℂ) := by
    ext x y; rw [Matrix.mul_apply]
    have hexp : ∀ z : X, B₁ x z * B₂ z y =
        ((χ₁ x : ℂ) * (χ₂ z : ℂ) - (χ₁ z : ℂ) * (χ₂ z : ℂ)) -
        ((χ₁ x : ℂ) * (χ₂ y : ℂ) - (χ₂ y : ℂ) * (χ₁ z : ℂ)) := fun z ↦ by
      simp only [B₁, B₂, Matrix.of_apply]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hs₁, hs₂, mul_zero, zero_sub]
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, allOnes_apply,
      Matrix.of_apply, smul_eq_mul, mul_one, dot]
    ring
  have hmul₂₁ : B₂ * B₁ = -(dot • allOnes X ℂ) -
      (Fintype.card X : ℂ) • Matrix.of fun x y : X ↦ (χ₂ x : ℂ) * (χ₁ y : ℂ) := by
    ext x y; rw [Matrix.mul_apply]
    have hexp : ∀ z : X, B₂ x z * B₁ z y =
        ((χ₂ x : ℂ) * (χ₁ z : ℂ) - (χ₁ z : ℂ) * (χ₂ z : ℂ)) -
        ((χ₂ x : ℂ) * (χ₁ y : ℂ) - (χ₁ y : ℂ) * (χ₂ z : ℂ)) := fun z ↦ by
      simp only [B₁, B₂, Matrix.of_apply]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hs₁, hs₂, mul_zero, zero_sub]
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, allOnes_apply,
      Matrix.of_apply, smul_eq_mul, mul_one, dot]
    ring
  let Q : Matrix X X ℂ := Matrix.of fun x y : X ↦ (χ₁ x : ℂ) * (χ₂ y : ℂ) + (χ₂ x : ℂ) * (χ₁ y : ℂ)
  have hQ_eq : Q = (-(Fintype.card X : ℂ))⁻¹ •
      ((2 : ℂ) • jordanMul B₁ B₂ + (2 * dot) • allOnes X ℂ) := by
    have hcard : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [two_smul_jordanMul, hmul₁₂, hmul₂₁]
    ext x y
    simp only [Q, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      allOnes_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    field_simp
    ring
  have hQ : Q ∈ A := by
    rw [hQ_eq]
    exact A.smul_mem _ (A.add_mem hJ (A.smul_mem _ A.allOnes_mem))
  have hhom : A.toRainbowAlgebra.IsHomogeneous := by
    rw [toRainbowAlgebra_coherentJordanAlgebra]
    exact (isHomogeneous_rainbowAlgebra_iff (F := ℂ) hS.isRelJordanConfig.isRelRainbow).mpr
      hS.isHomogeneous
  obtain ⟨c, hc⟩ := RainbowAlgebra.isHomogeneous_iff_exists_diag_eq.mp hhom Q
    (CoherentJordanAlgebra.mem_toRainbowAlgebra.mpr hQ)
  let x₀ := Classical.arbitrary X
  refine ⟨χ₁ x₀ * χ₂ x₀, ?_, fun x ↦ ?_⟩
  · rcases hpm₁ x₀ with h1 | h1 <;> rcases hpm₂ x₀ with h2 | h2 <;> simp [h1, h2]
  · have hdiag : Q x x = Q x₀ x₀ := (hc x).trans (hc x₀).symm
    simp only [Q, Matrix.of_apply] at hdiag
    have hint : χ₁ x * χ₂ x = χ₁ x₀ * χ₂ x₀ := Int.cast_injective (α := ℂ) (by
      have h2 : (2 : ℂ) * ((χ₁ x : ℂ) * (χ₂ x : ℂ)) = (2 : ℂ) * ((χ₁ x₀ : ℂ) * (χ₂ x₀ : ℂ)) :=
        calc (2 : ℂ) * ((χ₁ x : ℂ) * (χ₂ x : ℂ))
            = (χ₁ x : ℂ) * (χ₂ x : ℂ) + (χ₂ x : ℂ) * (χ₁ x : ℂ) := by ring
          _ = (χ₁ x₀ : ℂ) * (χ₂ x₀ : ℂ) + (χ₂ x₀ : ℂ) * (χ₁ x₀ : ℂ) := hdiag
          _ = (2 : ℂ) * ((χ₁ x₀ : ℂ) * (χ₂ x₀ : ℂ)) := by ring
      have hmul := mul_left_cancel₀ (two_ne_zero' ℂ) h2
      simpa [Int.cast_mul] using hmul)
    rcases hpm₁ x with hx | hx <;> rcases hpm₁ x₀ with hx₀ | hx₀ <;>
      rcases hpm₂ x with hy | hy <;> rcases hpm₂ x₀ with hy₀ | hy₀ <;>
      simp_all

/-- **Muzychuk--Reichard--Klin Bipartition Theorem** (`[MuzReiKli22, Prop. 2.2]`):
every nonregular relational Jordan scheme $(X, S)$ on a finite type admits a partition
$X = X_0 \sqcup X_1$ with $|X_0| = |X_1|$ (and $X_0, X_1$ nonempty) such that every regular
basic relation $s \in S$ is contained in $(X_0 \times X_0) \cup (X_1 \times X_1)$, while every
nonregular basic relation $s \in S$ is contained in either $X_0 \times X_1$ or $X_1 \times X_0$
(and conversely, $s \in S$ is regular iff $s \subseteq (X_0 \times X_0) \cup (X_1 \times X_1)$). -/
theorem IsRelJordanScheme.exists_bipartition_of_not_isRegular [Finite X] {S : Set (Set (X × X))}
    (hS : IsRelJordanScheme S) (hnreg : ¬ IsRegularRelRainbow S) :
    ∃ X₀ X₁ : Set X,
      X₀.Nonempty ∧ X₁.Nonempty ∧ X₀ ∪ X₁ = Set.univ ∧ Disjoint X₀ X₁ ∧
      X₀.ncard = X₁.ncard ∧
      (∀ s ∈ S, IsRegularRel s ↔ s ⊆ (X₀ ×ˢ X₀) ∪ (X₁ ×ˢ X₁)) ∧
      (∀ s ∈ S, ¬ IsRegularRel s → s ⊆ X₀ ×ˢ X₁ ∨ s ⊆ X₁ ×ˢ X₀) := by
  cases nonempty_fintype X; classical
  rcases isEmpty_or_nonempty X with hemp | hne
  · exfalso; exact hnreg fun _ _ ↦ ⟨0, fun x ↦ hemp.elim x⟩
  have hex_nreg : ∃ s₀ ∈ S, ¬ IsRegularRel s₀ := by
    by_contra! hall; exact hnreg hall
  obtain ⟨s₀, hs₀, hns₀⟩ := hex_nreg
  obtain ⟨m₀, χ₀, hm₀, hpm₀, _, hsum₀, hB₀, hU₀⟩ :=
    exists_pos_sign_of_not_isRegularRel hS hs₀ hns₀
  let A := coherentJordanAlgebra ℂ hS.isRelJordanConfig
  let X₀ : Set X := {x : X | χ₀ x = 1}
  let X₁ : Set X := {x : X | χ₀ x = -1}
  have huniv : X₀ ∪ X₁ = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, X₀, X₁]
    exact hpm₀ x
  have hdisj : Disjoint X₀ X₁ := Set.disjoint_left.mpr fun x hx₀ hx₁ ↦ by
    change χ₀ x = 1 at hx₀; change χ₀ x = -1 at hx₁; omega
  have hcard_eq : X₀.ncard = X₁.ncard := by
    let f₀ := Finset.univ.filter fun x : X ↦ χ₀ x = 1
    let f₁ := Finset.univ.filter fun x : X ↦ χ₀ x = -1
    have hsplit : ∑ x : X, χ₀ x = (f₀.card : ℤ) - (f₁.card : ℤ) := by
      have hterm : ∀ x : X, χ₀ x = (if χ₀ x = 1 then (1 : ℤ) else 0) -
          (if χ₀ x = -1 then (1 : ℤ) else 0) := fun x ↦ by
        rcases hpm₀ x with h | h <;> simp [h]
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_sub_distrib,
        Finset.sum_boole, Finset.sum_boole]
    rw [hsum₀] at hsplit
    have hc : f₀.card = f₁.card := by omega
    rw [← Set.ncard_coe_finset f₀, ← Set.ncard_coe_finset f₁,
      show (f₀ : Set X) = X₀ from by ext x; simp [f₀, X₀],
      show (f₁ : Set X) = X₁ from by ext x; simp [f₁, X₁]] at hc
    exact hc
  have hne₀₁ : X₀.Nonempty ∧ X₁.Nonempty := by
    rcases Set.eq_empty_or_nonempty X₀ with he | h0
    · have h1 : X₁ = Set.univ := by rw [← huniv, he, Set.empty_union]
      rw [he, Set.ncard_empty, h1, Set.ncard_univ, Nat.card_eq_fintype_card] at hcard_eq
      exact absurd hcard_eq.symm Fintype.card_ne_zero
    · exact ⟨h0, Set.nonempty_of_ncard_ne_zero (hcard_eq ▸ h0.ncard_pos.ne')⟩
  let B₀ : Matrix X X ℂ := Matrix.of fun x y ↦ (χ₀ x : ℂ) - (χ₀ y : ℂ)
  let U₀ : Matrix X X ℂ := Matrix.of fun x y ↦ (χ₀ x : ℂ) * (χ₀ y : ℂ)
  let Mdiag : Matrix X X ℂ := relAdjMatrix ℂ ((X₀ ×ˢ X₀) ∪ (X₁ ×ˢ X₁))
  let M01 : Matrix X X ℂ := relAdjMatrix ℂ (X₀ ×ˢ X₁)
  let M10 : Matrix X X ℂ := relAdjMatrix ℂ (X₁ ×ˢ X₀)
  have hMdiag_eq : Mdiag = (2 : ℂ)⁻¹ • (allOnes X ℂ + U₀) := by
    ext x y
    rcases hpm₀ x with hx | hx <;> rcases hpm₀ y with hy | hy
    · have hm : (x, y) ∈ (X₀ ×ˢ X₀) ∪ (X₁ ×ˢ X₁) := Or.inl ⟨hx, hy⟩
      simp [Mdiag, relAdjMatrix_apply_of_mem hm, U₀, hx, hy]; norm_num
    · have hm : (x, y) ∉ (X₀ ×ˢ X₀) ∪ (X₁ ×ˢ X₁) := by simp [X₀, X₁, hx, hy]
      simp [Mdiag, relAdjMatrix_apply_of_notMem hm, U₀, hx, hy]
    · have hm : (x, y) ∉ (X₀ ×ˢ X₀) ∪ (X₁ ×ˢ X₁) := by simp [X₀, X₁, hx, hy]
      simp [Mdiag, relAdjMatrix_apply_of_notMem hm, U₀, hx, hy]
    · have hm : (x, y) ∈ (X₀ ×ˢ X₀) ∪ (X₁ ×ˢ X₁) := Or.inr ⟨hx, hy⟩
      simp [Mdiag, relAdjMatrix_apply_of_mem hm, U₀, hx, hy]; norm_num
  have hM01_eq : M01 = (4 : ℂ)⁻¹ • (allOnes X ℂ - U₀ + B₀) := by
    ext x y
    rcases hpm₀ x with hx | hx <;> rcases hpm₀ y with hy | hy
    · have hm : (x, y) ∉ X₀ ×ˢ X₁ := by simp [X₀, X₁, hx, hy]
      simp [M01, relAdjMatrix_apply_of_notMem hm, U₀, B₀, hx, hy]
    · have hm : (x, y) ∈ X₀ ×ˢ X₁ := ⟨hx, hy⟩
      simp [M01, relAdjMatrix_apply_of_mem hm, U₀, B₀, hx, hy]; norm_num
    · have hm : (x, y) ∉ X₀ ×ˢ X₁ := by simp [X₀, X₁, hx, hy]
      simp [M01, relAdjMatrix_apply_of_notMem hm, U₀, B₀, hx, hy]
    · have hm : (x, y) ∉ X₀ ×ˢ X₁ := by simp [X₀, X₁, hx, hy]
      simp [M01, relAdjMatrix_apply_of_notMem hm, U₀, B₀, hx, hy]
  have hM10_eq : M10 = (4 : ℂ)⁻¹ • (allOnes X ℂ - U₀ - B₀) := by
    ext x y
    rcases hpm₀ x with hx | hx <;> rcases hpm₀ y with hy | hy
    · have hm : (x, y) ∉ X₁ ×ˢ X₀ := by simp [X₀, X₁, hx, hy]
      simp [M10, relAdjMatrix_apply_of_notMem hm, U₀, B₀, hx, hy]
    · have hm : (x, y) ∉ X₁ ×ˢ X₀ := by simp [X₀, X₁, hx, hy]
      simp [M10, relAdjMatrix_apply_of_notMem hm, U₀, B₀, hx, hy]
    · have hm : (x, y) ∈ X₁ ×ˢ X₀ := ⟨hx, hy⟩
      simp [M10, relAdjMatrix_apply_of_mem hm, U₀, B₀, hx, hy]; norm_num
    · have hm : (x, y) ∉ X₁ ×ˢ X₀ := by simp [X₀, X₁, hx, hy]
      simp [M10, relAdjMatrix_apply_of_notMem hm, U₀, B₀, hx, hy]
  have hMdiag_mem : Mdiag ∈ A.toRainbowAlgebra := by
    rw [CoherentJordanAlgebra.mem_toRainbowAlgebra, hMdiag_eq]
    exact A.smul_mem _ (A.add_mem A.allOnes_mem hU₀)
  have hM01_mem : M01 ∈ A.toRainbowAlgebra := by
    rw [CoherentJordanAlgebra.mem_toRainbowAlgebra, hM01_eq]
    exact A.smul_mem _ (A.add_mem (A.sub_mem A.allOnes_mem hU₀) hB₀)
  have hM10_mem : M10 ∈ A.toRainbowAlgebra := by
    rw [CoherentJordanAlgebra.mem_toRainbowAlgebra, hM10_eq]
    exact A.smul_mem _ (A.sub_mem (A.sub_mem A.allOnes_mem hU₀) hB₀)
  have hconst : ∀ {t : Set (X × X)} (ht : t ∈ S) (M : Matrix X X ℂ), M ∈ A.toRainbowAlgebra →
      ∀ {x₀ y₀ x y : X}, (x₀, y₀) ∈ t → (x, y) ∈ t → M x₀ y₀ = M x y := by
    intro t ht M hM x₀ y₀ x y h₀ h₁
    rw [toRainbowAlgebra_coherentJordanAlgebra, mem_rainbowAlgebra_iff] at hM
    exact pairSetoid_span_relAdj ℂ hS.isRelJordanConfig.isRelRainbow (p := (x₀, y₀)) (q := (x, y))
      ((hS.isRelJordanConfig.isRelRainbow.relAt_unique ht h₀).symm.trans
        (hS.isRelJordanConfig.isRelRainbow.relAt_unique ht h₁)) M hM
  have hsplit_rel : ∀ s ∈ S, s ⊆ (X₀ ×ˢ X₀) ∪ (X₁ ×ˢ X₁) ∨ s ⊆ X₀ ×ˢ X₁ ∨ s ⊆ X₁ ×ˢ X₀ := by
    intro s hs
    obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hS.isRelJordanConfig.isRelRainbow.nonempty hs
    have hsub_of : ∀ (R : Set (X × X)), relAdjMatrix ℂ R ∈ A.toRainbowAlgebra →
        (x₀, y₀) ∈ R → s ⊆ R := fun R hRM hmem ⟨x, y⟩ hxy ↦ by
      have heq := hconst hs (relAdjMatrix ℂ R) hRM hxy₀ hxy
      rw [relAdjMatrix_apply_of_mem hmem] at heq
      by_contra hnot
      rw [relAdjMatrix_apply_of_notMem hnot] at heq
      exact one_ne_zero heq
    rcases hpm₀ x₀ with hx₀ | hx₀ <;> rcases hpm₀ y₀ with hy₀ | hy₀
    · exact Or.inl (hsub_of _ hMdiag_mem (Or.inl ⟨hx₀, hy₀⟩))
    · exact Or.inr (Or.inl (hsub_of _ hM01_mem ⟨hx₀, hy₀⟩))
    · exact Or.inr (Or.inr (hsub_of _ hM10_mem ⟨hx₀, hy₀⟩))
    · exact Or.inl (hsub_of _ hMdiag_mem (Or.inr ⟨hx₀, hy₀⟩))
  have hnot_sub_diag_of_not_reg : ∀ s ∈ S, ¬ IsRegularRel s →
      ¬ (s ⊆ (X₀ ×ˢ X₀) ∪ (X₁ ×ˢ X₁)) := by
    intro s hs hns hsub
    obtain ⟨m, χ, hm_pos, hpm, hdeg, hsum, hB, _⟩ :=
      exists_pos_sign_of_not_isRegularRel hS hs hns
    obtain ⟨ε, hε, hχε⟩ := sign_eq_pm_of_both_mem hS hpm₀ hpm hsum₀ hsum hB₀ hB
    let f₀ := Finset.univ.filter fun x : X ↦ x ∈ X₀
    have hsum_out_in : ∑ x ∈ f₀, relOutDeg s x = ∑ x ∈ f₀, relInDeg s x := by
      simp only [relOutDeg, relInDeg, Finset.card_filter]
      have hl : ∑ x ∈ f₀, ∑ y : X, (if (x, y) ∈ s then 1 else 0) =
          ∑ x ∈ f₀, ∑ y ∈ f₀, (if (x, y) ∈ s then 1 else 0) :=
        Finset.sum_congr rfl fun x hx ↦ by
          refine (Finset.sum_subset (Finset.subset_univ f₀) fun y _ hy ↦ ?_).symm
          have hx0 : x ∈ X₀ := (Finset.mem_filter.mp hx).2
          have hy1 : y ∈ X₁ := (Set.mem_union _ _ _).mp
            (huniv.symm ▸ Set.mem_univ y) |>.resolve_left fun h ↦ hy (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h⟩)
          have hnot : (x, y) ∉ s := fun hmem ↦ by
            rcases hsub hmem with ⟨_, hy0⟩ | ⟨hx1, _⟩
            · exact Set.disjoint_left.mp hdisj hy0 hy1
            · exact Set.disjoint_left.mp hdisj hx0 hx1
          simp [hnot]
      have hr : ∑ x ∈ f₀, ∑ y : X, (if (y, x) ∈ s then 1 else 0) =
          ∑ x ∈ f₀, ∑ y ∈ f₀, (if (y, x) ∈ s then 1 else 0) :=
        Finset.sum_congr rfl fun x hx ↦ by
          refine (Finset.sum_subset (Finset.subset_univ f₀) fun y _ hy ↦ ?_).symm
          have hx0 : x ∈ X₀ := (Finset.mem_filter.mp hx).2
          have hy1 : y ∈ X₁ := (Set.mem_union _ _ _).mp
            (huniv.symm ▸ Set.mem_univ y) |>.resolve_left fun h ↦ hy (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h⟩)
          have hnot : (y, x) ∉ s := fun hmem ↦ by
            rcases hsub hmem with ⟨hy0, _⟩ | ⟨_, hx1⟩
            · exact Set.disjoint_left.mp hdisj hy0 hy1
            · exact Set.disjoint_left.mp hdisj hx0 hx1
          simp [hnot]
      rw [hl, hr]; exact Finset.sum_comm
    have hdiff0 : ∑ x ∈ f₀, degDiffInt s x = 0 := by
      simp only [degDiffInt, Finset.sum_sub_distrib, ← Nat.cast_sum, hsum_out_in, sub_self]
    have hdiff_const : ∑ x ∈ f₀, degDiffInt s x = (f₀.card : ℤ) * (m * ε) := by
      have hterm : ∀ x ∈ f₀, degDiffInt s x = m * ε := fun x hx ↦ by
        have hx0 : χ₀ x = 1 := (Finset.mem_filter.mp hx).2
        rw [hdeg x, hχε x, hx0, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard_pos : (0 : ℤ) < f₀.card := by
      obtain ⟨w, hw⟩ := hne₀₁.1
      exact Nat.cast_pos.mpr
        (Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩)
    have hprod0 : (f₀.card : ℤ) * (m * ε) = 0 := hdiff_const.symm.trans hdiff0
    rcases mul_eq_zero.mp hprod0 with hfz | hmε
    · omega
    · rcases mul_eq_zero.mp hmε with hm0 | hε0
      · omega
      · rcases hε with rfl | rfl <;> omega
  have hnot_reg_of_off : ∀ {s : Set (X × X)}, s ∈ S → (s ⊆ X₀ ×ˢ X₁ ∨ s ⊆ X₁ ×ˢ X₀) →
      ¬ IsRegularRel s := fun {s} hs hoff hreg ↦ by
    obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hS.isRelJordanConfig.isRelRainbow.nonempty hs
    have hne_s : (relNbhd s x₀).Nonempty := ⟨y₀, hxy₀⟩
    have hpos : 0 < (relNbhd s x₀).ncard := hne_s.ncard_pos
    obtain ⟨x_empty, hx_empty⟩ : ∃ x : X, relNbhd s x = ∅ := by
      rcases hoff with h01 | h10
      · obtain ⟨x₁, hx₁⟩ := hne₀₁.2
        refine ⟨x₁, Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_⟩
        exact Set.disjoint_left.mp hdisj (h01 hy).1 hx₁
      · obtain ⟨x₀', hx₀'⟩ := hne₀₁.1
        refine ⟨x₀', Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_⟩
        exact Set.disjoint_left.mp hdisj hx₀' (h10 hy).1
    have h0 : (relNbhd s x_empty).ncard = 0 := by rw [hx_empty, Set.ncard_empty]
    have heq := (hreg.ncard_relNbhd_eq x₀).trans (hreg.ncard_relNbhd_eq x_empty).symm
    omega
  refine ⟨X₀, X₁, hne₀₁.1, hne₀₁.2, huniv, hdisj, hcard_eq, fun s hs ↦ ?_, fun s hs hns ↦ ?_⟩
  · constructor
    · intro hreg
      rcases hsplit_rel s hs with hsub | h01 | h10
      · exact hsub
      · exact absurd hreg (hnot_reg_of_off hs (Or.inl h01))
      · exact absurd hreg (hnot_reg_of_off hs (Or.inr h10))
    · intro hsub
      by_contra hns
      exact hnot_sub_diag_of_not_reg s hs hns hsub
  · rcases hsplit_rel s hs with hsub | h01 | h10
    · exact absurd hsub (hnot_sub_diag_of_not_reg s hs hns)
    · exact Or.inl h01
    · exact Or.inr h10

/-- On a bipartite nonregular block $s \subseteq X_i \times X_j$ ($X_i \cap X_j = \emptyset$) of a
relational Jordan scheme, the out-degree is $p_{\{s, s^{\mathsf{T}}\}}^{1_X}$ on $X_i$ and $0$
outside $X_i$. -/
theorem IsRelJordanScheme.ncard_relNbhd_of_subset_bipartite {S : Set (Set (X × X))}
    (hS : IsRelJordanScheme S) {s : Set (X × X)} (hs : s ∈ S) {A B : Set X}
    (hdisj : Disjoint A B) (hsub : s ⊆ A ×ˢ B) (x : X) :
    (relNbhd s x).ncard =
      @ite _ (x ∈ A) (Classical.propDecidable _)
        (jordanIntersectionNumber s (relTranspose s) (fullDiagRel X)) 0 := by
  classical
  have hsum := hS.ncard_relNbhd_add_relTranspose hs x
  split_ifs with hxA
  · have hin : relNbhd (relTranspose s) x = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
      Set.disjoint_left.mp hdisj hxA (hsub hy).2
    rw [hin, Set.ncard_empty, add_zero] at hsum; exact hsum
  · have hout : relNbhd s x = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
      hxA (hsub hy).1
    rw [hout, Set.ncard_empty]

/-- Cardinality of a bipartite off-diagonal basic relation $s \subseteq A \times B$ in a relational
Jordan scheme equals $p_{\{s, s^{\mathsf{T}}\}}^{1_X} \cdot |A|$. -/
theorem IsRelJordanScheme.ncard_of_subset_bipartite [Finite X] {S : Set (Set (X × X))}
    (hS : IsRelJordanScheme S) {s : Set (X × X)} (hs : s ∈ S) {A B : Set X}
    (hdisj : Disjoint A B) (hsub : s ⊆ A ×ˢ B) :
    s.ncard = jordanIntersectionNumber s (relTranspose s) (fullDiagRel X) * A.ncard := by
  cases nonempty_fintype X; classical
  let fA := Finset.univ.filter fun x : X ↦ x ∈ A
  have hs_fin : s.ncard = ∑ x ∈ fA, (Finset.univ.filter fun y : X ↦ (x, y) ∈ s).card := by
    have hs_eq : s = ↑(Finset.univ.filter fun p : X × X ↦ p ∈ s) := by ext p; simp
    conv_lhs => rw [hs_eq, Set.ncard_coe_finset]
    have hprod : (Finset.univ.filter fun p : X × X ↦ p ∈ s).card =
        ∑ x : X, (Finset.univ.filter fun y : X ↦ (x, y) ∈ s).card := by
      simp_rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [hprod]
    exact (Finset.sum_subset
      (f := fun x ↦ (Finset.univ.filter fun y : X ↦ (x, y) ∈ s).card)
      (Finset.subset_univ fA) fun x _ hx ↦ by
        have hxA : x ∉ A := fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun y _ hy ↦ hxA (hsub hy).1).symm
  have hterm : ∀ x ∈ fA, (Finset.univ.filter fun y : X ↦ (x, y) ∈ s).card =
      jordanIntersectionNumber s (relTranspose s) (fullDiagRel X) := fun x hx ↦ by
    rw [card_filter_eq_ncard_relNbhd, hS.ncard_relNbhd_of_subset_bipartite hs hdisj hsub x]
    simp only [(Finset.mem_filter.mp hx).2, ↓reduceIte]
  rw [hs_fin, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm,
    ← Set.ncard_coe_finset fA]
  congr 2; ext x; simp [fA]

end NonregularBipartition

/-! ### Section 3: Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- Regularity of `trivialRelRainbow X` verified directly via symmetric Jordan scheme regularity. -/
theorem isRegularRelRainbow_of_trivialRelRainbow (X : Type*) [Finite X] :
    IsRegularRelRainbow (trivialRelRainbow X) := by
  rcases isEmpty_or_nonempty X with hemp | hne
  · rintro _ ⟨⟨⟨x, _⟩, _⟩, _⟩; exact hemp.elim x
  · exact (isRelJordanScheme_trivialRelRainbow X).isRegular_of_isSymmetric
      (isSymmetricRelRainbow_trivialRelRainbow X)

/-- Concrete witness of the bipartition theorem on `finTwoNonregularRainbow` (`Fin 2`). -/
theorem bipartition_finTwoNonregularRainbow :
    ∃ X₀ X₁ : Set (Fin 2),
      X₀.Nonempty ∧ X₁.Nonempty ∧ X₀ ∪ X₁ = Set.univ ∧ Disjoint X₀ X₁ ∧
      X₀.ncard = X₁.ncard ∧
      (∀ s ∈ finTwoNonregularRainbow, IsRegularRel s ↔ s ⊆ (X₀ ×ˢ X₀) ∪ (X₁ ×ˢ X₁)) ∧
      (∀ s ∈ finTwoNonregularRainbow, ¬ IsRegularRel s → s ⊆ X₀ ×ˢ X₁ ∨ s ⊆ X₁ ×ˢ X₀) :=
  isThinRelJordanScheme_finTwoNonregularRainbow.1.exists_bipartition_of_not_isRegular
    not_isRegularRelRainbow_finTwoNonregularRainbow

end Witnesses
end AssociationScheme

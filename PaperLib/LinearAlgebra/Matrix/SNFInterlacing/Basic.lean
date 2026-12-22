module

public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Determinantal Divisors, Smith Normal Form Invariant Factors, Cauchy Interlacing, and Modular Rank

This module develops determinantal divisors (`Matrix.minorGcdK`), canonical SNF rank
(`Matrix.snfRank`) and zero-padded invariant factors (`Matrix.invFactor`) for arbitrary
rectangular integer matrices, Cauchy rank and nullity interlacing over fields and `ℤ`, and the
prime-modular rank characterization of invariant-factor divisibility over `ZMod p`.

## Main declarations

* `Matrix.fin_val_le_orderIsoOfFin`, `Matrix.minorGcdK`, `Matrix.minorGcdK_def`,
  `Matrix.minorGcdK_zero`, `Matrix.normalize_minorGcdK`, `Matrix.minorGcdK_dvd`,
  `Matrix.dvd_minorGcdK_iff`, `Matrix.minorGcdK_eq_zero_iff`, `Matrix.minorGcdK_transpose`,
  `Matrix.minorGcdK_dvd_mul_mul`, `Matrix.minorGcdK_unit_mul_unit`,
  `Matrix.minorGcdK_dvd_submatrix`, `Matrix.minorGcdK_submatrix_equiv`,
  `Matrix.minorGcdK_rectDiagonal_of_le`, `Matrix.minorGcdK_rectDiagonal_of_lt`:
  normalized greatest common divisor of all `k × k` minors.
* `Matrix.snfRank`, `Matrix.snfRank_def`, `Matrix.le_snfRank_iff_minorGcdK_ne_zero`,
  `Matrix.snfRank_le_iff_minorGcdK_eq_zero`, `Matrix.snfRank_transpose`,
  `Matrix.snfRank_unit_mul_unit`, `Matrix.finrank_ker_map_rat_eq_sub_snfRank`: canonical
  rational rank of an integer matrix, coinciding with the number of nonzero invariant factors.
* `Matrix.invFactor`, `Matrix.invFactor_def`, `Matrix.invFactor_pos`, `Matrix.invFactor_nonneg`,
  `Matrix.invFactor_eq_zero_iff`, `Matrix.invFactor_of_ge`, `Matrix.invFactor_dvd_invFactor`,
  `Matrix.prod_invFactor_eq_minorGcdK`, `Matrix.invFactor_eq_of_rect_smith_normal_form`,
  `Matrix.invFactor_transpose`, `Matrix.invFactor_unit_mul_unit`,
  `Matrix.invFactor_submatrix_equiv`, `Matrix.invFactor_rectDiagonal`: zero-padded Smith normal
  form invariant factors over `ℤ`.
* `Matrix.exists_perm_submatrix_castSucc`, `Matrix.rank_le_rank_submatrix_add`,
  `Matrix.snfRank_submatrix_le`, `Matrix.snfRank_le_snfRank_submatrix_add`,
  `Matrix.sub_snfRank_le_sub_snfRank_add`, `Matrix.finrank_ker_submatrix_le_add`:
  Cauchy rank and nullity interlacing for arbitrary submatrices over a field and over `ℤ`.
* `Matrix.rank_map_zmod_eq_card_not_dvd`, `Matrix.prime_dvd_invFactor_iff_rank_zmod_le`,
  `Matrix.not_prime_dvd_invFactor_iff_lt_rank_zmod`, `Matrix.rank_zmod_submatrix_interlacing`:
  prime-modular rank characterization of invariant-factor divisibility.

## References

* Bryant Gipson, *Subgraph Isomorphism, Integer Linear Programming, and Lattices: A Linear
  Algebraic Framework*, arXiv:2610.33235 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Determinantal divisors `minorGcdK` -/

section MinorGcdK

variable {α β γ δ R : Type*} [Fintype α] [Fintype β]

/-- The normalized greatest common divisor of all `k × k` minors of a matrix `A` over a
commutative normalized GCD monoid. Equals `1` for `k = 0` and `0` when `k` exceeds either matrix
dimension or all `k × k` minors vanish. -/
noncomputable def minorGcdK [CommRing R] [NormalizedGCDMonoid R]
    (A : Matrix α β R) (k : ℕ) : R :=
  Finset.univ.gcd fun p : (Fin k ↪ α) × (Fin k ↪ β) ↦ (A.submatrix p.1 p.2).det

/-- Definitional expansion of `Matrix.minorGcdK`. -/
theorem minorGcdK_def [CommRing R] [NormalizedGCDMonoid R] (A : Matrix α β R) (k : ℕ) :
    A.minorGcdK k =
      Finset.univ.gcd fun p : (Fin k ↪ α) × (Fin k ↪ β) ↦ (A.submatrix p.1 p.2).det :=
  rfl

/-- The `0`-th determinantal divisor of any matrix is `1`. -/
@[simp]
theorem minorGcdK_zero [CommRing R] [NormalizedGCDMonoid R] (A : Matrix α β R) :
    A.minorGcdK 0 = 1 := by
  classical
  rw [minorGcdK_def]
  let p₀ : (Fin 0 ↪ α) × (Fin 0 ↪ β) :=
    (Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty)
  have huniv : (Finset.univ : Finset ((Fin 0 ↪ α) × (Fin 0 ↪ β))) = {p₀} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim p p₀
  rw [huniv, Finset.gcd_singleton]
  simp [Matrix.det_isEmpty]

/-- `Matrix.minorGcdK` is normalized. -/
@[simp]
theorem normalize_minorGcdK [CommRing R] [NormalizedGCDMonoid R] (A : Matrix α β R) (k : ℕ) :
    normalize (A.minorGcdK k) = A.minorGcdK k :=
  Finset.normalize_gcd

/-- `A.minorGcdK k` divides every `k × k` minor `(A.submatrix r c).det`. -/
theorem minorGcdK_dvd [CommRing R] [NormalizedGCDMonoid R] (A : Matrix α β R) {k : ℕ}
    (r : Fin k ↪ α) (c : Fin k ↪ β) :
    A.minorGcdK k ∣ (A.submatrix r c).det :=
  Finset.gcd_dvd (Finset.mem_univ (r, c))

/-- An element divides `A.minorGcdK k` iff it divides every `k × k` minor of `A`. -/
theorem dvd_minorGcdK_iff [CommRing R] [NormalizedGCDMonoid R] (A : Matrix α β R) {k : ℕ}
    {a : R} :
    a ∣ A.minorGcdK k ↔ ∀ (r : Fin k ↪ α) (c : Fin k ↪ β), a ∣ (A.submatrix r c).det := by
  simp [minorGcdK_def, Finset.dvd_gcd_iff]

/-- `A.minorGcdK k = 0` iff every `k × k` minor of `A` vanishes. -/
theorem minorGcdK_eq_zero_iff [CommRing R] [NormalizedGCDMonoid R] (A : Matrix α β R) {k : ℕ} :
    A.minorGcdK k = 0 ↔ ∀ (r : Fin k ↪ α) (c : Fin k ↪ β), (A.submatrix r c).det = 0 := by
  simp [minorGcdK_def, Finset.gcd_eq_zero_iff]

/-- When `k` exceeds the number of rows, `A.minorGcdK k = 0`. -/
theorem minorGcdK_of_card_lt_left [CommRing R] [NormalizedGCDMonoid R] (A : Matrix α β R) {k : ℕ}
    (hk : Fintype.card α < k) : A.minorGcdK k = 0 := by
  rw [minorGcdK_eq_zero_iff]
  intro r _
  exact False.elim (not_le_of_gt hk (by simpa using Fintype.card_le_of_injective r r.injective))

/-- When `k` exceeds the number of columns, `A.minorGcdK k = 0`. -/
theorem minorGcdK_of_card_lt_right [CommRing R] [NormalizedGCDMonoid R] (A : Matrix α β R) {k : ℕ}
    (hk : Fintype.card β < k) : A.minorGcdK k = 0 := by
  rw [minorGcdK_eq_zero_iff]
  intro _ c
  exact False.elim (not_le_of_gt hk (by simpa using Fintype.card_le_of_injective c c.injective))

/-- Transposition preserves all determinantal divisors. -/
@[simp]
theorem minorGcdK_transpose [CommRing R] [NormalizedGCDMonoid R] (A : Matrix α β R) (k : ℕ) :
    Aᵀ.minorGcdK k = A.minorGcdK k := by
  refine dvd_antisymm_of_normalize_eq (normalize_minorGcdK _ _) (normalize_minorGcdK _ _) ?_ ?_
  · rw [dvd_minorGcdK_iff]
    intro r c
    have hdet : (A.submatrix r c).det = (Aᵀ.submatrix c r).det := by
      rw [← det_transpose (A.submatrix r c), transpose_submatrix]
    rw [hdet]
    exact minorGcdK_dvd Aᵀ c r
  · rw [dvd_minorGcdK_iff]
    intro r c
    have hdet : (Aᵀ.submatrix r c).det = (A.submatrix c r).det := by
      rw [← det_transpose (Aᵀ.submatrix r c), transpose_submatrix, transpose_transpose]
    rw [hdet]
    exact minorGcdK_dvd A c r

/-- `A.minorGcdK k` divides `(A.submatrix f g).det` for arbitrary (not necessarily injective)
index maps `f : Fin k → α` and `g : Fin k → β`. -/
theorem minorGcdK_dvd_det_submatrix [CommRing R] [NormalizedGCDMonoid R] (A : Matrix α β R)
    {k : ℕ} (f : Fin k → α) (g : Fin k → β) :
    A.minorGcdK k ∣ (A.submatrix f g).det := by
  by_cases hf : Function.Injective f
  · by_cases hg : Function.Injective g
    · exact minorGcdK_dvd A ⟨f, hf⟩ ⟨g, hg⟩
    · obtain ⟨j₁, j₂, hgeq, hne⟩ := Function.not_injective_iff.mp hg
      rw [det_zero_of_column_eq hne (fun i ↦ by simp [hgeq])]
      exact dvd_zero _
  · obtain ⟨i₁, i₂, hfeq, hne⟩ := Function.not_injective_iff.mp hf
    rw [det_zero_of_row_eq hne (by ext j; simp [hfeq])]
    exact dvd_zero _

/-- Two-sided multiplication preserves divisibility of all determinantal divisors:
`A.minorGcdK k ∣ (P * A * Q).minorGcdK k`. -/
theorem minorGcdK_dvd_mul_mul [Fintype γ] [Fintype δ] [CommRing R] [NormalizedGCDMonoid R]
    (A : Matrix α β R) (P : Matrix γ α R) (Q : Matrix β δ R) (k : ℕ) :
    A.minorGcdK k ∣ (P * A * Q).minorGcdK k := by
  rw [dvd_minorGcdK_iff]
  intro r c
  exact dvd_det_submatrix_mul_mul (minorGcdK_dvd_det_submatrix A) P Q r c

/-- Two-sided multiplication by invertible matrices leaves `minorGcdK` unchanged. -/
theorem minorGcdK_unit_mul_unit [DecidableEq α] [DecidableEq β] [CommRing R]
    [NormalizedGCDMonoid R] (U : GL α R) (A : Matrix α β R) (V : GL β R) (k : ℕ) :
    ((U : Matrix α α R) * A * (V : Matrix β β R)).minorGcdK k = A.minorGcdK k := by
  refine dvd_antisymm_of_normalize_eq (normalize_minorGcdK _ _) (normalize_minorGcdK _ _) ?_ ?_
  · have h := minorGcdK_dvd_mul_mul ((U : Matrix α α R) * A * (V : Matrix β β R))
      (↑U⁻¹ : Matrix α α R) (↑V⁻¹ : Matrix β β R) k
    simpa [Matrix.mul_assoc] using h
  · exact minorGcdK_dvd_mul_mul A (U : Matrix α α R) (V : Matrix β β R) k

/-- Left multiplication by an invertible matrix leaves `minorGcdK` unchanged. -/
@[simp]
theorem minorGcdK_unit_mul [DecidableEq α] [CommRing R]
    [NormalizedGCDMonoid R] (U : GL α R) (A : Matrix α β R) (k : ℕ) :
    ((U : Matrix α α R) * A).minorGcdK k = A.minorGcdK k := by
  classical
  simpa using minorGcdK_unit_mul_unit U A (1 : GL β R) k

/-- Right multiplication by an invertible matrix leaves `minorGcdK` unchanged. -/
@[simp]
theorem minorGcdK_mul_unit [DecidableEq β] [CommRing R]
    [NormalizedGCDMonoid R] (A : Matrix α β R) (V : GL β R) (k : ℕ) :
    (A * (V : Matrix β β R)).minorGcdK k = A.minorGcdK k := by
  classical
  simpa using minorGcdK_unit_mul_unit (1 : GL α R) A V k

/-- The `k`-th determinantal divisor of `A` divides that of any submatrix `A.submatrix r c`. -/
theorem minorGcdK_dvd_submatrix [Fintype γ] [Fintype δ] [CommRing R] [NormalizedGCDMonoid R]
    (A : Matrix α β R) (r : γ ↪ α) (c : δ ↪ β) (k : ℕ) :
    A.minorGcdK k ∣ (A.submatrix r c).minorGcdK k := by
  rw [dvd_minorGcdK_iff]
  intro p q
  rw [submatrix_submatrix]
  exact minorGcdK_dvd A (p.trans r) (q.trans c)

/-- Reindexing rows and columns by equivalences preserves all determinantal divisors. -/
@[simp]
theorem minorGcdK_submatrix_equiv [Fintype γ] [Fintype δ] [CommRing R] [NormalizedGCDMonoid R]
    (A : Matrix α β R) (e₁ : γ ≃ α) (e₂ : δ ≃ β) (k : ℕ) :
    (A.submatrix e₁ e₂).minorGcdK k = A.minorGcdK k := by
  refine dvd_antisymm_of_normalize_eq (normalize_minorGcdK _ _) (normalize_minorGcdK _ _) ?_ ?_
  · have h := minorGcdK_dvd_submatrix (A.submatrix e₁ e₂) e₁.symm.toEmbedding e₂.symm.toEmbedding k
    simpa [submatrix_submatrix] using h
  · exact minorGcdK_dvd_submatrix A e₁.toEmbedding e₂.toEmbedding k

/-- Over `ℤ`, every determinantal divisor `A.minorGcdK k` is nonnegative. -/
theorem minorGcdK_nonneg (A : Matrix α β ℤ) (k : ℕ) : 0 ≤ A.minorGcdK k :=
  Int.nonneg_of_normalize_eq_self (normalize_minorGcdK A k)

/-- For an `m × n` matrix, the `m`-th determinantal divisor coincides with `A.minorGcd`. -/
theorem minorGcdK_eq_minorGcd {m n : ℕ} [CommRing R] [NormalizedGCDMonoid R]
    (A : Matrix (Fin m) (Fin n) R) :
    A.minorGcdK m = A.minorGcd := by
  classical
  refine dvd_antisymm_of_normalize_eq (normalize_minorGcdK _ _) (normalize_minorGcd _) ?_ ?_
  · rw [dvd_minorGcd_iff]
    intro e
    exact minorGcdK_dvd A (Equiv.refl (Fin m)).toEmbedding e
  · rw [dvd_minorGcdK_iff]
    intro r c
    let σ : Equiv.Perm (Fin m) :=
      Equiv.ofBijective r (Finite.injective_iff_bijective.mp r.injective)
    have hsub : A.submatrix r c = (A.submatrix id c).submatrix σ id := rfl
    rw [hsub, det_permute]
    exact (minorGcd_dvd A c).mul_left _

end MinorGcdK

/-! ### 2. Determinantal divisors of rectangular Smith normal forms -/

section RectDiagMinors

/-- The `i`-th element of any `k`-element subset of `Fin m` has value at least `i`. -/
lemma fin_val_le_orderIsoOfFin {m k : ℕ} (S : Finset (Fin m)) (hcard : S.card = k) (i : Fin k) :
    (i : ℕ) ≤ (S.orderIsoOfFin hcard i).val.val := by
  cases k with
  | zero => exact i.elim0
  | succ k' =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt : (S.orderIsoOfFin hcard i.castSucc).val < (S.orderIsoOfFin hcard i.succ).val :=
        Subtype.coe_lt_coe.mpr
          ((S.orderIsoOfFin hcard).strictMono Fin.castSucc_lt_succ)
      change (i : ℕ) + 1 ≤ (S.orderIsoOfFin hcard i.succ).val.val
      have : (i : ℕ) < (S.orderIsoOfFin hcard i.succ).val.val := lt_of_le_of_lt ih hlt
      omega

private lemma dvd_prod_of_embedding_monotone {m k : ℕ} (hk : k ≤ m)
    {d : Fin m → ℤ} (hd_dvd : ∀ ⦃i j : Fin m⦄, i ≤ j → d i ∣ d j)
    (e : Fin k ↪ Fin m) :
    (∏ i : Fin k, d (Fin.castLE hk i)) ∣ ∏ i : Fin k, d (e i) := by
  let S : Finset (Fin m) := Finset.univ.image e
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  let g : Fin k ≃o S := S.orderIsoOfFin hcard
  have hS_prod : ∏ i : Fin k, d (e i) = ∏ i : Fin k, d (g i).val := by
    rw [← Finset.prod_image (f := fun x ↦ d x) (by intro a _ b _ h; exact e.injective h)]
    change ∏ x ∈ S, d x = _
    rw [← Finset.prod_coe_sort S]
    exact (Fintype.prod_equiv g.toEquiv (fun i : Fin k ↦ d (g i).val)
      (fun x : S ↦ d x.val) (fun _ ↦ rfl)).symm
  rw [hS_prod]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hd_dvd (fin_val_le_orderIsoOfFin S hcard i)

/-- For a rectangular diagonal matrix `rectDiagonal m n d` whose nonzero entries `d : Fin r → ℤ`
are nonnegative and form a divisibility chain, `minorGcdK` at size `k ≤ r` equals the leading
product `∏ i : Fin k, d (Fin.castLE hk i)`. -/
theorem minorGcdK_rectDiagonal_of_le {m n r k : ℕ} (hrm : r ≤ m) (hrn : r ≤ n) (hk : k ≤ r)
    {d : Fin r → ℤ} (hd_nonneg : ∀ i, 0 ≤ d i) (hd_dvd : ∀ ⦃i j : Fin r⦄, i ≤ j → d i ∣ d j) :
    (rectDiagonal m n d).minorGcdK k = ∏ i : Fin k, d (Fin.castLE hk i) := by
  classical
  have hprod_nonneg : 0 ≤ ∏ i : Fin k, d (Fin.castLE hk i) :=
    Finset.prod_nonneg fun i _ ↦ hd_nonneg _
  refine Int.dvd_antisymm (minorGcdK_nonneg _ _) hprod_nonneg ?_ ?_
  · let p : Fin k ↪ Fin m := Fin.castLEEmb (le_trans hk hrm)
    let q : Fin k ↪ Fin n := Fin.castLEEmb (le_trans hk hrn)
    have hsub :
        (rectDiagonal m n d).submatrix p q = diagonal (fun i ↦ d (Fin.castLE hk i)) := by
      ext i j
      rw [submatrix_apply]
      by_cases h : i = j
      · subst h
        exact (rectDiagonal_apply_same m n d (p i) (q i) rfl
          (lt_of_lt_of_le i.isLt hk)).trans (diagonal_apply_eq (fun i ↦ d (Fin.castLE hk i)) i).symm
      · exact (rectDiagonal_apply_ne m n d (Fin.val_ne_of_ne h)).trans
          (diagonal_apply_ne (fun i ↦ d (Fin.castLE hk i)) h).symm
    have hdvd := minorGcdK_dvd (rectDiagonal m n d) p q
    rwa [hsub, det_diagonal] at hdvd
  · rw [dvd_minorGcdK_iff]
    intro p q
    by_cases hp : ∀ i : Fin k, (p i : ℕ) < r
    · let e₁ : Fin k ↪ Fin r := ⟨fun i ↦ ⟨p i, hp i⟩,
        fun i j h ↦ p.injective (Fin.ext (by simpa [Fin.ext_iff] using h))⟩
      by_cases hmatch : ∀ i : Fin k, ∃ j : Fin k, (p i : ℕ) = (q j : ℕ)
      · choose f hf using hmatch
        have hf_inj : Function.Injective f := by
          intro i₁ i₂ heq
          have hp_eq : (p i₁ : ℕ) = (p i₂ : ℕ) := by rw [hf i₁, hf i₂, heq]
          exact p.injective (Fin.ext hp_eq)
        let σ : Equiv.Perm (Fin k) :=
          Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        have hsub : (rectDiagonal m n d).submatrix p q =
            (diagonal (fun i ↦ d (e₁ i))).submatrix id (σ.symm : Fin k → Fin k) := by
          ext i j
          simp only [submatrix_apply, id_eq]
          by_cases h : (p i : ℕ) = (q j : ℕ)
          · have hσ : σ i = j := q.injective (Fin.ext ((hf i).symm.trans h))
            have hidx : i = σ.symm j := by rw [← hσ, Equiv.symm_apply_apply]
            rw [rectDiagonal_apply_same m n d (p i) (q j) h (hp i), hidx, diagonal_apply_eq]
            rfl
          · have hne : i ≠ σ.symm j := by
              intro hidx
              have hσ : σ i = j := by rw [hidx, Equiv.apply_symm_apply]
              exact h (by rw [← hσ]; exact hf i)
            rw [rectDiagonal_apply_ne m n d h, diagonal_apply_ne _ hne]
        rw [hsub, ← det_transpose, transpose_submatrix, diagonal_transpose, det_permute,
          det_diagonal]
        exact dvd_mul_of_dvd_right (dvd_prod_of_embedding_monotone hk hd_dvd e₁) _
      · push Not at hmatch
        obtain ⟨i₀, hi₀⟩ := hmatch
        have hrow : ∀ j : Fin k, ((rectDiagonal m n d).submatrix p q) i₀ j = 0 := fun j ↦
          rectDiagonal_apply_ne m n d (hi₀ j)
        rw [det_eq_zero_of_row_eq_zero i₀ hrow]
        exact dvd_zero _
    · push Not at hp
      obtain ⟨i₀, hi₀⟩ := hp
      have hrow : ∀ j : Fin k, ((rectDiagonal m n d).submatrix p q) i₀ j = 0 := fun j ↦
        rectDiagonal_apply_of_ge m n d hi₀
      rw [det_eq_zero_of_row_eq_zero i₀ hrow]
      exact dvd_zero _

/-- When `r < k`, every `k × k` minor of `rectDiagonal m n d` vanishes, so its `k`-th
determinantal divisor is `0`. -/
theorem minorGcdK_rectDiagonal_of_lt {R : Type*} {m n r k : ℕ}
    [CommRing R] [NormalizedGCDMonoid R] (hrk : r < k) (d : Fin r → R) :
    (rectDiagonal m n d).minorGcdK k = 0 := by
  rw [minorGcdK_eq_zero_iff]
  intro p q
  have hnot : ¬ ∀ i : Fin k, (p i : ℕ) < r := by
    intro hp
    let f : Fin k → Fin r := fun i ↦ ⟨p i, hp i⟩
    have hf : Function.Injective f := fun i₁ i₂ h ↦
      p.injective (Fin.ext (by simpa [Fin.ext_iff] using h))
    have hle := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin] at hle
    omega
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  exact det_eq_zero_of_row_eq_zero i₀ fun j ↦ rectDiagonal_apply_of_ge m n d hi₀

end RectDiagMinors

/-! ### 3. Canonical SNF rank and invariant factors over `ℤ` -/

section SnfRankAndInvFactor

/-- The canonical rational / Smith normal form rank of an `m × n` integer matrix `A`, defined as
`(A.map (Int.castRingHom ℚ)).rank`. Coincides with the number of nonzero invariant factors in any
rectangular integer Smith normal form. -/
noncomputable def snfRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  (A.map (Int.castRingHom ℚ)).rank

/-- Definitional expansion of `Matrix.snfRank`. -/
theorem snfRank_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    A.snfRank = (A.map (Int.castRingHom ℚ)).rank :=
  rfl

/-- `A.snfRank ≤ m`. -/
theorem snfRank_le_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : A.snfRank ≤ m := by
  simpa [snfRank_def] using (A.map (Int.castRingHom ℚ)).rank_le_card_height

/-- `A.snfRank ≤ n`. -/
theorem snfRank_le_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : A.snfRank ≤ n := by
  simpa [snfRank_def] using (A.map (Int.castRingHom ℚ)).rank_le_card_width

/-- `k ≤ A.snfRank` iff the `k`-th determinantal divisor `A.minorGcdK k` is nonzero. -/
theorem le_snfRank_iff_minorGcdK_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) :
    k ≤ A.snfRank ↔ A.minorGcdK k ≠ 0 := by
  rw [snfRank_def, le_rank_iff_exists_det_submatrix_ne_zero, ne_eq, minorGcdK_eq_zero_iff]
  push Not
  have hdet (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n) :
      ((A.map (Int.castRingHom ℚ)).submatrix r c).det =
        (((A.submatrix r c).det : ℤ) : ℚ) := by
    rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  constructor
  · rintro ⟨r, c, h⟩
    refine ⟨r, c, ?_⟩
    rw [hdet] at h
    exact Int.cast_ne_zero.mp h
  · rintro ⟨r, c, h⟩
    refine ⟨r, c, ?_⟩
    rw [hdet]
    exact Int.cast_ne_zero.mpr h

/-- `A.snfRank ≤ k` iff the `(k + 1)`-st determinantal divisor vanishes. -/
theorem snfRank_le_iff_minorGcdK_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) :
    A.snfRank ≤ k ↔ A.minorGcdK (k + 1) = 0 := by
  rw [← not_lt, Nat.lt_iff_add_one_le, le_snfRank_iff_minorGcdK_ne_zero, not_not]

/-- `A.minorGcdK k ≠ 0` iff `k ≤ A.snfRank`. -/
theorem minorGcdK_ne_zero_iff_le_snfRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) :
    A.minorGcdK k ≠ 0 ↔ k ≤ A.snfRank :=
  (le_snfRank_iff_minorGcdK_ne_zero A k).symm

/-- `A.minorGcdK k = 0` iff `A.snfRank < k`. -/
theorem minorGcdK_eq_zero_iff_snfRank_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) :
    A.minorGcdK k = 0 ↔ A.snfRank < k := by
  rw [← not_iff_not, not_lt]
  exact minorGcdK_ne_zero_iff_le_snfRank A k

/-- Transposition preserves `snfRank`. -/
@[simp]
theorem snfRank_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Aᵀ.snfRank = A.snfRank := by
  rw [snfRank_def, snfRank_def, Matrix.transpose_map, rank_transpose]

/-- Two-sided unimodular multiplication preserves `snfRank`. -/
theorem snfRank_unit_mul_unit {m n : ℕ} (U : GL (Fin m) ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (V : GL (Fin n) ℤ) :
    ((U : Matrix (Fin m) (Fin m) ℤ) * A * (V : Matrix (Fin n) (Fin n) ℤ)).snfRank =
      A.snfRank := by
  refine Nat.le_antisymm ?_ ?_
  · rw [← Nat.not_lt]
    intro hlt
    have hk := (le_snfRank_iff_minorGcdK_ne_zero _ _).mp hlt
    rw [minorGcdK_unit_mul_unit, minorGcdK_ne_zero_iff_le_snfRank] at hk
    omega
  · rw [← Nat.not_lt]
    intro hlt
    have hk := (le_snfRank_iff_minorGcdK_ne_zero _ _).mp hlt
    rw [← minorGcdK_unit_mul_unit U A V, minorGcdK_ne_zero_iff_le_snfRank] at hk
    omega

/-- Left unimodular multiplication preserves `snfRank`. -/
@[simp]
theorem snfRank_unit_mul {m n : ℕ} (U : GL (Fin m) ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    ((U : Matrix (Fin m) (Fin m) ℤ) * A).snfRank = A.snfRank := by
  simpa using snfRank_unit_mul_unit U A 1

/-- Right unimodular multiplication preserves `snfRank`. -/
@[simp]
theorem snfRank_mul_unit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (V : GL (Fin n) ℤ) :
    (A * (V : Matrix (Fin n) (Fin n) ℤ)).snfRank = A.snfRank := by
  simpa using snfRank_unit_mul_unit 1 A V

/-- Reindexing rows and columns by equivalences preserves `snfRank`. -/
@[simp]
theorem snfRank_submatrix_equiv {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (e₁ : Fin m' ≃ Fin m) (e₂ : Fin n' ≃ Fin n) :
    (A.submatrix e₁ e₂).snfRank = A.snfRank := by
  apply eq_of_forall_le_iff
  intro k
  simp only [le_snfRank_iff_minorGcdK_ne_zero, minorGcdK_submatrix_equiv]

/-- Kernel dimension over `ℚ` of an `m × n` integer matrix equals `n - A.snfRank`. -/
theorem finrank_ker_map_rat_eq_sub_snfRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Module.finrank ℚ (LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin) = n - A.snfRank := by
  have h := (A.map (Int.castRingHom ℚ)).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, ← snfRank_def, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h
  omega

/-- The `i`-th (`0`-indexed) Smith normal form invariant factor of `A : Matrix (Fin m) (Fin n) ℤ`,
defined canonically as `A.minorGcdK (i + 1) / A.minorGcdK i` for `i < A.snfRank` and `0` for
`A.snfRank ≤ i`. -/
noncomputable def invFactor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) : ℤ :=
  if i < A.snfRank then A.minorGcdK (i + 1) / A.minorGcdK i else 0

/-- Definitional expansion of `Matrix.invFactor`. -/
theorem invFactor_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    A.invFactor i = if i < A.snfRank then A.minorGcdK (i + 1) / A.minorGcdK i else 0 :=
  rfl

/-- For `A.snfRank ≤ i`, `A.invFactor i = 0`. -/
@[simp]
theorem invFactor_of_ge {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) {i : ℕ} (hi : A.snfRank ≤ i) :
    A.invFactor i = 0 := by
  rw [invFactor_def]
  split_ifs with h
  · omega
  · rfl

/-- Any rectangular integer Smith normal form `U * A * V = rectDiagonal m n d` has length
`r = A.snfRank` and diagonal entries `d ⟨i, hi⟩ = A.invFactor i`. -/
theorem snfRank_and_invFactor_eq_of_rect_snf {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    {A : Matrix (Fin m) (Fin n) ℤ} {U : GL (Fin m) ℤ} {V : GL (Fin n) ℤ} {d : Fin r → ℤ}
    (hd_pos : ∀ i : Fin r, 0 < d i) (hd_dvd : ∀ ⦃i j : Fin r⦄, i ≤ j → d i ∣ d j)
    (hSNF : (U : Matrix (Fin m) (Fin m) ℤ) * A * (V : Matrix (Fin n) (Fin n) ℤ) =
      rectDiagonal m n d) :
    A.snfRank = r ∧ ∀ i : Fin r, A.invFactor i = d i := by
  have hgcd (k : ℕ) (hk : k ≤ r) :
      A.minorGcdK k = ∏ j : Fin k, d (Fin.castLE hk j) := by
    rw [← minorGcdK_unit_mul_unit U A V, hSNF,
      minorGcdK_rectDiagonal_of_le hrm hrn hk (fun j ↦ (hd_pos j).le) hd_dvd]
  have hr_eq : A.snfRank = r := by
    refine le_antisymm ?_ ?_
    · rw [snfRank_le_iff_minorGcdK_eq_zero, ← minorGcdK_unit_mul_unit U A V, hSNF,
        minorGcdK_rectDiagonal_of_lt (Nat.lt_succ_self r)]
    · rw [le_snfRank_iff_minorGcdK_ne_zero, hgcd r le_rfl]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hd_pos j).ne'
  refine ⟨hr_eq, fun i ↦ ?_⟩
  rw [invFactor_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hr_eq ▸ i.isLt))),
    hgcd (i.val + 1) i.isLt, hgcd i.val i.isLt.le]
  have hsplit : ∏ j : Fin (i.val + 1), d (Fin.castLE i.isLt j) =
      (∏ j : Fin i.val, d (Fin.castLE i.isLt.le j)) * d i := by
    rw [Fin.prod_univ_castSucc]
    congr 1
  have hprod_ne : ∏ j : Fin i.val, d (Fin.castLE i.isLt.le j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hd_pos _).ne'
  rw [hsplit, Int.mul_ediv_cancel_left (d i) hprod_ne]

/-- The rank `r` of any rectangular integer Smith normal form equals `A.snfRank`. -/
theorem snfRank_eq_of_rect_smith_normal_form {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    {A : Matrix (Fin m) (Fin n) ℤ} {U : GL (Fin m) ℤ} {V : GL (Fin n) ℤ} {d : Fin r → ℤ}
    (hd_pos : ∀ i : Fin r, 0 < d i) (hd_dvd : ∀ ⦃i j : Fin r⦄, i ≤ j → d i ∣ d j)
    (hSNF : (U : Matrix (Fin m) (Fin m) ℤ) * A * (V : Matrix (Fin n) (Fin n) ℤ) =
      rectDiagonal m n d) :
    A.snfRank = r :=
  (snfRank_and_invFactor_eq_of_rect_snf hrm hrn hd_pos hd_dvd hSNF).1

/-- For any rectangular integer Smith normal form `U * A * V = rectDiagonal m n d`, the canonical
invariant factor `A.invFactor i` agrees with `d i` for all `i : Fin r`. -/
theorem invFactor_eq_of_rect_smith_normal_form {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    {A : Matrix (Fin m) (Fin n) ℤ} {U : GL (Fin m) ℤ} {V : GL (Fin n) ℤ} {d : Fin r → ℤ}
    (hd_pos : ∀ i : Fin r, 0 < d i) (hd_dvd : ∀ ⦃i j : Fin r⦄, i ≤ j → d i ∣ d j)
    (hSNF : (U : Matrix (Fin m) (Fin m) ℤ) * A * (V : Matrix (Fin n) (Fin n) ℤ) =
      rectDiagonal m n d) (i : Fin r) :
    A.invFactor i = d i :=
  (snfRank_and_invFactor_eq_of_rect_snf hrm hrn hd_pos hd_dvd hSNF).2 i

/-- For `i < A.snfRank`, `0 < A.invFactor i`. -/
theorem invFactor_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) {i : ℕ} (hi : i < A.snfRank) :
    0 < A.invFactor i := by
  obtain ⟨r, hrk, hrm, U, V, d, hd_pos, hd_dvd, hSNF⟩ := exists_rect_smith_normal_form A
  obtain ⟨hr, hd_eq⟩ := snfRank_and_invFactor_eq_of_rect_snf hrk hrm hd_pos
    (fun _ _ h ↦ hd_dvd _ _ h) hSNF
  have hi' : i < r := hr ▸ hi
  have h1 := hd_eq ⟨i, hi'⟩
  dsimp at h1
  rw [h1]
  exact hd_pos ⟨i, hi'⟩

/-- Every invariant factor `A.invFactor i` is nonnegative. -/
theorem invFactor_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    0 ≤ A.invFactor i := by
  by_cases hi : i < A.snfRank
  · exact (invFactor_pos A hi).le
  · rw [invFactor_of_ge A (not_lt.mp hi)]

/-- `A.invFactor i = 0` iff `A.snfRank ≤ i`. -/
theorem invFactor_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    A.invFactor i = 0 ↔ A.snfRank ≤ i := by
  constructor
  · intro h
    by_contra hlt
    exact (invFactor_pos A (not_le.mp hlt)).ne' h
  · exact invFactor_of_ge A

/-- Divisibility chain for `Matrix.invFactor`: `i ≤ j → A.invFactor i ∣ A.invFactor j`. -/
theorem invFactor_dvd_invFactor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) {i j : ℕ} (hij : i ≤ j) :
    A.invFactor i ∣ A.invFactor j := by
  by_cases hj : j < A.snfRank
  · obtain ⟨r, hrk, hrm, U, V, d, hd_pos, hd_dvd, hSNF⟩ := exists_rect_smith_normal_form A
    obtain ⟨hr, hd_eq⟩ := snfRank_and_invFactor_eq_of_rect_snf hrk hrm hd_pos
      (fun _ _ h ↦ hd_dvd _ _ h) hSNF
    have hj' : j < r := hr ▸ hj
    have hi' : i < r := lt_of_le_of_lt hij hj'
    have h1 := hd_eq ⟨i, hi'⟩
    have h2 := hd_eq ⟨j, hj'⟩
    dsimp at h1 h2
    rw [h1, h2]
    exact hd_dvd ⟨i, hi'⟩ ⟨j, hj'⟩ hij
  · rw [invFactor_of_ge A (not_lt.mp hj)]
    exact dvd_zero _

/-- The product of the first `k` invariant factors equals the `k`-th determinantal divisor
`A.minorGcdK k` for all `k : ℕ`. -/
theorem prod_invFactor_eq_minorGcdK {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) :
    (∏ i : Fin k, A.invFactor i) = A.minorGcdK k := by
  obtain ⟨r, hrk, hrm, U, V, d, hd_pos, hd_dvd, hSNF⟩ := exists_rect_smith_normal_form A
  obtain ⟨hr, hd_eq⟩ := snfRank_and_invFactor_eq_of_rect_snf hrk hrm hd_pos
    (fun _ _ h ↦ hd_dvd _ _ h) hSNF
  by_cases hk : k ≤ r
  · rw [← minorGcdK_unit_mul_unit U A V, hSNF,
      minorGcdK_rectDiagonal_of_le hrk hrm hk (fun i ↦ (hd_pos i).le) (fun _ _ h ↦ hd_dvd _ _ h)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact hd_eq (Fin.castLE hk i)
  · have hkr : r < k := lt_of_not_ge hk
    have hk_eq0 : A.minorGcdK k = 0 := by
      rw [← minorGcdK_unit_mul_unit U A V, hSNF, minorGcdK_rectDiagonal_of_lt hkr]
    rw [hk_eq0, Finset.prod_eq_zero_iff]
    exact ⟨⟨r, hkr⟩, Finset.mem_univ _, invFactor_of_ge A hr.le⟩

/-- Transposition preserves all invariant factors. -/
@[simp]
theorem invFactor_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    Aᵀ.invFactor i = A.invFactor i := by
  simp [invFactor_def]

/-- Two-sided unimodular multiplication preserves all invariant factors. -/
theorem invFactor_unit_mul_unit {m n : ℕ} (U : GL (Fin m) ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (V : GL (Fin n) ℤ) (i : ℕ) :
    ((U : Matrix (Fin m) (Fin m) ℤ) * A * (V : Matrix (Fin n) (Fin n) ℤ)).invFactor i =
      A.invFactor i := by
  simp [invFactor_def]

/-- Left unimodular multiplication preserves all invariant factors. -/
@[simp]
theorem invFactor_unit_mul {m n : ℕ} (U : GL (Fin m) ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) :
    ((U : Matrix (Fin m) (Fin m) ℤ) * A).invFactor i = A.invFactor i := by
  simpa using invFactor_unit_mul_unit U A 1 i

/-- Right unimodular multiplication preserves all invariant factors. -/
@[simp]
theorem invFactor_mul_unit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (V : GL (Fin n) ℤ) (i : ℕ) :
    (A * (V : Matrix (Fin n) (Fin n) ℤ)).invFactor i = A.invFactor i := by
  simpa using invFactor_unit_mul_unit 1 A V i

/-- Reindexing rows and columns by equivalences preserves all invariant factors. -/
@[simp]
theorem invFactor_submatrix_equiv {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (e₁ : Fin m' ≃ Fin m) (e₂ : Fin n' ≃ Fin n) (i : ℕ) :
    (A.submatrix e₁ e₂).invFactor i = A.invFactor i := by
  simp [invFactor_def]

/-- Exact invariant factors of a `rectDiagonal` matrix carrying a positive divisibility chain. -/
@[simp]
theorem invFactor_rectDiagonal {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n) {d : Fin r → ℤ}
    (hd_pos : ∀ i : Fin r, 0 < d i) (hd_dvd : ∀ ⦃i j : Fin r⦄, i ≤ j → d i ∣ d j) (i : ℕ) :
    (rectDiagonal m n d).invFactor i = if h : i < r then d ⟨i, h⟩ else 0 := by
  obtain ⟨hr, hd_eq⟩ := snfRank_and_invFactor_eq_of_rect_snf (A := rectDiagonal m n d)
    hrm hrn hd_pos hd_dvd (U := 1) (V := 1) (by simp)
  split_ifs with hi
  · exact hd_eq ⟨i, hi⟩
  · exact invFactor_of_ge _ (hr.symm ▸ not_lt.mp hi)

end SnfRankAndInvFactor

/-! ### 4. Cauchy rank and nullity interlacing -/

section CauchyInterlacing

private lemma rank_submatrix_equiv {K : Type*} [Field K] {m n m' n' : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (e₁ : Fin m' ≃ Fin m) (e₂ : Fin n' ≃ Fin n) :
    (A.submatrix e₁ e₂).rank = A.rank := by
  refine le_antisymm (rank_submatrix_le A e₁ e₂) ?_
  have h := rank_submatrix_le (A.submatrix e₁ e₂) e₁.symm e₂.symm
  rwa [submatrix_submatrix, Equiv.self_comp_symm, Equiv.self_comp_symm, submatrix_id_id] at h

private lemma rank_submatrix_castSucc_add_one {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin n) K) :
    A.rank ≤ (A.submatrix Fin.castSucc id).rank + 1 := by
  have hrow_eq : A.rank = Module.finrank K (Submodule.span K (Set.range A.row)) := by
    rw [← finrank_span_range_row]
  have hsub_eq : (A.submatrix Fin.castSucc id).rank =
      Module.finrank K (Submodule.span K (Set.range (A.submatrix Fin.castSucc id).row)) := by
    rw [← finrank_span_range_row]
  rw [hrow_eq, hsub_eq]
  have hspan_le : Submodule.span K (Set.range A.row) ≤
      Submodule.span K (Set.range (A.submatrix Fin.castSucc id).row) ⊔
        (K ∙ A.row (Fin.last m)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    | cast j =>
      refine Submodule.mem_sup_left (Submodule.subset_span ⟨j, ?_⟩)
      ext k
      rfl
  have hfin := Submodule.finrank_mono hspan_le
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span K (Set.range (A.submatrix Fin.castSucc id).row))
    (K ∙ A.row (Fin.last m))
  have hline : Module.finrank K (K ∙ A.row (Fin.last m)) ≤ 1 := by
    by_cases hv : A.row (Fin.last m) = 0
    · rw [hv, Submodule.span_zero_singleton, finrank_bot]
      exact zero_le_one
    · rw [finrank_span_singleton hv]
  omega

/-- Any embedding `r : Fin m' ↪ Fin m` extends to a permutation `σ` of `Fin m` mapping the
initial segment `Fin.castLE hm` onto `r`. -/
lemma exists_perm_submatrix_castSucc {m' m : ℕ} (r : Fin m' ↪ Fin m) :
    ∃ (hm : m' ≤ m) (σ : Equiv.Perm (Fin m)),
      (fun i : Fin m' ↦ σ (Fin.castLE hm i)) = r := by
  classical
  have hm : m' ≤ m := by simpa using Fintype.card_le_of_injective r r.injective
  let rest : Finset (Fin m) := Finset.univ \ Finset.univ.image r
  have hrest_card : rest.card = m - m' := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ r.injective, Finset.card_univ, Fintype.card_fin]
  let g : Fin (m - m') ≃o rest := rest.orderIsoOfFin hrest_card
  let eSum : Fin m' ⊕ Fin (m - m') ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
  let f : Fin m → Fin m := fun i ↦
    match eSum.symm i with
    | Sum.inl a => r a
    | Sum.inr b => (g b).val
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    have hcases (x : Fin m') (a : Fin (m - m')) : r x ≠ (g a).val := by
      intro h
      have hmem : r x ∈ rest := h ▸ (g a).property
      rw [Finset.mem_sdiff] at hmem
      exact hmem.2 (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    have hinj_sum : ∀ s₁ s₂ : Fin m' ⊕ Fin (m - m'),
        Sum.elim r (fun b ↦ (g b).val) s₁ = Sum.elim r (fun b ↦ (g b).val) s₂ → s₁ = s₂ := by
      rintro (a₁ | b₁) (a₂ | b₂) h
      · exact congrArg Sum.inl (r.injective h)
      · exact False.elim (hcases a₁ b₂ h)
      · exact False.elim (hcases a₂ b₁ h.symm)
      · exact congrArg Sum.inr (g.injective (Subtype.ext h))
    have h0 : Sum.elim r (fun b ↦ (g b).val) (eSum.symm i₁) =
        Sum.elim r (fun b ↦ (g b).val) (eSum.symm i₂) := by
      cases h1 : eSum.symm i₁ <;> cases h2 : eSum.symm i₂ <;>
        simpa [f, h1, h2] using heq
    exact eSum.symm.injective (hinj_sum _ _ h0)
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨hm, σ, funext fun a ↦ ?_⟩
  have hcast : eSum (Sum.inl a) = Fin.castLE hm a := by
    ext
    simp [eSum]
  change f (Fin.castLE hm a) = r a
  rw [← hcast]
  simp [f, Equiv.symm_apply_apply]

private lemma rank_le_rank_submatrix_rows_add {K : Type*} [Field K] :
    ∀ {d m' n : ℕ} {m : ℕ} (_hm : m' + d = m) (A : Matrix (Fin m) (Fin n) K)
      (r : Fin m' ↪ Fin m),
      A.rank ≤ (A.submatrix r id).rank + d
  | 0, m', n, m, hm, A, r => by
    subst hm
    have hbij : Function.Bijective r :=
      (Fintype.bijective_iff_injective_and_card r).mpr ⟨r.injective, rfl⟩
    let σ : Equiv.Perm (Fin (m' + 0)) := Equiv.ofBijective r hbij
    have hsub : A.submatrix r id = A.submatrix σ (Equiv.refl (Fin n)) := rfl
    rw [hsub, rank_submatrix_equiv]
    omega
  | d + 1, m', n, m, hm, A, r => by
    obtain ⟨hmle, σ, hσ⟩ := exists_perm_submatrix_castSucc r
    let Aσ : Matrix (Fin m) (Fin n) K := A.submatrix σ id
    have hA_eq : A.rank = Aσ.rank := by
      change A.rank = (A.submatrix σ (Equiv.refl (Fin n))).rank
      rw [rank_submatrix_equiv]
    let e_m : Fin ((m - 1) + 1) ≃ Fin m := finCongr (by omega)
    let A' : Matrix (Fin ((m - 1) + 1)) (Fin n) K := Aσ.submatrix e_m id
    have hA'_eq : Aσ.rank = A'.rank := by
      change Aσ.rank = (Aσ.submatrix e_m (Equiv.refl (Fin n))).rank
      rw [rank_submatrix_equiv]
    have hstep := rank_submatrix_castSucc_add_one A'
    have hhm : m' + d = m - 1 := by rw [← hm]; omega
    let r' : Fin m' ↪ Fin (m - 1) := Fin.castLEEmb (by omega)
    have hsub_r' : (A'.submatrix Fin.castSucc id).submatrix r' id = A.submatrix r id := by
      ext i j
      dsimp only [submatrix_apply, id_eq, A', Aσ, r']
      have heq : Fin.castLE hmle i = e_m (Fin.castSucc (Fin.castLE (by omega) i)) := by
        ext
        simp [e_m]
      change A (σ (e_m (Fin.castSucc (Fin.castLE (by omega) i)))) j = A (r i) j
      rw [← heq]
      exact congrArg (fun t ↦ A t j) (congrFun hσ i)
    have hih := rank_le_rank_submatrix_rows_add hhm (A'.submatrix Fin.castSucc id) r'
    rw [hsub_r'] at hih
    omega

/-- **Cauchy rank interlacing over any field.** Deleting `m - m'` rows and `n - n'` columns from
`A : Matrix (Fin m) (Fin n) K` decreases its rank by at most `(m - m') + (n - n')`. -/
theorem rank_le_rank_submatrix_add {K : Type*} [Field K] {m n m' n' : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (r : Fin m' ↪ Fin m) (c : Fin n' ↪ Fin n) :
    A.rank ≤ (A.submatrix r c).rank + (m - m') + (n - n') := by
  have hm : m' ≤ m := by simpa using Fintype.card_le_of_injective r r.injective
  have hn : n' ≤ n := by simpa using Fintype.card_le_of_injective c c.injective
  have h1 := rank_le_rank_submatrix_rows_add (Nat.add_sub_of_le hm) A r
  have h2 := rank_le_rank_submatrix_rows_add (Nat.add_sub_of_le hn) (A.submatrix r id)ᵀ c
  have htr1 : ((A.submatrix r id)ᵀ).rank = (A.submatrix r id).rank := by rw [rank_transpose]
  have htr2 : (((A.submatrix r id)ᵀ).submatrix c id).rank = (A.submatrix r c).rank := by
    rw [← rank_transpose]
    congr 1
  rw [htr1, htr2] at h2
  omega

/-- Passing to any submatrix over `ℤ` cannot increase `snfRank`. -/
theorem snfRank_submatrix_le {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (r : Fin m' ↪ Fin m) (c : Fin n' ↪ Fin n) :
    (A.submatrix r c).snfRank ≤ A.snfRank := by
  rw [snfRank_def, snfRank_def, ← submatrix_map]
  exact Matrix.rank_submatrix_le _ r c

/-- **Cauchy SNF-rank interlacing over `ℤ`.** Deleting `m - m'` rows and `n - n'` columns reduces
`A.snfRank` by at most `(m - m') + (n - n')`. -/
theorem snfRank_le_snfRank_submatrix_add {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (r : Fin m' ↪ Fin m) (c : Fin n' ↪ Fin n) :
    A.snfRank ≤ (A.submatrix r c).snfRank + (m - m') + (n - n') := by
  rw [snfRank_def, snfRank_def, ← submatrix_map]
  exact rank_le_rank_submatrix_add _ r c

/-- **Cauchy nullity interlacing over `ℤ`.** Deleting `m - m'` rows and `n - n'` columns yields
`n' - (A.submatrix r c).snfRank ≤ (n - A.snfRank) + (m - m')`. -/
theorem sub_snfRank_le_sub_snfRank_add {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (r : Fin m' ↪ Fin m) (c : Fin n' ↪ Fin n) :
    n' - (A.submatrix r c).snfRank ≤ (n - A.snfRank) + (m - m') := by
  have hm : m' ≤ m := by simpa using Fintype.card_le_of_injective r r.injective
  have hn : n' ≤ n := by simpa using Fintype.card_le_of_injective c c.injective
  have h1 := snfRank_le_snfRank_submatrix_add A r c
  have h2 := snfRank_le_right A
  have h3 := snfRank_le_right (A.submatrix r c)
  omega

/-- **Kernel dimension interlacing over `ℚ`.** If `B = A.submatrix r c`, then the rational
nullity of `B` is bounded by the rational nullity of `A` plus `m - m'` (the number of deleted
rows). Equivalently, for `m - m' = Δ`, `nullity(A) ≥ nullity(B) - Δ`. -/
theorem finrank_ker_submatrix_le_add {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (r : Fin m' ↪ Fin m) (c : Fin n' ↪ Fin n) :
    Module.finrank ℚ (LinearMap.ker ((A.submatrix r c).map (Int.castRingHom ℚ)).mulVecLin) ≤
      Module.finrank ℚ (LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin) + (m - m') := by
  rw [finrank_ker_map_rat_eq_sub_snfRank, finrank_ker_map_rat_eq_sub_snfRank]
  exact sub_snfRank_le_sub_snfRank_add A r c

end CauchyInterlacing

/-! ### 5. Prime-modular rank characterization of invariant factors -/

section ModularRank

private lemma rank_rectDiagonal_of_field {K : Type*} [Field K] [DecidableEq K]
    {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n) (d : Fin r → K) :
    (rectDiagonal m n d).rank = (Finset.univ.filter fun j : Fin r ↦ d j ≠ 0).card := by
  classical
  let s : Finset (Fin r) := Finset.univ.filter fun j : Fin r ↦ d j ≠ 0
  let v : s → (Fin m → K) := fun j ↦ Pi.single (Fin.castLE hrm j.val) (1 : K)
  have hv_lin : LinearIndependent K v := by
    have hinj : Function.Injective (fun j : s ↦ Fin.castLE hrm j.val) := fun j₁ j₂ h ↦
      Subtype.ext (Fin.castLE_injective hrm h)
    exact (Pi.linearIndependent_single_one (Fin m) K).comp _ hinj
  have hrange : LinearMap.range (rectDiagonal m n d).mulVecLin =
      Submodule.span K (Set.range v) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have hx : (rectDiagonal m n d *ᵥ x) = ∑ j ∈ s, (d j * x (Fin.castLE hrn j)) •
          Pi.single (Fin.castLE hrm j) (1 : K) := by
        ext i
        rw [rectDiagonal_mulVec_apply, Finset.sum_apply]
        by_cases hi : (i : ℕ) < r
        · have hin : (i : ℕ) < n := lt_of_lt_of_le hi hrn
          rw [dite_eq_left ⟨hi, hin⟩]
          let j₀ : Fin r := ⟨i, hi⟩
          by_cases hdj : d j₀ = 0
          · have hzero : d j₀ * x ⟨i, hin⟩ = 0 := by rw [hdj, zero_mul]
            rw [hzero]
            refine (Finset.sum_eq_zero fun j hj ↦ ?_).symm
            have hne : Fin.castLE hrm j ≠ i := fun h ↦ by
              have : j = j₀ := Fin.ext (by simpa [j₀, Fin.ext_iff] using h)
              subst this
              exact (Finset.mem_filter.mp hj).2 hdj
            simp [hne]
          · have hmem : j₀ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj⟩
            rw [Finset.sum_eq_single j₀]
            · simp only [Pi.smul_apply, smul_eq_mul,
                show Fin.castLE hrm j₀ = i from Fin.ext rfl, Pi.single_eq_same, mul_one]
              rfl
            · intro j _ hj
              have hne : Fin.castLE hrm j ≠ i := fun h ↦
                hj (Fin.ext (by simpa [Fin.ext_iff, j₀] using h))
              simp [hne]
            · intro hnot; exact False.elim (hnot hmem)
        · rw [dite_eq_right (fun h ↦ hi h.1)]
          refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
          have hne : Fin.castLE hrm j ≠ i := fun h ↦ hi (by rw [← h]; exact j.isLt)
          simp [hne]
      rw [Matrix.mulVecLin_apply, hx]
      exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      refine ⟨Pi.single (Fin.castLE hrn j) (d j)⁻¹, ?_⟩
      ext i
      rw [Matrix.mulVecLin_apply, rectDiagonal_mulVec_apply]
      dsimp only [v]
      by_cases hi : (i : ℕ) < r ∧ (i : ℕ) < n
      · rw [dite_eq_left hi]
        by_cases hij : (i : ℕ) = (j : ℕ)
        · have hj_eq : ⟨i, hi.1⟩ = j := Fin.ext hij
          have hci : Fin.castLE hrn j = ⟨i, hi.2⟩ := Fin.ext hij.symm
          have hmi : Fin.castLE hrm j = i := Fin.ext hij.symm
          rw [hj_eq, hci, hmi, Pi.single_eq_same, Pi.single_eq_same,
            mul_inv_cancel₀ (Finset.mem_filter.mp hj).2]
        · have hci : Fin.castLE hrn j ≠ ⟨i, hi.2⟩ := fun h ↦
            hij ((congrArg Fin.val h).symm)
          have hmi : Fin.castLE hrm j ≠ i := fun h ↦
            hij ((congrArg Fin.val h).symm)
          rw [Pi.single_eq_of_ne hci.symm, Pi.single_eq_of_ne hmi.symm, mul_zero]
      · rw [dite_eq_right hi]
        have hmi : Fin.castLE hrm j ≠ i := fun h ↦ by
          have : (i : ℕ) < r := h ▸ j.isLt
          exact hi ⟨this, lt_of_lt_of_le this hrn⟩
        rw [Pi.single_eq_of_ne hmi.symm]
  rw [← Matrix.finrank_range_mulVecLin, hrange, finrank_span_eq_card hv_lin, Fintype.card_coe]

/-- For a prime `p`, the rank over `ZMod p` of `A : Matrix (Fin m) (Fin n) ℤ` equals the number
of nonzero invariant factors of `A` not divisible by `p`. -/
theorem rank_map_zmod_eq_card_not_dvd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] :
    (A.map (Int.castRingHom (ZMod p))).rank =
      (Finset.univ.filter fun j : Fin A.snfRank ↦ ¬ (p : ℤ) ∣ A.invFactor j).card := by
  obtain ⟨r, hrm, hrn, U, V, d, hd_pos, hd_dvd, hSNF⟩ := exists_rect_smith_normal_form A
  obtain ⟨hr, hd_eq⟩ := snfRank_and_invFactor_eq_of_rect_snf hrm hrn hd_pos
    (fun _ _ h ↦ hd_dvd _ _ h) hSNF
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hU_det : IsUnit ((U : Matrix (Fin m) (Fin m) ℤ).map φ).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (isUnits_det_units U).map φ
  have hV_det : IsUnit ((V : Matrix (Fin n) (Fin n) ℤ).map φ).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (isUnits_det_units V).map φ
  have hmap_snf : (U : Matrix (Fin m) (Fin m) ℤ).map φ * A.map φ *
      (V : Matrix (Fin n) (Fin n) ℤ).map φ = rectDiagonal m n (fun j ↦ φ (d j)) := by
    have hcongr := congrArg (Matrix.map · φ) hSNF
    simp only [Matrix.map_mul] at hcongr
    rw [hcongr]
    ext i j
    by_cases h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r
    · simp [rectDiagonal_apply_same _ _ _ _ _ h.1 h.2]
    · by_cases hij : (i : ℕ) = (j : ℕ)
      · have hge : r ≤ (i : ℕ) := by omega
        simp [rectDiagonal_apply_of_ge _ _ _ hge]
      · simp [rectDiagonal_apply_ne _ _ _ hij]
  have hrank_eq : (A.map φ).rank = (rectDiagonal m n (fun j ↦ φ (d j))).rank := by
    rw [← hmap_snf, rank_mul_eq_left_of_isUnit_det _ _ hV_det,
      rank_mul_eq_right_of_isUnit_det _ _ hU_det]
  rw [hrank_eq, rank_rectDiagonal_of_field hrm hrn]
  subst hr
  refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
  rw [hd_eq j]
  simp [φ, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **Modular rank criterion for prime divisibility of invariant factors.** For any prime `p`,
`(p : ℤ)` divides `A.invFactor i` if and only if the rank of `A` modulo `p` is at most `i`. -/
theorem prime_dvd_invFactor_iff_rank_zmod_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] (i : ℕ) :
    (p : ℤ) ∣ A.invFactor i ↔ (A.map (Int.castRingHom (ZMod p))).rank ≤ i := by
  rw [rank_map_zmod_eq_card_not_dvd]
  let s := Finset.univ.filter fun j : Fin A.snfRank ↦ ¬ (p : ℤ) ∣ A.invFactor j
  by_cases hi : i < A.snfRank
  · constructor
    · intro hdvd
      have hsub : s ⊆ Finset.univ.filter (fun j : Fin A.snfRank ↦ (j : ℕ) < i) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have hle : i ≤ (j : ℕ) := Nat.le_of_not_lt hge
        exact hj.2 (dvd_trans hdvd (A.invFactor_dvd_invFactor hle))
      calc s.card ≤ (Finset.univ.filter (fun j : Fin A.snfRank ↦ (j : ℕ) < i)).card :=
            Finset.card_le_card hsub
        _ = (Finset.image (Fin.castLE hi.le) Finset.univ).card := by
            congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_image, Fin.ext_iff, Fin.val_castLE]
            constructor
            · intro hlt; exact ⟨⟨j, hlt⟩, rfl⟩
            · rintro ⟨x, hx⟩; rw [← hx]; exact x.isLt
        _ = i := by
            rw [Finset.card_image_of_injective _ (Fin.castLE_injective hi.le), Finset.card_fin]
    · intro hle
      by_contra hndvd
      have hsup : Finset.univ.image (Fin.castLE (Nat.succ_le_of_lt hi)) ⊆ s := by
        intro j hj
        rw [Finset.mem_image] at hj
        obtain ⟨x, _, rfl⟩ := hj
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro hdvd
        have hle_x : (x : ℕ) ≤ i := Nat.lt_succ_iff.mp x.isLt
        have hdvd' : (p : ℤ) ∣ A.invFactor (x : ℕ) := hdvd
        exact hndvd (dvd_trans hdvd' (A.invFactor_dvd_invFactor hle_x))
      have hcard := Finset.card_le_card hsup
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin] at hcard
      change i + 1 ≤ s.card at hcard
      change s.card ≤ i at hle
      omega
  · have hge : A.snfRank ≤ i := Nat.le_of_not_lt hi
    rw [invFactor_of_ge A hge]
    simp only [dvd_zero, true_iff]
    exact le_trans (Finset.card_le_univ s) (by simpa using hge)

/-- Contrapositive form of `Matrix.prime_dvd_invFactor_iff_rank_zmod_le`. -/
theorem not_prime_dvd_invFactor_iff_lt_rank_zmod {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] (i : ℕ) :
    ¬ (p : ℤ) ∣ A.invFactor i ↔ i < (A.map (Int.castRingHom (ZMod p))).rank := by
  rw [prime_dvd_invFactor_iff_rank_zmod_le, not_le]

/-- Prime-modular Cauchy rank interlacing: for any submatrix `A.submatrix r c` over `ZMod p`,
`rank(A mod p) ≤ rank((A.submatrix r c) mod p) + (m - m') + (n - n')`. -/
theorem rank_zmod_submatrix_interlacing {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (r : Fin m' ↪ Fin m) (c : Fin n' ↪ Fin n) (p : ℕ) [Fact p.Prime] :
    (A.map (Int.castRingHom (ZMod p))).rank ≤
      ((A.submatrix r c).map (Int.castRingHom (ZMod p))).rank + (m - m') + (n - n') := by
  rw [← submatrix_map]
  exact rank_le_rank_submatrix_add _ r c

end ModularRank

end Matrix

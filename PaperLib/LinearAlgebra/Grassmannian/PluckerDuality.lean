module

public import PaperLib.LinearAlgebra.Charpoly.OrthogonalInvariant
public import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
public import PaperLib.LinearAlgebra.Grassmannian.OpenTorus

import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.Matrix.Determinant.SumElim
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Orthogonal Complement Grassmannians and Signed Plücker Duality

This module develops dot-product orthogonal complement duality between complementary Grassmannians
$\mathrm{Gr}_K(p, K^\iota)$ and $\mathrm{Gr}_K(q, K^\iota)$ ($p + q = |\iota|$) over an arbitrary
field $K$ (including positive characteristic), refines complementary Plücker minor duality to the
exact unshuffle sign $\varepsilon(t^c) = \mathrm{sign}(t^c) \in \{\pm 1\}$, constructs the
homogeneous dual Plücker polynomial isomorphism $\Phi_{p, q}$ and proves homogeneous evaluation
scaling and open-torus Grassmannian invariance $\mathrm{Gr}_0(p, n) \leftrightarrow
\mathrm{Gr}_0(q, n)$, and provides an explicit rational Vandermonde / second-difference witness on
$\mathrm{Gr}(2, 5) \leftrightarrow \mathrm{Gr}(3, 5)$ demonstrating sharpness of the unshuffle sign
against both unsigned and naive intersection-cardinality sign rules.

## Main declarations

- `Set.powersetCard.le_val_ofFinEmbEquiv_symm`, `Set.powersetCard.sign_eq_neg_one_pow_sum_sub`,
  `Set.powersetCard.sign_compl_eq`: strict-monotonicity bound $r \le i_r$, inversion-difference
  unshuffle sign formula on $\mathrm{Fin}\,n$, and $\varepsilon(t^c) = (-1)^{p q} \varepsilon(t)$.
- `Matrix.dotOrthogonal_injective`, `Matrix.dotOrthogonal_inj`, `Matrix.dotOrthogonal_eq_iff`,
  `Submodule.IsGrassmannianSubspace.dotOrthogonal`, `Grassmannian.dotOrthogonal`,
  `Grassmannian.dotOrthogonalEquiv`, `Grassmannian.dotOrthogonalSub`,
  `Grassmannian.dotOrthogonalSubEquiv`,
  `Grassmannian.rowSpan_eq_dotOrthogonal_iff_mul_transpose_eq_zero`: characteristic-free orthogonal
  Grassmannian involution $\mathrm{Gr}_K(p, K^\iota) \simeq \mathrm{Gr}_K(q, K^\iota)$ and row-span
  criterion $A B^{\mathsf{T}} = 0$.
- `TauCeti.det_sumElim_single_eq_sign_compl_mul_plucker_compl`,
  `TauCeti.exists_plucker_eq_mul_sign_compl_plucker_compl`,
  `TauCeti.exists_plucker_eq_mul_sign_plucker_compl`,
  `TauCeti.plucker_eq_zero_iff_plucker_compl_eq_zero`,
  `TauCeti.plucker_mul_sign_compl_plucker_compl_eq`,
  `TauCeti.plucker_div_plucker_eq_sign_compl_mul_div`,
  `Matrix.exists_plucker_row_eq_mul_sign_compl_of_mul_transpose_eq_zero`: deterministic stacked
  basis determinant, signed complementary Plücker minor duality, and projective Plücker ratios.
- `Module.Grassmannian.pluckerDualAlgEquiv`, `MvPolynomial.IsHomogeneous.pluckerDualAlgEquiv`,
  `Matrix.pluckerEval_eq_pow_mul_pluckerDualAlgEquiv_of_isHomogeneous`,
  `Matrix.inOpenTorusPlucker_iff_of_mul_transpose_eq_zero`,
  `Grassmannian.inOpenTorus_dotOrthogonal_iff`, `Grassmannian.inOpenTorus_dotOrthogonalSub_iff`:
  dual Plücker algebra isomorphism, homogeneous evaluation scaling, and open-torus duality.
- `Matrix.vandermondeDual25`, `Grassmannian.vandermonde25`,
  `Matrix.inOpenTorusPlucker_vandermondeDual25`,
  `Matrix.not_exists_plucker_vandermondeDual25_eq_mul_plucker_compl`,
  `Matrix.not_exists_plucker_vandermondeDual25_eq_inter_sign_mul_plucker_compl`: rational open-torus
  witness on $\mathrm{Gr}(2, 5) \leftrightarrow \mathrm{Gr}(3, 5)$ and sign-sharpness disproofs.

## References

* Zheyan Wan, *A matrix solution to any polygon equation*, arXiv:2407.07131 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

/-! ### 1. Shuffle-sign inversion-difference and complement formulas -/

namespace Set.powersetCard

private theorem le_val_orderEmb {n p : ℕ} (f : Fin p ↪o Fin n) :
    ∀ (k : ℕ) (hk : k < p), k ≤ (f ⟨k, hk⟩ : ℕ)
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    have ih := le_val_orderEmb f k (Nat.lt_of_succ_lt hk)
    have hlt : (f ⟨k, Nat.lt_of_succ_lt hk⟩ : ℕ) < (f ⟨k + 1, hk⟩ : ℕ) :=
      f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    omega

/-- In the strictly increasing enumeration `Set.powersetCard.ofFinEmbEquiv.symm s` of a `p`-subset
`s` of `Fin n`, the `a`-th element satisfies `(a : ℕ) ≤ (ofFinEmbEquiv.symm s a : ℕ)`. -/
theorem le_val_ofFinEmbEquiv_symm {n p : ℕ} (s : Set.powersetCard (Fin n) p) (a : Fin p) :
    (a : ℕ) ≤ (ofFinEmbEquiv.symm s a : ℕ) :=
  le_val_orderEmb (ofFinEmbEquiv.symm s) a.val a.isLt

/-- **Inversion-difference formula for the unshuffle sign**: for any `p`-subset `s` of `Fin n`,
`Set.powersetCard.sign s = (-1) ^ (∑ a : Fin p, ((ofFinEmbEquiv.symm s a : ℕ) - (a : ℕ)))`. -/
theorem sign_eq_neg_one_pow_sum_sub {n p : ℕ} (s : Set.powersetCard (Fin n) p) :
    Set.powersetCard.sign s =
      (-1 : ℤˣ) ^ (∑ a : Fin p, ((ofFinEmbEquiv.symm s a : ℕ) - (a : ℕ))) := by
  rw [sign_eq_neg_one_pow_sum, ← sum_comp_ofFinEmbEquiv_symm s (fun i : Fin n ↦ (i : ℕ))]
  have hadd :
      (∑ a : Fin p, ((ofFinEmbEquiv.symm s a : ℕ) - (a : ℕ))) + 2 * (∑ a : Fin p, (a : ℕ)) =
        (∑ a : Fin p, (ofFinEmbEquiv.symm s a : ℕ)) + ∑ a : Fin p, (a : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hle := le_val_ofFinEmbEquiv_symm s a
    omega
  rw [← hadd, pow_add, pow_mul]
  norm_num

/-- **Complementary unshuffle sign formula**: for `p + q = Fintype.card ι` and any `q`-subset
`t : Set.powersetCard ι q`, `sign (compl hm t) = (-1) ^ (p * q) * sign t`. -/
theorem sign_compl_eq {ι : Type*} [LinearOrder ι] [Fintype ι] {p q : ℕ}
    (hm : p + q = Fintype.card ι) (t : Set.powersetCard ι q) :
    Set.powersetCard.sign (Set.powersetCard.compl hm t) =
      (-1 : ℤˣ) ^ (p * q) * Set.powersetCard.sign t := by
  have hmul := Set.powersetCard.sign_mul_sign_compl hm t
  have hsq : Set.powersetCard.sign t * Set.powersetCard.sign t = 1 :=
    Int.units_mul_self (Set.powersetCard.sign t)
  calc
    Set.powersetCard.sign (Set.powersetCard.compl hm t)
      = Set.powersetCard.sign t *
          (Set.powersetCard.sign t * Set.powersetCard.sign (Set.powersetCard.compl hm t)) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = Set.powersetCard.sign t * (-1 : ℤˣ) ^ (q * p) := by rw [hmul]
    _ = (-1 : ℤˣ) ^ (p * q) * Set.powersetCard.sign t := by rw [Nat.mul_comm q p, mul_comm]

end Set.powersetCard

/-! ### 2. Orthogonal-complement Grassmannian duality and row-span characterizations -/

namespace Matrix

section DotOrthogonalField

open PaperLib.Matrix

variable {ι K : Type*} [Fintype ι] [Field K]

/-- Over any field `K`, `PaperLib.Matrix.dotOrthogonal` on `Submodule K (ι → K)` is injective. -/
theorem dotOrthogonal_injective :
    Function.Injective (dotOrthogonal : Submodule K (ι → K) → Submodule K (ι → K)) :=
  fun U V h ↦ by rw [← dotOrthogonal_dotOrthogonal U, h, dotOrthogonal_dotOrthogonal V]

@[simp, grind =]
theorem dotOrthogonal_inj {U V : Submodule K (ι → K)} :
    dotOrthogonal U = dotOrthogonal V ↔ U = V :=
  dotOrthogonal_injective.eq_iff

/-- Symmetric characterization: `dotOrthogonal U = V` if and only if `U = dotOrthogonal V`. -/
theorem dotOrthogonal_eq_iff {U V : Submodule K (ι → K)} :
    dotOrthogonal U = V ↔ U = dotOrthogonal V :=
  ⟨fun h ↦ by rw [← h, dotOrthogonal_dotOrthogonal],
    fun h ↦ by rw [h, dotOrthogonal_dotOrthogonal]⟩

end DotOrthogonalField

section RowSpanDotOrthogonal

open PaperLib.Matrix

private theorem mul_transpose_eq_zero_iff_forall_dotProduct_eq_zero
    {κ μ ι R : Type*} [Fintype ι] [CommSemiring R] {A : Matrix κ ι R} {B : Matrix μ ι R} :
    A * Bᵀ = 0 ↔ ∀ i j, A.row i ⬝ᵥ B.row j = 0 :=
  ⟨fun h i j ↦ by simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun h i) j,
    fun h ↦ Matrix.ext fun i j ↦ by simpa [Matrix.mul_apply, dotProduct] using h i j⟩

/-- Over any commutative semiring `R` and finite `ι`, the row span of `B` lies in `dotOrthogonal`
of the row span of `A` if and only if `A * Bᵀ = 0`. -/
theorem rowSpan_le_dotOrthogonal_rowSpan_iff_mul_transpose_eq_zero
    {κ μ ι R : Type*} [Fintype ι] [CommSemiring R] (A : Matrix κ ι R) (B : Matrix μ ι R) :
    Submodule.span R (Set.range B.row) ≤ dotOrthogonal (Submodule.span R (Set.range A.row)) ↔
      A * Bᵀ = 0 := by
  rw [Submodule.span_le, Set.range_subset_iff, mul_transpose_eq_zero_iff_forall_dotProduct_eq_zero]
  refine ⟨fun h i j ↦ ?_, fun h j ↦ mem_dotOrthogonal_iff.mpr fun u hu ↦ ?_⟩
  · rw [dotProduct_comm]
    exact mem_dotOrthogonal_iff.mp (h j) (A.row i) (Submodule.subset_span ⟨i, rfl⟩)
  · refine Submodule.span_induction
      (fun x hx ↦ by rcases hx with ⟨i, rfl⟩; rw [dotProduct_comm]; exact h i j)
      (dotProduct_zero (B.row j))
      (fun _ _ _ _ hx hy ↦ by rw [dotProduct_add, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [dotProduct_smul, hx, smul_zero]) hu

/-- Over any field `K`, for linearly independent row matrices `A : Matrix (Fin p) ι K` and
`B : Matrix (Fin q) ι K` with `p + q = Fintype.card ι`, `span B.row = dotOrthogonal (span A.row)`
holds if and only if `A * Bᵀ = 0`. -/
theorem rowSpan_eq_dotOrthogonal_rowSpan_iff_mul_transpose_eq_zero
    {ι K : Type*} [Fintype ι] [Field K] {p q : ℕ} (hm : p + q = Fintype.card ι)
    {A : Matrix (Fin p) ι K} {B : Matrix (Fin q) ι K}
    (hA : LinearIndependent K A.row) (hB : LinearIndependent K B.row) :
    Submodule.span K (Set.range B.row) = dotOrthogonal (Submodule.span K (Set.range A.row)) ↔
      A * Bᵀ = 0 := by
  rw [← rowSpan_le_dotOrthogonal_rowSpan_iff_mul_transpose_eq_zero]
  refine ⟨le_of_eq, fun hle ↦ Submodule.eq_of_le_of_finrank_eq hle ?_⟩
  have hsum := finrank_add_finrank_dotOrthogonal (Submodule.span K (Set.range A.row))
  have hrA : Module.finrank K (Submodule.span K (Set.range A.row)) = p :=
    (finrank_span_eq_card hA).trans (Fintype.card_fin p)
  have hrB : Module.finrank K (Submodule.span K (Set.range B.row)) = q :=
    (finrank_span_eq_card hB).trans (Fintype.card_fin q)
  omega

end RowSpanDotOrthogonal

end Matrix

/-- Over any field `K` and finite `ι` with `p + q = Fintype.card ι`, `PaperLib.Matrix.dotOrthogonal`
maps `p`-dimensional Grassmannian subspaces of `ι → K` to `q`-dimensional Grassmannian subspaces. -/
theorem Submodule.IsGrassmannianSubspace.dotOrthogonal {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {p q : ℕ} (hm : p + q = Fintype.card ι) {U : Submodule K (ι → K)}
    (hU : U.IsGrassmannianSubspace p) :
    (PaperLib.Matrix.dotOrthogonal U).IsGrassmannianSubspace q := by
  rw [Submodule.isGrassmannianSubspace_iff] at hU ⊢
  refine ⟨inferInstance, ?_⟩
  have hsum := PaperLib.Matrix.finrank_add_finrank_dotOrthogonal U
  omega

/-- For `p + q = Fintype.card ι`, complementary Grassmannians on `ι` share the same Grassmannian
dimension `p * q`. -/
theorem grassmannianDim_dotOrthogonal {p q : ℕ} {ι : Type*} [Fintype ι]
    (hm : p + q = Fintype.card ι) :
    grassmannianDim p (Fintype.card ι) = grassmannianDim q (Fintype.card ι) := by
  rw [grassmannianDim_def, grassmannianDim_def, show Fintype.card ι - p = q by omega,
    show Fintype.card ι - q = p by omega, Nat.mul_comm]

namespace Grassmannian

variable {K : Type*} [Field K]

/-- The dot-product orthogonal complement of `G : Grassmannian K p (ι → K)` as a point of
`Grassmannian K q (ι → K)` when `p + q = Fintype.card ι`. -/
def dotOrthogonal {ι : Type*} [Fintype ι] {p q : ℕ} (hm : p + q = Fintype.card ι)
    (G : Grassmannian K p (ι → K)) : Grassmannian K q (ι → K) :=
  ⟨PaperLib.Matrix.dotOrthogonal G.submodule, G.property.dotOrthogonal hm⟩

/-- Definitional unfolding of `Grassmannian.dotOrthogonal`. -/
theorem dotOrthogonal_def {ι : Type*} [Fintype ι] {p q : ℕ} (hm : p + q = Fintype.card ι)
    (G : Grassmannian K p (ι → K)) :
    G.dotOrthogonal hm =
        ⟨PaperLib.Matrix.dotOrthogonal G.submodule, G.property.dotOrthogonal hm⟩ := rfl

@[simp, grind =]
theorem submodule_dotOrthogonal {ι : Type*} [Fintype ι] {p q : ℕ} (hm : p + q = Fintype.card ι)
    (G : Grassmannian K p (ι → K)) :
    (G.dotOrthogonal hm).submodule = PaperLib.Matrix.dotOrthogonal G.submodule := rfl

@[simp, grind =]
theorem mem_dotOrthogonal_iff {ι : Type*} [Fintype ι] {p q : ℕ} (hm : p + q = Fintype.card ι)
    {G : Grassmannian K p (ι → K)} {w : ι → K} :
    w ∈ G.dotOrthogonal hm ↔ ∀ u ∈ G, w ⬝ᵥ u = 0 := Iff.rfl

/-- Double-orthogonal involutivity on `Grassmannian`. -/
@[simp, grind =]
theorem dotOrthogonal_dotOrthogonal {ι : Type*} [Fintype ι] {p q : ℕ}
    (hm : p + q = Fintype.card ι) (hm' : q + p = Fintype.card ι)
    (G : Grassmannian K p (ι → K)) : (G.dotOrthogonal hm).dotOrthogonal hm' = G :=
  Grassmannian.ext (PaperLib.Matrix.dotOrthogonal_dotOrthogonal G.submodule)

/-- `Grassmannian.dotOrthogonal hm` is injective. -/
theorem dotOrthogonal_injective {ι : Type*} [Fintype ι] {p q : ℕ} (hm : p + q = Fintype.card ι) :
    Function.Injective (dotOrthogonal hm : Grassmannian K p (ι → K) → Grassmannian K q (ι → K)) :=
  fun G₁ G₂ h ↦ by
    have hm' : q + p = Fintype.card ι := (Nat.add_comm q p).trans hm
    rw [← dotOrthogonal_dotOrthogonal hm hm' G₁, h, dotOrthogonal_dotOrthogonal hm hm' G₂]

@[simp, grind =]
theorem dotOrthogonal_inj {ι : Type*} [Fintype ι] {p q : ℕ} (hm : p + q = Fintype.card ι)
    {G₁ G₂ : Grassmannian K p (ι → K)} : G₁.dotOrthogonal hm = G₂.dotOrthogonal hm ↔ G₁ = G₂ :=
  (dotOrthogonal_injective hm).eq_iff

/-- The involutive orthogonal-complement equivalence
`Grassmannian K p (ι → K) ≃ Grassmannian K q (ι → K)` for `p + q = Fintype.card ι`. -/
def dotOrthogonalEquiv {ι : Type*} [Fintype ι] {p q : ℕ} (hm : p + q = Fintype.card ι) :
    Grassmannian K p (ι → K) ≃ Grassmannian K q (ι → K) where
  toFun := dotOrthogonal hm
  invFun := dotOrthogonal ((Nat.add_comm q p).trans hm)
  left_inv G := dotOrthogonal_dotOrthogonal hm ((Nat.add_comm q p).trans hm) G
  right_inv H := dotOrthogonal_dotOrthogonal ((Nat.add_comm q p).trans hm) hm H

/-- Definitional unfolding of `Grassmannian.dotOrthogonalEquiv`. -/
theorem dotOrthogonalEquiv_def {ι : Type*} [Fintype ι] {p q : ℕ} (hm : p + q = Fintype.card ι) :
    (dotOrthogonalEquiv hm : Grassmannian K p (ι → K) ≃ Grassmannian K q (ι → K)) =
      { toFun := dotOrthogonal hm
        invFun := dotOrthogonal ((Nat.add_comm q p).trans hm)
        left_inv := fun G ↦ dotOrthogonal_dotOrthogonal hm ((Nat.add_comm q p).trans hm) G
        right_inv := fun H ↦ dotOrthogonal_dotOrthogonal ((Nat.add_comm q p).trans hm) hm H } := rfl

@[simp, grind =]
theorem dotOrthogonalEquiv_apply {ι : Type*} [Fintype ι] {p q : ℕ} (hm : p + q = Fintype.card ι)
    (G : Grassmannian K p (ι → K)) : dotOrthogonalEquiv hm G = G.dotOrthogonal hm := rfl

@[simp, grind =]
theorem dotOrthogonalEquiv_symm_apply {ι : Type*} [Fintype ι] {p q : ℕ}
    (hm : p + q = Fintype.card ι) (H : Grassmannian K q (ι → K)) :
    (dotOrthogonalEquiv hm).symm H = H.dotOrthogonal ((Nat.add_comm q p).trans hm) := rfl

/-- Row-span characterization of `Grassmannian.dotOrthogonal`: if the rows of `A` span `G` and the
rows of `B : Matrix (Fin q) ι K` are linearly independent, then `span B.row = (G.dotOrthogonal hm)`
holds if and only if `A * Bᵀ = 0`. -/
theorem rowSpan_eq_dotOrthogonal_iff_mul_transpose_eq_zero {ι : Type*} [Fintype ι] {p q : ℕ}
    (hm : p + q = Fintype.card ι) {G : Grassmannian K p (ι → K)}
    {A : Matrix (Fin p) ι K} {B : Matrix (Fin q) ι K}
    (hspanA : Submodule.span K (Set.range A.row) = G.submodule) (hB : LinearIndependent K B.row) :
    Submodule.span K (Set.range B.row) = (G.dotOrthogonal hm).submodule ↔ A * Bᵀ = 0 := by
  rw [submodule_dotOrthogonal, ← hspanA,
    ← Matrix.rowSpan_le_dotOrthogonal_rowSpan_iff_mul_transpose_eq_zero]
  refine ⟨le_of_eq, fun hle ↦ Submodule.eq_of_le_of_finrank_eq hle ?_⟩
  have hrB : Module.finrank K (Submodule.span K (Set.range B.row)) = q :=
    (finrank_span_eq_card hB).trans (Fintype.card_fin q)
  have hrG :
      Module.finrank K (PaperLib.Matrix.dotOrthogonal (Submodule.span K (Set.range A.row))) =
        q := by
    rw [hspanA, ← submodule_dotOrthogonal hm]
    exact (G.dotOrthogonal hm).finrank_submodule
  omega

/-- Row-wise dot-product form of
`Grassmannian.rowSpan_eq_dotOrthogonal_iff_mul_transpose_eq_zero`. -/
theorem rowSpan_eq_dotOrthogonal_iff_forall_dotProduct_eq_zero {ι : Type*} [Fintype ι] {p q : ℕ}
    (hm : p + q = Fintype.card ι) {G : Grassmannian K p (ι → K)}
    {A : Matrix (Fin p) ι K} {B : Matrix (Fin q) ι K}
    (hspanA : Submodule.span K (Set.range A.row) = G.submodule) (hB : LinearIndependent K B.row) :
    Submodule.span K (Set.range B.row) = (G.dotOrthogonal hm).submodule ↔
      ∀ i j, A.row i ⬝ᵥ B.row j = 0 := by
  rw [rowSpan_eq_dotOrthogonal_iff_mul_transpose_eq_zero hm hspanA hB]
  exact ⟨fun h i j ↦ by simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun h i) j,
    fun h ↦ Matrix.ext fun i j ↦ by simpa [Matrix.mul_apply, dotProduct] using h i j⟩

/-- Specialization of `Grassmannian.dotOrthogonal` on `Fin n → K` for `p ≤ n`. -/
def dotOrthogonalSub {p n : ℕ} (hp : p ≤ n) (G : Grassmannian K p (Fin n → K)) :
    Grassmannian K (n - p) (Fin n → K) :=
  G.dotOrthogonal ((Nat.add_sub_of_le hp).trans (Fintype.card_fin n).symm)

/-- Definitional unfolding of `Grassmannian.dotOrthogonalSub`. -/
theorem dotOrthogonalSub_def {p n : ℕ} (hp : p ≤ n) (G : Grassmannian K p (Fin n → K)) :
    G.dotOrthogonalSub hp =
      G.dotOrthogonal ((Nat.add_sub_of_le hp).trans (Fintype.card_fin n).symm) := rfl

@[simp, grind =]
theorem submodule_dotOrthogonalSub {p n : ℕ} (hp : p ≤ n) (G : Grassmannian K p (Fin n → K)) :
    (G.dotOrthogonalSub hp).submodule = PaperLib.Matrix.dotOrthogonal G.submodule := rfl

/-- Specialization of `Grassmannian.dotOrthogonalEquiv` on `Fin n → K` for `p ≤ n`. -/
def dotOrthogonalSubEquiv {p n : ℕ} (hp : p ≤ n) :
    Grassmannian K p (Fin n → K) ≃ Grassmannian K (n - p) (Fin n → K) :=
  dotOrthogonalEquiv ((Nat.add_sub_of_le hp).trans (Fintype.card_fin n).symm)

/-- Definitional unfolding of `Grassmannian.dotOrthogonalSubEquiv`. -/
theorem dotOrthogonalSubEquiv_def {p n : ℕ} (hp : p ≤ n) :
    (dotOrthogonalSubEquiv hp :
      Grassmannian K p (Fin n → K) ≃ Grassmannian K (n - p) (Fin n → K)) =
      dotOrthogonalEquiv ((Nat.add_sub_of_le hp).trans (Fintype.card_fin n).symm) := rfl

@[simp, grind =]
theorem dotOrthogonalSubEquiv_apply {p n : ℕ} (hp : p ≤ n) (G : Grassmannian K p (Fin n → K)) :
    dotOrthogonalSubEquiv hp G = G.dotOrthogonalSub hp := rfl

@[simp, grind =]
theorem dotOrthogonalSubEquiv_symm_apply {p n : ℕ} (hp : p ≤ n)
    (H : Grassmannian K (n - p) (Fin n → K)) :
    (dotOrthogonalSubEquiv hp).symm H =
      H.dotOrthogonal ((Nat.add_comm (n - p) p).trans
        ((Nat.add_sub_of_le hp).trans (Fintype.card_fin n).symm)) := rfl

end Grassmannian

/-! ### 3. Signed complementary Plücker duality and projective ratios -/

namespace TauCeti

/-- **Deterministic complementary-minor determinant formula**: over any commutative ring `R` and
finite linearly ordered `ι` with `p + q = Fintype.card ι`, against
`finSumFinEquiv.trans (Fintype.orderIsoFinOfCardEq ι hm.symm)`, the determinant of `x` stacked
above the standard basis vectors at `t` equals `sign (compl hm t) * plucker x (compl hm t)`. -/
theorem det_sumElim_single_eq_sign_compl_mul_plucker_compl
    {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] [Fintype ι] {p q : ℕ}
    (hm : p + q = Fintype.card ι) (x : Fin p → ι → R) (t : Set.powersetCard ι q) :
    (Matrix.of fun a b ↦
        Sum.elim x (fun j ↦ Pi.single (Set.powersetCard.ofFinEmbEquiv.symm t j) (1 : R)) a
          ((finSumFinEquiv.trans (Fintype.orderIsoFinOfCardEq ι hm.symm).toEquiv) b)).det =
      ((Set.powersetCard.sign (Set.powersetCard.compl hm t) : ℤ) : R) *
        plucker x (Set.powersetCard.compl hm t) := by
  let s : Set.powersetCard ι p := Set.powersetCard.compl hm t
  let f := Set.powersetCard.ofFinEmbEquiv.symm s
  let g := Set.powersetCard.ofFinEmbEquiv.symm t
  let e : Fin p ⊕ Fin q ≃ ι :=
    finSumFinEquiv.trans (Fintype.orderIsoFinOfCardEq ι hm.symm).toEquiv
  have hst : Disjoint s.val t.val := (Set.powersetCard.disjoint_iff_eq_compl hm).mpr rfl
  have hfg : ∀ i j, f i ≠ g j := fun i j h ↦
    Set.powersetCard.mem_compl.mp
      ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (f i)).mp ⟨i, rfl⟩)
      (h ▸ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t (g j)).mp ⟨j, rfl⟩)
  let σ : Fin p ⊕ Fin q ≃ ι := Equiv.ofBijective (Sum.elim f g)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨f.injective.sumElim g.injective hfg, by simp [hm]⟩)
  have huniv : (Set.powersetCard.disjUnion hst).val = Finset.univ :=
    Finset.eq_univ_of_card _ ((Set.powersetCard.disjUnion hst).prop.trans hm)
  have hord : ∀ k : Fin (p + q),
      (Set.powersetCard.disjUnion hst).val.orderEmbOfFin
          (Set.powersetCard.disjUnion hst).prop k =
        Fintype.orderIsoFinOfCardEq ι hm.symm k := fun k ↦ by
    have huniq := Finset.orderEmbOfFin_unique' (Set.powersetCard.disjUnion hst).prop
      (f := (Fintype.orderIsoFinOfCardEq ι hm.symm).toOrderEmbedding)
      (fun y ↦ by rw [huniv]; exact Finset.mem_univ _)
    exact (congrFun (congrArg DFunLike.coe huniq) k).symm
  let π : Equiv.Perm (Fin p ⊕ Fin q) :=
    finSumFinEquiv.symm.permCongr (Set.powersetCard.permOfDisjoint hst)
  have hσ_eq : ∀ z : Fin p ⊕ Fin q, σ z = e (π z) := fun z ↦ by
    have hu := Set.powersetCard.orderEmbOfFin_permOfDisjoint s t hst (finSumFinEquiv z)
    rw [hord, finSumFinEquiv.symm_apply_apply,
      ← Set.powersetCard.ofFinEmbEquiv_symm_apply s,
      ← Set.powersetCard.ofFinEmbEquiv_symm_apply t] at hu
    simpa [σ, e, π, f, g, Equiv.permCongr_apply] using hu.symm
  have hperm : e.trans σ.symm = π⁻¹ := by
    ext z; apply σ.injective
    change σ (σ.symm (e z)) = σ (π.symm z)
    rw [σ.apply_symm_apply, hσ_eq, π.apply_symm_apply]
  have hsign : Equiv.Perm.sign (e.trans σ.symm) = Set.powersetCard.sign s := by
    rw [hperm, Equiv.Perm.sign_inv, Equiv.Perm.sign_permCongr,
      ← Set.powersetCard.sign_eq_permOfDisjoint_sign hm s t hst]
  have hN : (Matrix.of fun a b ↦ Sum.elim x (fun j ↦ Pi.single (g j) (1 : R)) a (σ b)) =
      Matrix.fromBlocks (Matrix.of fun i j ↦ x i (f j))
        (Matrix.of fun i j ↦ x i (g j)) 0 1 := by
    ext (i | j) (i' | j')
    · simp [σ]
    · simp [σ]
    · simp [σ, (hfg i' j).symm]
    · simp [σ, Pi.single_apply, Matrix.one_apply, g.injective.eq_iff, eq_comm]
  have hsub : (Matrix.of fun a b ↦ Sum.elim x (fun j ↦ Pi.single (g j) (1 : R)) a (e b)) =
      (Matrix.of fun a b ↦ Sum.elim x (fun j ↦ Pi.single (g j) (1 : R)) a (σ b)).submatrix id
        (e.trans σ.symm) := by ext a b; simp
  change (Matrix.of fun a b ↦ Sum.elim x (fun j ↦ Pi.single (g j) (1 : R)) a (e b)).det =
    ((Set.powersetCard.sign s : ℤ) : R) * plucker x s
  rw [hsub, Matrix.det_permute', hsign, hN, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one, plucker_apply]

section FieldDuality

variable {K : Type*} [Field K] {ι : Type*} [LinearOrder ι] [Fintype ι] {p q : ℕ}

private theorem plucker_eq_det_mul_transpose_single_aux (y : Fin q → ι → K)
    (t : Set.powersetCard ι q) :
    plucker y t =
      (Matrix.of y *
        (Matrix.of fun j ↦
          Pi.single (Set.powersetCard.ofFinEmbEquiv.symm t j) (1 : K)).transpose).det := by
  rw [plucker_apply]
  congr 1; ext i j; simp [Matrix.mul_apply, Function.swap, Pi.single_apply]

/-- **Signed complementary Plücker duality**: for linearly independent families
`x : Fin p → ι → K` and `y : Fin q → ι → K` with `p + q = Fintype.card ι` and
`∀ i j, x i ⬝ᵥ y j = 0`, there exists `c ≠ 0` in `K` such that
`plucker y t = c * sign (compl hm t) * plucker x (compl hm t)` for every `t`. -/
theorem exists_plucker_eq_mul_sign_compl_plucker_compl (hm : p + q = Fintype.card ι)
    {x : Fin p → ι → K} {y : Fin q → ι → K} (hx : LinearIndependent K x)
    (hy : LinearIndependent K y) (hxy : ∀ i j, x i ⬝ᵥ y j = 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ t : Set.powersetCard ι q,
      plucker y t =
        c * ((Set.powersetCard.sign (Set.powersetCard.compl hm t) : ℤ) : K) *
          plucker x (Set.powersetCard.compl hm t) := by
  have hsurj : Function.Surjective (Matrix.of y).mulVec := hy.mulVec_surjective
  choose w hw using fun j ↦ hsurj (Pi.single j 1)
  have hker : LinearMap.ker (Matrix.of y).mulVecLin ≤ Submodule.span K (Set.range x) := by
    have hle : Submodule.span K (Set.range x) ≤ LinearMap.ker (Matrix.of y).mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩; ext j; simp [Matrix.mulVec, dotProduct_comm, hxy]
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).ge
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.of y).mulVecLin
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fintype_fun_eq_card] at h
    rw [finrank_span_eq_card hx, Fintype.card_fin]; omega
  let e : Fin p ⊕ Fin q ≃ ι :=
    finSumFinEquiv.trans (Fintype.orderIsoFinOfCardEq ι hm.symm).toEquiv
  let D : K := (Matrix.of fun a b ↦ Sum.elim x w a (e b)).det
  have hkey : ∀ t : Set.powersetCard ι q,
      plucker y t * D =
        ((Set.powersetCard.sign (Set.powersetCard.compl hm t) : ℤ) : K) *
          plucker x (Set.powersetCard.compl hm t) := fun t ↦ by
    rw [plucker_eq_det_mul_transpose_single_aux,
      ← TauCeti.Matrix.det_sumElim_eq_det_mul e hker hw,
      det_sumElim_single_eq_sign_compl_mul_plucker_compl hm x t]
  have hD : D ≠ 0 := by
    obtain ⟨s, hs⟩ : ∃ s, plucker x s ≠ 0 :=
      Function.ne_iff.mp ((plucker_ne_zero_iff x).mpr hx)
    have ht := hkey ((Set.powersetCard.compl hm).symm s)
    rw [Equiv.apply_symm_apply] at ht
    intro hD0
    rw [hD0, mul_zero, eq_comm, mul_eq_zero] at ht
    exact ht.elim
      (fun hsign ↦ ((Set.powersetCard.sign s).isUnit.map (Int.castRingHom K)).ne_zero hsign) hs
  refine ⟨D⁻¹, inv_ne_zero hD, fun t ↦ ?_⟩
  rw [(eq_mul_inv_iff_mul_eq₀ hD).mpr (hkey t)]
  ring

/-- Variant of `TauCeti.exists_plucker_eq_mul_sign_compl_plucker_compl` expressed with
`Set.powersetCard.sign t` by absorbing `(-1) ^ (p * q)` into `c' ≠ 0`. -/
theorem exists_plucker_eq_mul_sign_plucker_compl (hm : p + q = Fintype.card ι)
    {x : Fin p → ι → K} {y : Fin q → ι → K} (hx : LinearIndependent K x)
    (hy : LinearIndependent K y) (hxy : ∀ i j, x i ⬝ᵥ y j = 0) :
    ∃ c' : K, c' ≠ 0 ∧ ∀ t : Set.powersetCard ι q,
      plucker y t =
        c' * ((Set.powersetCard.sign t : ℤ) : K) *
          plucker x (Set.powersetCard.compl hm t) := by
  obtain ⟨c, hc, h⟩ := exists_plucker_eq_mul_sign_compl_plucker_compl hm hx hy hxy
  have hpm : (-1 : K) ^ (p * q) ≠ 0 := pow_ne_zero (p * q) (neg_ne_zero.mpr one_ne_zero)
  refine ⟨c * (-1 : K) ^ (p * q), mul_ne_zero hc hpm, fun t ↦ ?_⟩
  have hsign :
      ((Set.powersetCard.sign (Set.powersetCard.compl hm t) : ℤ) : K) =
        (-1 : K) ^ (p * q) * ((Set.powersetCard.sign t : ℤ) : K) := by
    simpa using congrArg (fun u : ℤˣ ↦ ((u : ℤ) : K)) (Set.powersetCard.sign_compl_eq hm t)
  rw [h t, hsign]
  ring

/-- Vanishing equivalence for complementary Plücker coordinates of linearly independent orthogonal
families over a field `K`. -/
theorem plucker_eq_zero_iff_plucker_compl_eq_zero (hm : p + q = Fintype.card ι)
    {x : Fin p → ι → K} {y : Fin q → ι → K} (hx : LinearIndependent K x)
    (hy : LinearIndependent K y) (hxy : ∀ i j, x i ⬝ᵥ y j = 0) (t : Set.powersetCard ι q) :
    plucker y t = 0 ↔ plucker x (Set.powersetCard.compl hm t) = 0 := by
  obtain ⟨c, hc, h⟩ := exists_plucker_eq_mul_sign_compl_plucker_compl hm hx hy hxy
  have hε : ((Set.powersetCard.sign (Set.powersetCard.compl hm t) : ℤ) : K) ≠ 0 :=
    ((Set.powersetCard.sign (Set.powersetCard.compl hm t)).isUnit.map (Int.castRingHom K)).ne_zero
  rw [h t, mul_eq_zero, or_iff_right (mul_ne_zero hc hε)]

/-- **Scalar-free cross-multiplied complementary Plücker identity** for linearly independent
orthogonal families `x` and `y` with `p + q = Fintype.card ι`. -/
theorem plucker_mul_sign_compl_plucker_compl_eq (hm : p + q = Fintype.card ι)
    {x : Fin p → ι → K} {y : Fin q → ι → K} (hx : LinearIndependent K x)
    (hy : LinearIndependent K y) (hxy : ∀ i j, x i ⬝ᵥ y j = 0)
    (t₁ t₂ : Set.powersetCard ι q) :
    plucker y t₁ * ((Set.powersetCard.sign (Set.powersetCard.compl hm t₂) : ℤ) : K) *
        plucker x (Set.powersetCard.compl hm t₂) =
      plucker y t₂ * ((Set.powersetCard.sign (Set.powersetCard.compl hm t₁) : ℤ) : K) *
        plucker x (Set.powersetCard.compl hm t₁) := by
  rcases exists_plucker_eq_mul_sign_compl_plucker_compl hm hx hy hxy with ⟨c, hpair⟩
  rw [hpair.2 t₁, hpair.2 t₂]
  ring

/-- **Projective complementary Plücker ratio identity** guarded by `plucker y t₂ ≠ 0`. -/
theorem plucker_div_plucker_eq_sign_compl_mul_div (hm : p + q = Fintype.card ι)
    {x : Fin p → ι → K} {y : Fin q → ι → K} (hx : LinearIndependent K x)
    (hy : LinearIndependent K y) (hxy : ∀ i j, x i ⬝ᵥ y j = 0)
    (t₁ : Set.powersetCard ι q) {t₂ : Set.powersetCard ι q} (ht₂ : plucker y t₂ ≠ 0) :
    plucker y t₁ / plucker y t₂ =
      ((Set.powersetCard.sign (Set.powersetCard.compl hm t₁) : ℤ) : K) *
        ((Set.powersetCard.sign (Set.powersetCard.compl hm t₂) : ℤ) : K) *
        (plucker x (Set.powersetCard.compl hm t₁) /
          plucker x (Set.powersetCard.compl hm t₂)) := by
  rcases exists_plucker_eq_mul_sign_compl_plucker_compl hm hx hy hxy with ⟨c, hpair⟩
  let ε₁ : K := ((Set.powersetCard.sign (Set.powersetCard.compl hm t₁) : ℤ) : K)
  let ε₂ : K := ((Set.powersetCard.sign (Set.powersetCard.compl hm t₂) : ℤ) : K)
  have hx₂ : plucker x (Set.powersetCard.compl hm t₂) ≠ 0 :=
    (not_congr (plucker_eq_zero_iff_plucker_compl_eq_zero hm hx hy hxy t₂)).mp ht₂
  have hsq : ε₂ * ε₂ = 1 := by
    rcases Int.units_eq_one_or (Set.powersetCard.sign (Set.powersetCard.compl hm t₂)) with u | u <;>
      simp [ε₂, u]
  rw [div_eq_iff ht₂, hpair.2 t₁, hpair.2 t₂]
  change c * ε₁ * plucker x (Set.powersetCard.compl hm t₁) =
    ε₁ * ε₂ * (plucker x (Set.powersetCard.compl hm t₁) /
      plucker x (Set.powersetCard.compl hm t₂)) *
      (c * ε₂ * plucker x (Set.powersetCard.compl hm t₂))
  calc
    c * ε₁ * plucker x (Set.powersetCard.compl hm t₁)
      = c * ε₁ * (ε₂ * ε₂) * (plucker x (Set.powersetCard.compl hm t₁) /
          plucker x (Set.powersetCard.compl hm t₂) *
          plucker x (Set.powersetCard.compl hm t₂)) := by
        rw [hsq, div_mul_cancel₀ _ hx₂, mul_one]
    _ = ε₁ * ε₂ * (plucker x (Set.powersetCard.compl hm t₁) /
          plucker x (Set.powersetCard.compl hm t₂)) *
          (c * ε₂ * plucker x (Set.powersetCard.compl hm t₂)) := by ring

/-- Projective complementary Plücker ratio identity guarded by
`plucker x (Set.powersetCard.compl hm t₂) ≠ 0`. -/
theorem plucker_div_plucker_eq_sign_compl_mul_div_of_compl_ne_zero (hm : p + q = Fintype.card ι)
    {x : Fin p → ι → K} {y : Fin q → ι → K} (hx : LinearIndependent K x)
    (hy : LinearIndependent K y) (hxy : ∀ i j, x i ⬝ᵥ y j = 0)
    (t₁ : Set.powersetCard ι q) {t₂ : Set.powersetCard ι q}
    (ht₂ : plucker x (Set.powersetCard.compl hm t₂) ≠ 0) :
    plucker y t₁ / plucker y t₂ =
      ((Set.powersetCard.sign (Set.powersetCard.compl hm t₁) : ℤ) : K) *
        ((Set.powersetCard.sign (Set.powersetCard.compl hm t₂) : ℤ) : K) *
        (plucker x (Set.powersetCard.compl hm t₁) /
          plucker x (Set.powersetCard.compl hm t₂)) :=
  plucker_div_plucker_eq_sign_compl_mul_div hm hx hy hxy t₁
    ((not_congr (plucker_eq_zero_iff_plucker_compl_eq_zero hm hx hy hxy t₂)).mpr ht₂)

end FieldDuality

end TauCeti

namespace Matrix

/-- Matrix form of signed complementary Plücker duality when `A * Bᵀ = 0`. -/
theorem exists_plucker_row_eq_mul_sign_compl_of_mul_transpose_eq_zero
    {K : Type*} [Field K] {ι : Type*} [LinearOrder ι] [Fintype ι] {p q : ℕ}
    (hm : p + q = Fintype.card ι) {A : Matrix (Fin p) ι K} {B : Matrix (Fin q) ι K}
    (hA : LinearIndependent K A.row) (hB : LinearIndependent K B.row) (hAB : A * Bᵀ = 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ t : Set.powersetCard ι q,
      TauCeti.plucker B.row t =
        c * ((Set.powersetCard.sign (Set.powersetCard.compl hm t) : ℤ) : K) *
          TauCeti.plucker A.row (Set.powersetCard.compl hm t) :=
  TauCeti.exists_plucker_eq_mul_sign_compl_plucker_compl hm hA hB fun i j ↦ by
    simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun hAB i) j

end Matrix

/-! ### 4. Dual Plücker polynomial equivalence and open torus invariance -/

namespace Module.Grassmannian

/-- The dual Plücker polynomial `R`-algebra equivalence
`MvPolynomial (Set.powersetCard ι q) R ≃ₐ[R] MvPolynomial (Set.powersetCard ι p) R` for
`p + q = Fintype.card ι`, sending `X t` to `sign (compl hm t) • X (compl hm t)`. -/
noncomputable def pluckerDualAlgEquiv (R : Type*) [CommRing R] {ι : Type*} [LinearOrder ι]
    [Fintype ι] {p q : ℕ} (hm : p + q = Fintype.card ι) :
    MvPolynomial (Set.powersetCard ι q) R ≃ₐ[R] MvPolynomial (Set.powersetCard ι p) R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun t : Set.powersetCard ι q ↦
      (Set.powersetCard.sign (Set.powersetCard.compl hm t) : ℤ) •
        MvPolynomial.X (Set.powersetCard.compl hm t))
    (MvPolynomial.aeval fun s : Set.powersetCard ι p ↦
      (Set.powersetCard.sign s : ℤ) • MvPolynomial.X ((Set.powersetCard.compl hm).symm s))
    (MvPolynomial.algHom_ext fun s ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_zsmul,
        Equiv.apply_symm_apply, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        one_smul])
    (MvPolynomial.algHom_ext fun t ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_zsmul,
        Equiv.symm_apply_apply, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        one_smul])

/-- Definitional equation for `Module.Grassmannian.pluckerDualAlgEquiv`. -/
theorem pluckerDualAlgEquiv_def (R : Type*) [CommRing R] {ι : Type*} [LinearOrder ι] [Fintype ι]
    {p q : ℕ} (hm : p + q = Fintype.card ι) (f : MvPolynomial (Set.powersetCard ι q) R) :
    pluckerDualAlgEquiv R hm f =
      MvPolynomial.aeval
        (fun t : Set.powersetCard ι q ↦
          (Set.powersetCard.sign (Set.powersetCard.compl hm t) : ℤ) •
            MvPolynomial.X (Set.powersetCard.compl hm t)) f := rfl

@[simp, grind =]
theorem pluckerDualAlgEquiv_X (R : Type*) [CommRing R] {ι : Type*} [LinearOrder ι] [Fintype ι]
    {p q : ℕ} (hm : p + q = Fintype.card ι) (t : Set.powersetCard ι q) :
    pluckerDualAlgEquiv R hm (MvPolynomial.X t) =
      (Set.powersetCard.sign (Set.powersetCard.compl hm t) : ℤ) •
        MvPolynomial.X (Set.powersetCard.compl hm t) :=
  MvPolynomial.aeval_X _ t

@[simp, grind =]
theorem pluckerDualAlgEquiv_symm_X (R : Type*) [CommRing R] {ι : Type*} [LinearOrder ι] [Fintype ι]
    {p q : ℕ} (hm : p + q = Fintype.card ι) (s : Set.powersetCard ι p) :
    (pluckerDualAlgEquiv R hm).symm (MvPolynomial.X s) =
      (Set.powersetCard.sign s : ℤ) • MvPolynomial.X ((Set.powersetCard.compl hm).symm s) :=
  MvPolynomial.aeval_X _ s

end Module.Grassmannian

/-- `Module.Grassmannian.pluckerDualAlgEquiv` preserves homogeneous degree `m`. -/
theorem MvPolynomial.IsHomogeneous.pluckerDualAlgEquiv {R : Type*} [CommRing R] {ι : Type*}
    [LinearOrder ι] [Fintype ι] {p q m : ℕ} (hm : p + q = Fintype.card ι)
    {f : MvPolynomial (Set.powersetCard ι q) R} (hf : f.IsHomogeneous m) :
    (Module.Grassmannian.pluckerDualAlgEquiv R hm f).IsHomogeneous m := by
  rw [Module.Grassmannian.pluckerDualAlgEquiv_def]
  refine (one_mul m) ▸ hf.aeval _ fun t ↦ ?_
  rcases Int.units_eq_one_or (Set.powersetCard.sign (Set.powersetCard.compl hm t)) with h | h
  · rw [h]; simpa using MvPolynomial.isHomogeneous_X R (Set.powersetCard.compl hm t)
  · rw [h]; simpa using (MvPolynomial.isHomogeneous_X R (Set.powersetCard.compl hm t)).neg

namespace Matrix

/-- **Homogeneous evaluation scaling under `pluckerDualAlgEquiv`**: if `A : Matrix (Fin p) ι R` and
`B : Matrix (Fin q) ι R` satisfy
`B.pluckerEval (X t) = c * sign (compl hm t) * A.pluckerEval (X (compl hm t))` for all `t`, then
`B.pluckerEval f = c ^ m * A.pluckerEval (pluckerDualAlgEquiv R hm f)` for homogeneous `f` of
degree `m`. -/
theorem pluckerEval_eq_pow_mul_pluckerDualAlgEquiv_of_isHomogeneous
    {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] [Fintype ι] {p q m : ℕ}
    (hm : p + q = Fintype.card ι) {A : Matrix (Fin p) ι R} {B : Matrix (Fin q) ι R} {c : R}
    (hAB : ∀ t : Set.powersetCard ι q,
      B.pluckerEval (MvPolynomial.X t) =
        c * ((Set.powersetCard.sign (Set.powersetCard.compl hm t) : ℤ) : R) *
          A.pluckerEval (MvPolynomial.X (Set.powersetCard.compl hm t)))
    {f : MvPolynomial (Set.powersetCard ι q) R} (hf : f.IsHomogeneous m) :
    B.pluckerEval f =
      c ^ m * A.pluckerEval (Module.Grassmannian.pluckerDualAlgEquiv R hm f) := by
  let g : Set.powersetCard ι q → R := fun t ↦
    ((Set.powersetCard.sign (Set.powersetCard.compl hm t) : ℤ) : R) *
      TauCeti.plucker A.row (Set.powersetCard.compl hm t)
  have hcomp : A.pluckerEval.comp (Module.Grassmannian.pluckerDualAlgEquiv R hm).toAlgHom =
      MvPolynomial.aeval g :=
    MvPolynomial.algHom_ext fun t ↦ by simp [g, zsmul_eq_mul]
  have hgen : ∀ t : Set.powersetCard ι q, TauCeti.plucker B.row t = c * g t := fun t ↦ by
    have ht := hAB t
    rw [pluckerEval_X, pluckerEval_X] at ht
    simpa [g, mul_assoc] using ht
  change B.pluckerEval f =
    c ^ m * (A.pluckerEval.comp (Module.Grassmannian.pluckerDualAlgEquiv R hm).toAlgHom) f
  rw [hcomp]
  change f ∈ MvPolynomial.homogeneousSubmodule (Set.powersetCard ι q) R m at hf
  rw [← MvPolynomial.weightedHomogeneousSubmodule_one] at hf
  induction hf using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add f₁ f₂ _ _ hf₁ hf₂ => rw [map_add, map_add, hf₁, hf₂, mul_add]
  | monomial d r hd =>
    have hdeg : (∑ t ∈ d.support, d t) = m := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hd
    simp only [pluckerEval_def, MvPolynomial.aeval_monomial, Algebra.algebraMap_self,
      RingHom.id_apply, hgen]
    rw [Finsupp.prod, Finsupp.prod]
    have hprod :
        (∏ t ∈ d.support, (c * g t) ^ d t) = c ^ m * ∏ t ∈ d.support, g t ^ d t := by
      rw [← hdeg, ← Finset.prod_pow_eq_pow_sum d.support d c, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ mul_pow _ _ _
    rw [hprod]
    ring

/-- **Matrix open-torus Plücker duality**: over a field `K`, if `A : Matrix (Fin p) ι K` and
`B : Matrix (Fin q) ι K` have linearly independent rows and `A * Bᵀ = 0` with
`p + q = Fintype.card ι`, then `B.InOpenTorusPlucker ↔ A.InOpenTorusPlucker`. -/
theorem inOpenTorusPlucker_iff_of_mul_transpose_eq_zero
    {K : Type*} [Field K] {ι : Type*} [LinearOrder ι] [Fintype ι] {p q : ℕ}
    (hm : p + q = Fintype.card ι) {A : Matrix (Fin p) ι K} {B : Matrix (Fin q) ι K}
    (hA : LinearIndependent K A.row) (hB : LinearIndependent K B.row) (hAB : A * Bᵀ = 0) :
    B.InOpenTorusPlucker ↔ A.InOpenTorusPlucker := by
  have horth : ∀ i j, A.row i ⬝ᵥ B.row j = 0 := fun i j ↦ by
    simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun hAB i) j
  have hne : ∀ t : Set.powersetCard ι q,
      TauCeti.plucker B.row t ≠ 0 ↔
        TauCeti.plucker A.row (Set.powersetCard.compl hm t) ≠ 0 :=
    fun t ↦ not_congr (TauCeti.plucker_eq_zero_iff_plucker_compl_eq_zero hm hA hB horth t)
  rw [inOpenTorusPlucker_iff_forall_ne_zero, inOpenTorusPlucker_iff_forall_ne_zero]
  refine ⟨fun hBt s ↦ ?_, fun hAt t ↦ (hne t).mpr (hAt (Set.powersetCard.compl hm t))⟩
  have ht := (hne ((Set.powersetCard.compl hm).symm s)).mp
    (hBt ((Set.powersetCard.compl hm).symm s))
  rwa [Equiv.apply_symm_apply] at ht

end Matrix

namespace Grassmannian

section OpenTorusDuality

variable {K : Type*} [Field K]

private theorem inOpenTorus_iff_inOpenTorusPlucker {d n : ℕ} {G : Grassmannian K d (Fin n → K)}
    {A : Matrix (Fin d) (Fin n) K} (hA : LinearIndependent K A.row)
    (hspan : Submodule.span K (Set.range A.row) = G.submodule) :
    G.InOpenTorus ↔ A.InOpenTorusPlucker := by
  rw [inOpenTorus_iff_forall_matrix, Matrix.inOpenTorusPlucker_iff_forall_ne_zero]
  refine ⟨fun hall ↦ hall A hA hspan, fun hAt A' hA' hspan' I ↦ ?_⟩
  obtain ⟨g, rfl⟩ :=
    Matrix.exists_generalLinearGroup_mul_eq_of_rowSpan_eq hA' (hspan'.trans hspan.symm)
  exact ((Matrix.inOpenTorusPlucker_mul_iff (g : Matrix (Fin d) (Fin d) K)
    (Matrix.GeneralLinearGroup.det g).isUnit A).mpr
    (Matrix.inOpenTorusPlucker_iff_forall_ne_zero.mpr hAt) I).ne_zero

/-- **Open-torus Grassmannian duality**: for `p + q = Fintype.card (Fin n)`,
`G.dotOrthogonal hm` belongs to `Grassmannian.InOpenTorus` if and only if `G` does. -/
@[grind =]
theorem inOpenTorus_dotOrthogonal_iff {p q n : ℕ} (hm : p + q = Fintype.card (Fin n))
    (G : Grassmannian K p (Fin n → K)) : (G.dotOrthogonal hm).InOpenTorus ↔ G.InOpenTorus := by
  obtain ⟨A, hA, hspanA⟩ := G.exists_matrix_rowSpan_eq
  obtain ⟨B, hB, hspanB⟩ := (G.dotOrthogonal hm).exists_matrix_rowSpan_eq
  rw [inOpenTorus_iff_inOpenTorusPlucker hB hspanB, inOpenTorus_iff_inOpenTorusPlucker hA hspanA]
  exact Matrix.inOpenTorusPlucker_iff_of_mul_transpose_eq_zero hm hA hB
    ((G.rowSpan_eq_dotOrthogonal_iff_mul_transpose_eq_zero hm hspanA hB).mp hspanB)

/-- Specialization of `Grassmannian.inOpenTorus_dotOrthogonal_iff` to `dotOrthogonalSub hp`. -/
@[grind =]
theorem inOpenTorus_dotOrthogonalSub_iff {p n : ℕ} (hp : p ≤ n)
    (G : Grassmannian K p (Fin n → K)) : (G.dotOrthogonalSub hp).InOpenTorus ↔ G.InOpenTorus :=
  inOpenTorus_dotOrthogonal_iff ((Nat.add_sub_of_le hp).trans (Fintype.card_fin n).symm) G

end OpenTorusDuality
end Grassmannian

/-! ### 5. Rational Vandermonde witness and sign-sharpness on $\mathrm{Gr}(2, 5)$ -/

namespace Matrix

/-- Explicit `3 × 5` rational second-difference matrix annihilating
`Matrix.vandermondePowerMatrix ℚ 2 5` and spanning its orthogonal complement in `Fin 5 → ℚ`. -/
def vandermondeDual25 : Matrix (Fin 3) (Fin 5) ℚ :=
  Matrix.of fun
    | 0, 0 => 1 | 0, 1 => -2 | 0, 2 => 1 | 0, 3 => 0 | 0, 4 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => -2 | 1, 3 => 1 | 1, 4 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => -2 | 2, 4 => 1

/-- Definitional unfolding of `Matrix.vandermondeDual25`. -/
theorem vandermondeDual25_def : vandermondeDual25 = Matrix.of fun
    | 0, 0 => (1 : ℚ) | 0, 1 => -2 | 0, 2 => 1 | 0, 3 => 0 | 0, 4 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => -2 | 1, 3 => 1 | 1, 4 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => -2 | 2, 4 => 1 := rfl

/-- `Matrix.vandermondePowerMatrix ℚ 2 5 * Matrix.vandermondeDual25ᵀ = 0`. -/
theorem vandermondePowerMatrix_mul_vandermondeDual25_transpose :
    vandermondePowerMatrix ℚ 2 5 * vandermondeDual25ᵀ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, vandermondeDual25, Function.swap] <;> norm_num

/-- The `{2, 3, 4}` maximal Plücker minor of `Matrix.vandermondeDual25` equals `1`. -/
theorem pluckerMinor_vandermondeDual25_234 : vandermondeDual25.pluckerMinor ![2, 3, 4] = 1 := by
  rw [pluckerMinor_def, det_fin_three]; simp [vandermondeDual25]

/-- The rows of `Matrix.vandermondeDual25` are `ℚ`-linearly independent. -/
theorem linearIndependent_rows_vandermondeDual25 : LinearIndependent ℚ vandermondeDual25.row :=
  (show vandermondeDual25.InPluckerChart ![2, 3, 4] by
    rw [inPluckerChart_iff, pluckerMinor_vandermondeDual25_234]; exact isUnit_one
  ).linearIndependent_rows

/-- `Matrix.vandermondeDual25` belongs to `Matrix.InOpenTorusPlucker`. -/
theorem inOpenTorusPlucker_vandermondeDual25 : vandermondeDual25.InOpenTorusPlucker := by
  have hV_torus : (vandermondePowerMatrix ℚ 2 5).InOpenTorusPlucker :=
    inOpenTorusPlucker_vandermondePowerMatrix 2 5
  let I₀ := Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb (by decide : 2 ≤ 5))
  have hV_lin : LinearIndependent ℚ (vandermondePowerMatrix ℚ 2 5).row :=
    (hV_torus.inPluckerChart I₀).linearIndependent_rows
  exact (inOpenTorusPlucker_iff_of_mul_transpose_eq_zero
    (by decide : 2 + 3 = Fintype.card (Fin 5)) hV_lin linearIndependent_rows_vandermondeDual25
    vandermondePowerMatrix_mul_vandermondeDual25_transpose).mpr hV_torus

end Matrix

namespace Grassmannian

/-- The row span of `Matrix.vandermondePowerMatrix ℚ 2 5` is a `2`-dimensional Grassmannian
subspace of `Fin 5 → ℚ`. -/
theorem isGrassmannianSubspace_vandermonde25 :
    (Submodule.span ℚ (Set.range (Matrix.vandermondePowerMatrix ℚ 2 5).row)).IsGrassmannianSubspace
      2 := by
  let I₀ := Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb (by decide : 2 ≤ 5))
  have htorus := Matrix.inOpenTorusPlucker_vandermondePowerMatrix (K := ℚ) 2 5
  have hlin : LinearIndependent ℚ (Matrix.vandermondePowerMatrix ℚ 2 5).row :=
    (htorus.inPluckerChart I₀).linearIndependent_rows
  rw [Submodule.isGrassmannianSubspace_iff]
  exact ⟨inferInstance, (finrank_span_eq_card hlin).trans (Fintype.card_fin 2)⟩

/-- Explicit rational Vandermonde `2`-plane in `Grassmannian ℚ 2 (Fin 5 → ℚ)` with nodes
`(0, 1, 2, 3, 4)`. -/
def vandermonde25 : Grassmannian ℚ 2 (Fin 5 → ℚ) :=
  ⟨Submodule.span ℚ (Set.range (Matrix.vandermondePowerMatrix ℚ 2 5).row),
    isGrassmannianSubspace_vandermonde25⟩

/-- Definitional unfolding of `Grassmannian.vandermonde25`. -/
theorem vandermonde25_def :
    vandermonde25 =
      ⟨Submodule.span ℚ (Set.range (Matrix.vandermondePowerMatrix ℚ 2 5).row),
        isGrassmannianSubspace_vandermonde25⟩ := rfl

@[simp, grind =]
theorem submodule_vandermonde25 :
    vandermonde25.submodule =
      Submodule.span ℚ (Set.range (Matrix.vandermondePowerMatrix ℚ 2 5).row) := rfl

/-- `Grassmannian.vandermonde25` belongs to the open torus Grassmannian `Gr₀(2, 5)` over `ℚ`. -/
theorem inOpenTorus_vandermonde25 : vandermonde25.InOpenTorus :=
  ⟨Matrix.vandermondePowerMatrix ℚ 2 5, rfl,
    Matrix.inOpenTorusPlucker_vandermondePowerMatrix 2 5⟩

/-- `vandermonde25.dotOrthogonalSub (by decide)` belongs to `Gr₀(3, 5)` over `ℚ`. -/
theorem inOpenTorus_dotOrthogonalSub_vandermonde25 :
    (vandermonde25.dotOrthogonalSub (by decide : 2 ≤ 5)).InOpenTorus :=
  (inOpenTorus_dotOrthogonalSub_iff (by decide : 2 ≤ 5) vandermonde25).mpr
    inOpenTorus_vandermonde25

/-- The rows of `Matrix.vandermondeDual25` span `vandermonde25.dotOrthogonalSub (by decide)`. -/
theorem rowSpan_vandermondeDual25_eq_dotOrthogonalSub_vandermonde25 :
    Submodule.span ℚ (Set.range Matrix.vandermondeDual25.row) =
      (vandermonde25.dotOrthogonalSub (by decide : 2 ≤ 5)).submodule :=
  (vandermonde25.rowSpan_eq_dotOrthogonal_iff_mul_transpose_eq_zero
    (by decide : 2 + 3 = Fintype.card (Fin 5)) rfl
    Matrix.linearIndependent_rows_vandermondeDual25).mpr
    Matrix.vandermondePowerMatrix_mul_vandermondeDual25_transpose

end Grassmannian

namespace Matrix

section Gr25SignSharpness

private def emb234 : Fin 3 ↪o Fin 5 :=
  OrderEmbedding.ofStrictMono ![2, 3, 4] (Fin.strictMono_iff_lt_succ.mpr fun m ↦ by
    fin_cases m <;> decide)

private def emb134 : Fin 3 ↪o Fin 5 :=
  OrderEmbedding.ofStrictMono ![1, 3, 4] (Fin.strictMono_iff_lt_succ.mpr fun m ↦ by
    fin_cases m <;> decide)

private def emb01 : Fin 2 ↪o Fin 5 :=
  OrderEmbedding.ofStrictMono ![0, 1] (Fin.strictMono_iff_lt_succ.mpr fun m ↦ by
    fin_cases m; decide)

private def emb02 : Fin 2 ↪o Fin 5 :=
  OrderEmbedding.ofStrictMono ![0, 2] (Fin.strictMono_iff_lt_succ.mpr fun m ↦ by
    fin_cases m; decide)

private theorem eval_pair_234 :
    TauCeti.plucker vandermondeDual25.row (Set.powersetCard.ofFinEmbEquiv emb234) = 1 ∧
      Set.powersetCard.compl (by decide : 2 + 3 = Fintype.card (Fin 5))
        (Set.powersetCard.ofFinEmbEquiv emb234) = Set.powersetCard.ofFinEmbEquiv emb01 ∧
      TauCeti.plucker (vandermondePowerMatrix ℚ 2 5).row
        (Set.powersetCard.ofFinEmbEquiv emb01) = 1 := by
  refine ⟨?_, Subtype.ext (by decide), ?_⟩
  · rw [← pluckerMinor_ofFinEmbEquiv_symm, Equiv.symm_apply_apply]
    exact pluckerMinor_vandermondeDual25_234
  · rw [← pluckerMinor_ofFinEmbEquiv_symm, Equiv.symm_apply_apply, pluckerMinor_def, det_fin_two]
    simp [emb01]

private theorem eval_pair_134 :
    TauCeti.plucker vandermondeDual25.row (Set.powersetCard.ofFinEmbEquiv emb134) = -2 ∧
      Set.powersetCard.compl (by decide : 2 + 3 = Fintype.card (Fin 5))
        (Set.powersetCard.ofFinEmbEquiv emb134) = Set.powersetCard.ofFinEmbEquiv emb02 ∧
      TauCeti.plucker (vandermondePowerMatrix ℚ 2 5).row
        (Set.powersetCard.ofFinEmbEquiv emb02) = 2 := by
  refine ⟨?_, Subtype.ext (by decide), ?_⟩
  · rw [← pluckerMinor_ofFinEmbEquiv_symm, Equiv.symm_apply_apply, pluckerMinor_def, det_fin_three]
    simp [emb134, vandermondeDual25]
  · rw [← pluckerMinor_ofFinEmbEquiv_symm, Equiv.symm_apply_apply, pluckerMinor_def, det_fin_two]
    simp [emb02]

/-- **Sharpness of the unshuffle sign (failure of constant-sign Plücker duality)**: on
`(vandermondePowerMatrix ℚ 2 5, vandermondeDual25)` in `Gr₀(2, 5) × Gr₀(3, 5)`, no nonzero `c : ℚ`
satisfies unsigned complementary Plücker proportionality across all `3`-subsets of `Fin 5`. -/
theorem not_exists_plucker_vandermondeDual25_eq_mul_plucker_compl :
    ¬ ∃ c : ℚ, c ≠ 0 ∧ ∀ t : Set.powersetCard (Fin 5) 3,
      TauCeti.plucker vandermondeDual25.row t =
        c * TauCeti.plucker (vandermondePowerMatrix ℚ 2 5).row
          (Set.powersetCard.compl (by decide : 2 + 3 = Fintype.card (Fin 5)) t) := by
  rintro ⟨c, hpair⟩
  have h1 := hpair.2 (Set.powersetCard.ofFinEmbEquiv emb234)
  have h2 := hpair.2 (Set.powersetCard.ofFinEmbEquiv emb134)
  rw [eval_pair_234.1, eval_pair_234.2.1, eval_pair_234.2.2] at h1
  rw [eval_pair_134.1, eval_pair_134.2.1, eval_pair_134.2.2] at h2
  linarith

/-- **Sharpness of the unshuffle sign (failure of naive intersection-cardinality sign)**: on
`(vandermondePowerMatrix ℚ 2 5, vandermondeDual25)`, replacing `sign (compl _ t)` by
`(-1) ^ ((compl _ t ∩ {0, 1, 2}).card)` fails because both `{0, 1}` and `{0, 2}` meet `{0, 1, 2}`
in `2` elements while `sign {0, 1} = 1 ≠ -1 = sign {0, 2}`. -/
theorem not_exists_plucker_vandermondeDual25_eq_inter_sign_mul_plucker_compl :
    ¬ ∃ c : ℚ, c ≠ 0 ∧ ∀ t : Set.powersetCard (Fin 5) 3,
      TauCeti.plucker vandermondeDual25.row t =
        c * (-1 : ℚ) ^
            (((Set.powersetCard.compl (by decide : 2 + 3 = Fintype.card (Fin 5)) t :
              Finset (Fin 5)) ∩ {0, 1, 2}).card) *
          TauCeti.plucker (vandermondePowerMatrix ℚ 2 5).row
            (Set.powersetCard.compl (by decide : 2 + 3 = Fintype.card (Fin 5)) t) := by
  rintro ⟨c, hpair⟩
  have h1 := hpair.2 (Set.powersetCard.ofFinEmbEquiv emb234)
  have h2 := hpair.2 (Set.powersetCard.ofFinEmbEquiv emb134)
  have hcard1 :
      (((Set.powersetCard.ofFinEmbEquiv emb01 : Set.powersetCard (Fin 5) 2) :
        Finset (Fin 5)) ∩ {0, 1, 2}).card = 2 := by decide
  have hcard2 :
      (((Set.powersetCard.ofFinEmbEquiv emb02 : Set.powersetCard (Fin 5) 2) :
        Finset (Fin 5)) ∩ {0, 1, 2}).card = 2 := by decide
  rw [eval_pair_234.1, eval_pair_234.2.1, hcard1, eval_pair_234.2.2] at h1
  rw [eval_pair_134.1, eval_pair_134.2.1, hcard2, eval_pair_134.2.2] at h2
  linarith

end Gr25SignSharpness

end Matrix

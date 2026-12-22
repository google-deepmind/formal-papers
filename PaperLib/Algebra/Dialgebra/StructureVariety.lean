module

public import PaperLib.Algebra.Dialgebra.HomDialgebra
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.NoetherianSpace
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Affine Varieties of Hom-Dialgebra Structure Constants and Base-Change Orbits

This module formalizes the affine algebraic sets of rank-$n$ Hom-associative dialgebras,
multiplicative Hom-associative dialgebras, and Loday associative dialgebras on `Fin n → R`, their
defining polynomial ideals, Zariski topology and Noetherianness over fields, the $\mathrm{GL}_n(R)$
base-change action, stabilizer-automorphism group isomorphisms, and orbit-isomorphism bijections.

## Main declarations

- `HomDialgebra.bilinearOfStructConsts`, `HomDialgebra.bilinearEquivStructConsts`: $R$-linear
  equivalence between bilinear maps on `Fin n → R` and `Fin n → Fin n → Fin n → R`.
- `HomDialgebra.LawSpace`, `HomDialgebra.homDialgebraLocus`,
  `HomDialgebra.multHomDialgebraLocus`, `Dialgebra.dialgebraLocus`, `HomDialgebra.ofLawSpace`,
  `HomDialgebra.toLawSpace`, `Dialgebra.ofDialgebraLocus`: parameter space, loci, and realizations.
- `HomDialgebra.mem_homDialgebraLocus_iff_poly`,
  `HomDialgebra.mem_multHomDialgebraLocus_iff_poly`, `Dialgebra.mem_dialgebraLocus_iff_poly`:
  characterizations by cubic Hom-diassociativity and multiplicativity polynomial equations.
- `HomDialgebra.LawVar`, `HomDialgebra.evalLaw`, `HomDialgebra.homDialgebraIdeal`,
  `HomDialgebra.multHomDialgebraIdeal`, `HomDialgebra.homDialgebraLocus_eq_zeroLocus`,
  `HomDialgebra.multHomDialgebraLocus_eq_zeroLocus`, `HomDialgebra.zariskiTopology`,
  `HomDialgebra.noetherianSpace_zariskiTopology`: defining ideals, Zariski closedness, and
  Noetherianness via Hilbert's basis theorem.
- `HomDialgebra.actStructConsts`, `HomDialgebra.actLaw`, `HomDialgebra.mulActionLawSpace`,
  `HomDialgebra.glLinearEquiv`, `HomDialgebra.actLawLinearEquiv`, `HomDialgebra.actLawHomeomorph`,
  `HomDialgebra.stabilizerMulEquivAut`, `HomDialgebra.actLaw_orbit_iff_nonempty_equiv`,
  `HomDialgebra.orbitQuotientEquivIsoQuotient`, `HomDialgebra.multOrbitQuotientEquivIsoQuotient`,
  `Dialgebra.orbitQuotientEquivIsoQuotient`,
  `HomDialgebra.exists_mem_homDialgebraLocus_nonempty_equiv_of_finrank_eq`: $\mathrm{GL}_n$-action,
  Zariski homeomorphisms, stabilizer equivalence, orbit bijections, and rank-$n$ classification.
- `Dialgebra.isoSetoid_rel_iff_nonempty_dialgebraEquiv`,
  `Dialgebra.exists_mem_dialgebraLocus_nonempty_dialgebraEquiv_of_linearEquiv`,
  `Dialgebra.exists_mem_dialgebraLocus_nonempty_dialgebraEquiv_of_finrank_eq`: canonical
  `(DiassociativeRing, DialgebraModule, DialgebraEquiv)` bridges for `Dialgebra.dialgebraLocus`.
- `HomDialgebra.projLaw`, `HomDialgebra.projLawCarrierEquiv`, `HomDialgebra.nonMultNilLaw`,
  `HomDialgebra.swapLaw`: `[Nontrivial R]` positive and negative witnesses on `LawSpace R 2`,
  identifying `projLaw` with the canonical `DiassocWitness R`.

## References

* Ahmed Zahari, *Classification, $\alpha^k$-Derivations and Centroids of $4$-dimensional Complex
  Hom-associative Dialgebras*, arXiv:2305.04041 (2023) (source licensed under CC BY 4.0).
-/

public section

open Topology

/-! ### 1. Structure constants, bilinear realization, and algebraic loci -/

namespace HomDialgebra
section StructConsts
variable {R : Type*} [CommRing R] {n : ℕ}

/-- $R$-bilinear product on `Fin n → R` determined by structure constants `γ`. -/
def bilinearOfStructConsts (n : ℕ) (γ : Fin n → Fin n → Fin n → R) :
    (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) :=
  LinearMap.mk₂ R (fun x y k ↦ ∑ i, ∑ j, x i * y j * γ i j k)
    (fun _ _ _ ↦ funext fun _ ↦ by simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (fun _ _ _ ↦ funext fun _ ↦ by simp_rw [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_; ring)

theorem bilinearOfStructConsts_def (n : ℕ) (γ : Fin n → Fin n → Fin n → R) (x y : Fin n → R) :
    bilinearOfStructConsts n γ x y = fun k ↦ ∑ i, ∑ j, x i * y j * γ i j k := by rfl

@[simp, grind =] theorem bilinearOfStructConsts_apply (n : ℕ)
    (γ : Fin n → Fin n → Fin n → R) (x y : Fin n → R) (k : Fin n) :
    bilinearOfStructConsts n γ x y k = ∑ i, ∑ j, x i * y j * γ i j k := by rfl

/-- Evaluating `bilinearOfStructConsts n γ` on standard basis vectors recovers `γ i j`. -/
@[simp, grind =] theorem bilinearOfStructConsts_single_single
    (γ : Fin n → Fin n → Fin n → R) (i j : Fin n) :
    bilinearOfStructConsts n γ (Pi.single i 1) (Pi.single j 1) = γ i j := by
  ext k; rw [bilinearOfStructConsts_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro q _ hq; simp [Pi.single_eq_of_ne hq]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro p _ hp; exact Finset.sum_eq_zero fun q _ ↦ by simp [Pi.single_eq_of_ne hp]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Coordinate evaluation of `bilinearOfStructConsts n γ` on standard basis vectors. -/
theorem bilinearOfStructConsts_single_single_apply
    (γ : Fin n → Fin n → Fin n → R) (i j k : Fin n) :
    bilinearOfStructConsts n γ (Pi.single i 1) (Pi.single j 1) k = γ i j k :=
  congrFun (bilinearOfStructConsts_single_single γ i j) k

/-- Two $R$-bilinear maps on `Fin n → R` agree iff they agree on all standard basis pairs. -/
theorem bilinear_fin_ext {B₁ B₂ : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)}
    (h : ∀ i j : Fin n, B₁ (Pi.single i 1) (Pi.single j 1) =
      B₂ (Pi.single i 1) (Pi.single j 1)) : B₁ = B₂ := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : R) := by ext k; simp [Pi.single_apply]
  have hy : y = ∑ j : Fin n, y j • Pi.single j (1 : R) := by ext k; simp [Pi.single_apply]
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h]

variable (R) in
/-- $R$-linear equivalence between bilinear maps on `Fin n → R` and `Fin n → Fin n → Fin n → R`. -/
def bilinearEquivStructConsts (n : ℕ) :
    ((Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)) ≃ₗ[R] (Fin n → Fin n → Fin n → R) where
  toFun B i j k := B (Pi.single i 1) (Pi.single j 1) k
  invFun := bilinearOfStructConsts n
  left_inv _ := bilinear_fin_ext fun i j ↦ funext fun k ↦
    bilinearOfStructConsts_single_single_apply _ i j k
  right_inv γ := funext fun i ↦ funext fun j ↦ funext fun k ↦
    bilinearOfStructConsts_single_single_apply γ i j k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem bilinearEquivStructConsts_apply
    (B : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)) (i j k : Fin n) :
    bilinearEquivStructConsts R n B i j k = B (Pi.single i 1) (Pi.single j 1) k := by rfl

@[simp, grind =] theorem bilinearEquivStructConsts_symm_apply (γ : Fin n → Fin n → Fin n → R) :
    (bilinearEquivStructConsts R n).symm γ = bilinearOfStructConsts n γ := by rfl

/-- Parameter space $R^{n^3} \times R^{n^3} \times \mathrm{M}_n(R)$ of rank-$n$ Hom-dialgebra
structure-constant triples $(\gamma, \delta, a)$ over $R$. -/
abbrev LawSpace (R : Type*) (n : ℕ) :=
  (Fin n → Fin n → Fin n → R) × (Fin n → Fin n → Fin n → R) × Matrix (Fin n) (Fin n) R

variable (R) in
/-- The Hom-associative dialgebra locus $\mathcal{H}d_n(R) \subseteq \mathrm{LawSpace}\,R\,n$. -/
@[expose] def homDialgebraLocus (n : ℕ) : Set (LawSpace R n) :=
  {c | IsHomDialgebra (bilinearOfStructConsts n c.1) (bilinearOfStructConsts n c.2.1)
    (Matrix.toLin' c.2.2)}

theorem homDialgebraLocus_def (n : ℕ) :
    homDialgebraLocus R n = {c | IsHomDialgebra (bilinearOfStructConsts n c.1)
      (bilinearOfStructConsts n c.2.1) (Matrix.toLin' c.2.2)} := rfl

@[simp, grind =] lemma mem_homDialgebraLocus_iff {c : LawSpace R n} :
    c ∈ homDialgebraLocus R n ↔ IsHomDialgebra (bilinearOfStructConsts n c.1)
      (bilinearOfStructConsts n c.2.1) (Matrix.toLin' c.2.2) := Iff.rfl

/-- The zero structure-constant triple belongs to `homDialgebraLocus R n`. -/
theorem zero_mem_homDialgebraLocus (n : ℕ) : (0 : LawSpace R n) ∈ homDialgebraLocus R n := by
  have h0 : bilinearOfStructConsts n (0 : Fin n → Fin n → Fin n → R) = 0 :=
    LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
  change IsHomDialgebra (bilinearOfStructConsts n 0) (bilinearOfStructConsts n 0)
    (Matrix.toLin' (0 : Matrix (Fin n) (Fin n) R))
  rw [h0, map_zero]; exact isHomDialgebra_zero

/-- Constructs $\mathcal{D}(\gamma, \delta, a)$ on `Fin n → R` from $c \in \mathcal{H}d_n(R)$. -/
@[expose] def ofLawSpace (c : LawSpace R n) (hc : c ∈ homDialgebraLocus R n) :
    HomDialgebra R (Fin n → R) :=
  ⟨bilinearOfStructConsts n c.1, bilinearOfStructConsts n c.2.1, Matrix.toLin' c.2.2,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

@[simp, grind =] theorem ofLawSpace_leftMul (c : LawSpace R n) (hc : c ∈ homDialgebraLocus R n) :
    (ofLawSpace c hc).leftMul = bilinearOfStructConsts n c.1 := rfl

@[simp, grind =] theorem ofLawSpace_rightMul (c : LawSpace R n) (hc : c ∈ homDialgebraLocus R n) :
    (ofLawSpace c hc).rightMul = bilinearOfStructConsts n c.2.1 := rfl

@[simp, grind =] theorem ofLawSpace_homMap (c : LawSpace R n) (hc : c ∈ homDialgebraLocus R n) :
    (ofLawSpace c hc).homMap = Matrix.toLin' c.2.2 := rfl

/-- Extracts the structure-constant triple of `H : HomDialgebra R (Fin n → R)`. -/
@[expose] def toLawSpace (H : HomDialgebra R (Fin n → R)) : LawSpace R n :=
  (bilinearEquivStructConsts R n H.leftMul, bilinearEquivStructConsts R n H.rightMul,
    LinearMap.toMatrix' H.homMap)

theorem toLawSpace_def (H : HomDialgebra R (Fin n → R)) :
    H.toLawSpace = (bilinearEquivStructConsts R n H.leftMul,
      bilinearEquivStructConsts R n H.rightMul, LinearMap.toMatrix' H.homMap) := rfl

@[simp, grind =] theorem toLawSpace_fst (H : HomDialgebra R (Fin n → R)) :
    H.toLawSpace.1 = bilinearEquivStructConsts R n H.leftMul := rfl

@[simp, grind =] theorem toLawSpace_snd_fst (H : HomDialgebra R (Fin n → R)) :
    H.toLawSpace.2.1 = bilinearEquivStructConsts R n H.rightMul := rfl

@[simp, grind =] theorem toLawSpace_snd_snd (H : HomDialgebra R (Fin n → R)) :
    H.toLawSpace.2.2 = LinearMap.toMatrix' H.homMap := rfl

/-- For every `H : HomDialgebra R (Fin n → R)`, `H.toLawSpace` lies in `homDialgebraLocus R n`. -/
theorem toLawSpace_mem_homDialgebraLocus (H : HomDialgebra R (Fin n → R)) :
    H.toLawSpace ∈ homDialgebraLocus R n := by
  rw [mem_homDialgebraLocus_iff, toLawSpace_fst, toLawSpace_snd_fst, toLawSpace_snd_snd,
    ← bilinearEquivStructConsts_symm_apply, LinearEquiv.symm_apply_apply,
    ← bilinearEquivStructConsts_symm_apply, LinearEquiv.symm_apply_apply]
  rw [show Matrix.toLin' (LinearMap.toMatrix' H.homMap) = H.homMap from
    LinearMap.mulVecLin_toMatrix' H.homMap]
  exact H.isHomDialgebra

@[simp, grind =] theorem ofLawSpace_toLawSpace (H : HomDialgebra R (Fin n → R)) :
    ofLawSpace H.toLawSpace H.toLawSpace_mem_homDialgebraLocus = H :=
  HomDialgebra.ext ((bilinearEquivStructConsts R n).symm_apply_apply H.leftMul)
    ((bilinearEquivStructConsts R n).symm_apply_apply H.rightMul)
    (LinearMap.mulVecLin_toMatrix' H.homMap)

@[simp, grind =] theorem toLawSpace_ofLawSpace (c : LawSpace R n)
    (hc : c ∈ homDialgebraLocus R n) : (ofLawSpace c hc).toLawSpace = c :=
  Prod.ext ((bilinearEquivStructConsts R n).apply_symm_apply c.1)
    (Prod.ext ((bilinearEquivStructConsts R n).apply_symm_apply c.2.1)
      (Matrix.toMatrix'_mulVecLin c.2.2))

variable (R) in
/-- Canonical bijection between `HomDialgebra R (Fin n → R)` and `homDialgebraLocus R n`. -/
def equivHomDialgebraLocus (n : ℕ) : HomDialgebra R (Fin n → R) ≃ homDialgebraLocus R n :=
  ⟨fun H ↦ ⟨H.toLawSpace, H.toLawSpace_mem_homDialgebraLocus⟩, fun c ↦ ofLawSpace c.val c.property,
    ofLawSpace_toLawSpace, fun c ↦ Subtype.ext (toLawSpace_ofLawSpace c.val c.property)⟩

@[simp, grind =] theorem equivHomDialgebraLocus_apply_coe (H : HomDialgebra R (Fin n → R)) :
    (equivHomDialgebraLocus R n H : LawSpace R n) = H.toLawSpace := by rfl

@[simp, grind =] theorem equivHomDialgebraLocus_symm_apply (c : homDialgebraLocus R n) :
    (equivHomDialgebraLocus R n).symm c = ofLawSpace c.val c.property := by rfl

variable (R) in
/-- The multiplicative Hom-associative dialgebra locus
$\mathcal{MH}d_n(R) \subseteq \mathrm{LawSpace}\,R\,n$. -/
@[expose] def multHomDialgebraLocus (n : ℕ) : Set (LawSpace R n) :=
  {c | c ∈ homDialgebraLocus R n ∧
    (∀ x y : Fin n → R, Matrix.toLin' c.2.2 (bilinearOfStructConsts n c.1 x y) =
      bilinearOfStructConsts n c.1 (Matrix.toLin' c.2.2 x) (Matrix.toLin' c.2.2 y)) ∧
    ∀ x y : Fin n → R, Matrix.toLin' c.2.2 (bilinearOfStructConsts n c.2.1 x y) =
      bilinearOfStructConsts n c.2.1 (Matrix.toLin' c.2.2 x) (Matrix.toLin' c.2.2 y)}

theorem multHomDialgebraLocus_def (n : ℕ) :
    multHomDialgebraLocus R n = {c | c ∈ homDialgebraLocus R n ∧
      (∀ x y : Fin n → R, Matrix.toLin' c.2.2 (bilinearOfStructConsts n c.1 x y) =
        bilinearOfStructConsts n c.1 (Matrix.toLin' c.2.2 x) (Matrix.toLin' c.2.2 y)) ∧
      ∀ x y : Fin n → R, Matrix.toLin' c.2.2 (bilinearOfStructConsts n c.2.1 x y) =
        bilinearOfStructConsts n c.2.1 (Matrix.toLin' c.2.2 x) (Matrix.toLin' c.2.2 y)} := rfl

@[simp, grind =] lemma mem_multHomDialgebraLocus_iff {c : LawSpace R n} :
    c ∈ multHomDialgebraLocus R n ↔ c ∈ homDialgebraLocus R n ∧
      (∀ x y : Fin n → R, Matrix.toLin' c.2.2 (bilinearOfStructConsts n c.1 x y) =
        bilinearOfStructConsts n c.1 (Matrix.toLin' c.2.2 x) (Matrix.toLin' c.2.2 y)) ∧
      ∀ x y : Fin n → R, Matrix.toLin' c.2.2 (bilinearOfStructConsts n c.2.1 x y) =
        bilinearOfStructConsts n c.2.1 (Matrix.toLin' c.2.2 x) (Matrix.toLin' c.2.2 y) := Iff.rfl

/-- Every multiplicative Hom-dialgebra tuple belongs to `homDialgebraLocus R n`. -/
theorem multHomDialgebraLocus_subset_homDialgebraLocus (n : ℕ) :
    multHomDialgebraLocus R n ⊆ homDialgebraLocus R n := fun _ hc ↦ hc.1

/-- `ofLawSpace c hc` is multiplicative if and only if `c ∈ multHomDialgebraLocus R n`. -/
theorem isMultiplicative_ofLawSpace_iff (c : LawSpace R n) (hc : c ∈ homDialgebraLocus R n) :
    (ofLawSpace c hc).IsMultiplicative ↔ c ∈ multHomDialgebraLocus R n :=
  ⟨fun hm ↦ ⟨hc, hm⟩, fun hm ↦ hm.2⟩

/-- `H.toLawSpace` belongs to `multHomDialgebraLocus R n` if and only if `H` is multiplicative. -/
theorem toLawSpace_mem_multHomDialgebraLocus_iff (H : HomDialgebra R (Fin n → R)) :
    H.toLawSpace ∈ multHomDialgebraLocus R n ↔ H.IsMultiplicative := by
  rw [← isMultiplicative_ofLawSpace_iff H.toLawSpace H.toLawSpace_mem_homDialgebraLocus,
    ofLawSpace_toLawSpace]
end StructConsts
end HomDialgebra

namespace Dialgebra
section DialgebraLocus
variable {R : Type*} [CommRing R] {n : ℕ}

variable (R) in
/-- The associative dialgebra locus $\mathcal{D}_n(R) \subseteq R^{n^3} \times R^{n^3}$ of pairs
$(\gamma, \delta)$ with $(\gamma, \delta, I_n) \in \mathcal{H}d_n(R)$. -/
@[expose] def dialgebraLocus (n : ℕ) :
    Set ((Fin n → Fin n → Fin n → R) × (Fin n → Fin n → Fin n → R)) :=
  {p | (p.1, p.2, (1 : Matrix (Fin n) (Fin n) R)) ∈ HomDialgebra.homDialgebraLocus R n}

theorem dialgebraLocus_def (n : ℕ) :
    dialgebraLocus R n =
      {p | (p.1, p.2, (1 : Matrix (Fin n) (Fin n) R)) ∈ HomDialgebra.homDialgebraLocus R n} := rfl

@[simp, grind =] lemma mem_dialgebraLocus_iff
    {p : (Fin n → Fin n → Fin n → R) × (Fin n → Fin n → Fin n → R)} :
    p ∈ dialgebraLocus R n ↔
      (p.1, p.2, (1 : Matrix (Fin n) (Fin n) R)) ∈ HomDialgebra.homDialgebraLocus R n := Iff.rfl

/-- Membership in `dialgebraLocus R n` is equivalent to `IsDialgebraPair`. -/
theorem mem_dialgebraLocus_iff_isDialgebraPair
    {p : (Fin n → Fin n → Fin n → R) × (Fin n → Fin n → Fin n → R)} :
    p ∈ dialgebraLocus R n ↔ IsDialgebraPair (HomDialgebra.bilinearOfStructConsts n p.1)
      (HomDialgebra.bilinearOfStructConsts n p.2) := by
  rw [mem_dialgebraLocus_iff, HomDialgebra.mem_homDialgebraLocus_iff]
  change IsHomDialgebra (HomDialgebra.bilinearOfStructConsts n p.1)
    (HomDialgebra.bilinearOfStructConsts n p.2) (1 : Matrix (Fin n) (Fin n) R).mulVecLin ↔ _
  rw [Matrix.mulVecLin_one, isHomDialgebra_iff, isDialgebraPair_iff]; rfl

/-- Constructs the associative dialgebra on `Fin n → R` determined by `p ∈ dialgebraLocus R n`. -/
def ofDialgebraLocus (p : (Fin n → Fin n → Fin n → R) × (Fin n → Fin n → Fin n → R))
    (hp : p ∈ dialgebraLocus R n) : Dialgebra R (Fin n → R) :=
  let hd := mem_dialgebraLocus_iff_isDialgebraPair.mp hp
  ⟨HomDialgebra.bilinearOfStructConsts n p.1, HomDialgebra.bilinearOfStructConsts n p.2,
    hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩

@[simp, grind =] theorem ofDialgebraLocus_leftMul
    (p : (Fin n → Fin n → Fin n → R) × (Fin n → Fin n → Fin n → R)) (hp : p ∈ dialgebraLocus R n) :
    (ofDialgebraLocus p hp).leftMul = HomDialgebra.bilinearOfStructConsts n p.1 := by rfl

@[simp, grind =] theorem ofDialgebraLocus_rightMul
    (p : (Fin n → Fin n → Fin n → R) × (Fin n → Fin n → Fin n → R)) (hp : p ∈ dialgebraLocus R n) :
    (ofDialgebraLocus p hp).rightMul = HomDialgebra.bilinearOfStructConsts n p.2 := by rfl

@[simp, grind =] theorem toHomDialgebra_ofDialgebraLocus
    (p : (Fin n → Fin n → Fin n → R) × (Fin n → Fin n → Fin n → R)) (hp : p ∈ dialgebraLocus R n) :
    (ofDialgebraLocus p hp).toHomDialgebra = HomDialgebra.ofLawSpace (p.1, p.2, 1) hp :=
  HomDialgebra.ext (by rfl) (by rfl) Matrix.mulVecLin_one.symm
end DialgebraLocus
end Dialgebra

/-! ### 2. Polynomial equations, ideals, Zariski topology, and Noetherianness -/

namespace HomDialgebra
section PolynomialEquations
variable {R : Type*} [CommRing R] {n : ℕ}

private lemma toLin'_single_one (a : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    Matrix.toLin' a (Pi.single k 1) = fun q ↦ a q k := by
  ext q; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma homAssoc_structConsts_iff
    (γ₁ γ₂ γ₃ γ₄ : Fin n → Fin n → Fin n → R) (a : Matrix (Fin n) (Fin n) R) :
    (∀ x y z : Fin n → R,
      bilinearOfStructConsts n γ₁ (bilinearOfStructConsts n γ₂ x y) (Matrix.toLin' a z) =
        bilinearOfStructConsts n γ₃ (Matrix.toLin' a x) (bilinearOfStructConsts n γ₄ y z)) ↔
      ∀ i j k r : Fin n,
        ∑ p, ∑ q, γ₂ i j p * a q k * γ₁ p q r = ∑ p, ∑ q, a p i * γ₄ j k q * γ₃ p q r := by
  constructor
  · intro h i j k r
    have hijk := congrFun (h (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)) r
    rwa [bilinearOfStructConsts_single_single, bilinearOfStructConsts_single_single,
      toLin'_single_one, toLin'_single_one, bilinearOfStructConsts_apply,
      bilinearOfStructConsts_apply] at hijk
  · intro h x y z
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : R) := by ext m; simp [Pi.single_apply]
    have hy : y = ∑ j : Fin n, y j • Pi.single j (1 : R) := by ext m; simp [Pi.single_apply]
    have hz : z = ∑ k : Fin n, z k • Pi.single k (1 : R) := by ext m; simp [Pi.single_apply]
    conv_lhs => rw [hx]; simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    conv_rhs => rw [hx]; simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (x i • ·) ?_
    conv_lhs => rw [hy]; simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    conv_rhs => rw [hy]; simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (y j • ·) ?_
    conv_lhs => rw [hz]; simp only [map_sum, map_smul]
    conv_rhs => rw [hz]; simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (z k • ·) (funext fun r ↦ ?_)
    rw [bilinearOfStructConsts_single_single, bilinearOfStructConsts_single_single,
      toLin'_single_one, toLin'_single_one, bilinearOfStructConsts_apply,
      bilinearOfStructConsts_apply, h i j k r]

private lemma homMult_structConsts_iff (γ : Fin n → Fin n → Fin n → R)
    (a : Matrix (Fin n) (Fin n) R) :
    (∀ x y : Fin n → R, Matrix.toLin' a (bilinearOfStructConsts n γ x y) =
      bilinearOfStructConsts n γ (Matrix.toLin' a x) (Matrix.toLin' a y)) ↔
      ∀ i j r : Fin n, ∑ p, a r p * γ i j p = ∑ p, ∑ q, a p i * a q j * γ p q r := by
  constructor
  · intro h i j r
    have hij := congrFun (h (Pi.single i 1) (Pi.single j 1)) r
    rw [bilinearOfStructConsts_single_single, toLin'_single_one, toLin'_single_one,
      bilinearOfStructConsts_apply] at hij
    change a.mulVecLin _ r = _ at hij
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hij
  · intro h x y
    let L := LinearMap.mk₂ R (fun u v ↦ Matrix.toLin' a (bilinearOfStructConsts n γ u v))
      (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
      (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
    let M := LinearMap.mk₂ R
      (fun u v ↦ bilinearOfStructConsts n γ (Matrix.toLin' a u) (Matrix.toLin' a v))
      (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
      (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
    have hLM : L = M := bilinear_fin_ext fun i j ↦ funext fun r ↦ by
      change a.mulVecLin (bilinearOfStructConsts n γ (Pi.single i 1) (Pi.single j 1)) r =
        bilinearOfStructConsts n γ (Matrix.toLin' a (Pi.single i 1))
          (Matrix.toLin' a (Pi.single j 1)) r
      rw [bilinearOfStructConsts_single_single, toLin'_single_one, toLin'_single_one,
        bilinearOfStructConsts_apply]
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h i j r
    exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hLM) x)) y

/-- A structure-constant triple $(\gamma, \delta, a)$ belongs to `homDialgebraLocus R n` if and
only if it satisfies the five homogeneous cubic Hom-diassociative polynomial equations. -/
theorem mem_homDialgebraLocus_iff_poly (γ δ : Fin n → Fin n → Fin n → R)
    (a : Matrix (Fin n) (Fin n) R) :
    (γ, δ, a) ∈ homDialgebraLocus R n ↔
      ∀ i j k r : Fin n,
        (∑ p, ∑ q, γ i j p * a q k * γ p q r = ∑ p, ∑ q, a p i * γ j k q * γ p q r) ∧
        (∑ p, ∑ q, γ i j p * a q k * γ p q r = ∑ p, ∑ q, a p i * δ j k q * γ p q r) ∧
        (∑ p, ∑ q, δ i j p * a q k * γ p q r = ∑ p, ∑ q, a p i * γ j k q * δ p q r) ∧
        (∑ p, ∑ q, γ i j p * a q k * δ p q r = ∑ p, ∑ q, a p i * δ j k q * δ p q r) ∧
        (∑ p, ∑ q, δ i j p * a q k * δ p q r = ∑ p, ∑ q, a p i * δ j k q * δ p q r) := by
  change IsHomDialgebra (bilinearOfStructConsts n γ) (bilinearOfStructConsts n δ)
      (Matrix.toLin' a) ↔ _
  rw [isHomDialgebra_iff, homAssoc_structConsts_iff, homAssoc_structConsts_iff,
    homAssoc_structConsts_iff, homAssoc_structConsts_iff, homAssoc_structConsts_iff]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ i j k r ↦
    ⟨h₁ i j k r, h₂ i j k r, h₃ i j k r, h₄ i j k r, h₅ i j k r⟩,
    fun h ↦ ⟨fun i j k r ↦ (h i j k r).1, fun i j k r ↦ (h i j k r).2.1,
      fun i j k r ↦ (h i j k r).2.2.1, fun i j k r ↦ (h i j k r).2.2.2.1,
      fun i j k r ↦ (h i j k r).2.2.2.2⟩⟩

/-- A structure-constant triple $(\gamma, \delta, a)$ belongs to `multHomDialgebraLocus R n` if and
only if it lies in `homDialgebraLocus R n` and satisfies the two multiplicativity equations. -/
theorem mem_multHomDialgebraLocus_iff_poly (γ δ : Fin n → Fin n → Fin n → R)
    (a : Matrix (Fin n) (Fin n) R) :
    (γ, δ, a) ∈ multHomDialgebraLocus R n ↔
      (γ, δ, a) ∈ homDialgebraLocus R n ∧
        ∀ i j r : Fin n,
          (∑ p, a r p * γ i j p = ∑ p, ∑ q, a p i * a q j * γ p q r) ∧
          (∑ p, a r p * δ i j p = ∑ p, ∑ q, a p i * a q j * δ p q r) := by
  change ((γ, δ, a) ∈ homDialgebraLocus R n ∧
    (∀ x y, Matrix.toLin' a (bilinearOfStructConsts n γ x y) =
      bilinearOfStructConsts n γ (Matrix.toLin' a x) (Matrix.toLin' a y)) ∧
    ∀ x y, Matrix.toLin' a (bilinearOfStructConsts n δ x y) =
      bilinearOfStructConsts n δ (Matrix.toLin' a x) (Matrix.toLin' a y)) ↔ _
  rw [homMult_structConsts_iff, homMult_structConsts_iff]
  exact and_congr_right' ⟨fun ⟨h₁, h₂⟩ i j r ↦ ⟨h₁ i j r, h₂ i j r⟩,
    fun h ↦ ⟨fun i j r ↦ (h i j r).1, fun i j r ↦ (h i j r).2⟩⟩
end PolynomialEquations
end HomDialgebra

namespace Dialgebra
/-- A pair $(\gamma, \delta)$ belongs to `dialgebraLocus R n` if and only if it satisfies the five
quadratic associative dialgebra structure-constant equations. -/
theorem mem_dialgebraLocus_iff_poly {R : Type*} [CommRing R] {n : ℕ}
    (γ δ : Fin n → Fin n → Fin n → R) :
    (γ, δ) ∈ dialgebraLocus R n ↔
      ∀ i j k r : Fin n,
        (∑ p, γ i j p * γ p k r = ∑ q, γ j k q * γ i q r) ∧
        (∑ p, γ i j p * γ p k r = ∑ q, δ j k q * γ i q r) ∧
        (∑ p, δ i j p * γ p k r = ∑ q, γ j k q * δ i q r) ∧
        (∑ p, γ i j p * δ p k r = ∑ q, δ j k q * δ i q r) ∧
        (∑ p, δ i j p * δ p k r = ∑ q, δ j k q * δ i q r) := by
  rw [mem_dialgebraLocus_iff, HomDialgebra.mem_homDialgebraLocus_iff_poly]
  refine forall₄_congr fun i j k r ↦ ?_
  have hL : ∀ β ε : Fin n → Fin n → Fin n → R,
      (∑ p, ∑ q, β i j p * (1 : Matrix (Fin n) (Fin n) R) q k * ε p q r) =
        ∑ p, β i j p * ε p k r := fun β ε ↦
    Finset.sum_congr rfl fun p _ ↦ by simp [Matrix.one_apply]
  have hR : ∀ β ε : Fin n → Fin n → Fin n → R,
      (∑ p, ∑ q, (1 : Matrix (Fin n) (Fin n) R) p i * ε j k q * β p q r) =
        ∑ q, ε j k q * β i q r := fun β ε ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro p _ hp; simp [hp]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp only [hL, hR]
end Dialgebra

namespace HomDialgebra
section ZariskiIdeals

/-- Index type of the $2n^3 + n^2$ polynomial indeterminates $(X_{i,j}^k, Y_{i,j}^k, Z_{j,i})$ on
`LawSpace R n`. -/
abbrev LawVar (n : ℕ) :=
  (Fin n × Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n) ⊕ (Fin n × Fin n)

/-- The variable set `LawVar n` has cardinality $2n^3 + n^2$. -/
theorem card_lawVar (n : ℕ) : Fintype.card (LawVar n) = 2 * n ^ 3 + n ^ 2 := by
  simp only [LawVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

section CommRing
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Evaluation ring homomorphism `MvPolynomial (LawVar n) R →+* R` at `c : LawSpace R n`. -/
@[expose] noncomputable def evalLaw (c : LawSpace R n) : MvPolynomial (LawVar n) R →+* R :=
  MvPolynomial.eval fun
    | Sum.inl (i, j, k) => c.1 i j k
    | Sum.inr (Sum.inl (i, j, k)) => c.2.1 i j k
    | Sum.inr (Sum.inr (p, q)) => c.2.2 p q

theorem evalLaw_def (c : LawSpace R n) :
    evalLaw c = MvPolynomial.eval fun
      | Sum.inl (i, j, k) => c.1 i j k
      | Sum.inr (Sum.inl (i, j, k)) => c.2.1 i j k
      | Sum.inr (Sum.inr (p, q)) => c.2.2 p q := rfl

@[simp, grind =] theorem evalLaw_C (c : LawSpace R n) (r : R) :
    evalLaw c (MvPolynomial.C r) = r := MvPolynomial.eval_C r

@[simp, grind =] theorem evalLaw_X_left (c : LawSpace R n) (i j k : Fin n) :
    evalLaw c (MvPolynomial.X (Sum.inl (i, j, k))) = c.1 i j k :=
  MvPolynomial.eval_X (Sum.inl (i, j, k))

@[simp, grind =] theorem evalLaw_X_right (c : LawSpace R n) (i j k : Fin n) :
    evalLaw c (MvPolynomial.X (Sum.inr (Sum.inl (i, j, k)))) = c.2.1 i j k :=
  MvPolynomial.eval_X (Sum.inr (Sum.inl (i, j, k)))

@[simp, grind =] theorem evalLaw_X_hom (c : LawSpace R n) (p q : Fin n) :
    evalLaw c (MvPolynomial.X (Sum.inr (Sum.inr (p, q)))) = c.2.2 p q :=
  MvPolynomial.eval_X (Sum.inr (Sum.inr (p, q)))

variable (R) in
/-- Homogeneous cubic polynomial encoding the $m$-th Hom-diassociativity identity. -/
@[expose] noncomputable def homDialgebraCubicPoly (m : Fin 5) (i j k r : Fin n) :
    MvPolynomial (LawVar n) R :=
  let Xl a b d : MvPolynomial (LawVar n) R := MvPolynomial.X (Sum.inl (a, b, d))
  let Xr a b d : MvPolynomial (LawVar n) R := MvPolynomial.X (Sum.inr (Sum.inl (a, b, d)))
  let Za p q : MvPolynomial (LawVar n) R := MvPolynomial.X (Sum.inr (Sum.inr (p, q)))
  let mkC (B₁ B₂ B₃ B₄ : Fin n → Fin n → Fin n → MvPolynomial (LawVar n) R) :=
    (∑ p, ∑ q, B₂ i j p * Za q k * B₁ p q r) - ∑ p, ∑ q, Za p i * B₄ j k q * B₃ p q r
  match m with
  | ⟨0, _⟩ => mkC Xl Xl Xl Xl
  | ⟨1, _⟩ => mkC Xl Xl Xl Xr
  | ⟨2, _⟩ => mkC Xl Xr Xr Xl
  | ⟨3, _⟩ => mkC Xr Xl Xr Xr
  | ⟨4, _⟩ => mkC Xr Xr Xr Xr

variable (R) in
/-- Polynomial encoding multiplicativity of $\alpha$ with respect to left or right product. -/
@[expose] noncomputable def homMultPoly (b : Bool) (i j r : Fin n) : MvPolynomial (LawVar n) R :=
  let B a d e : MvPolynomial (LawVar n) R :=
    if b then MvPolynomial.X (Sum.inr (Sum.inl (a, d, e))) else MvPolynomial.X (Sum.inl (a, d, e))
  let Za p q : MvPolynomial (LawVar n) R := MvPolynomial.X (Sum.inr (Sum.inr (p, q)))
  (∑ p, Za r p * B i j p) - ∑ p, ∑ q, Za p i * Za q j * B p q r

variable (R) in
/-- Defining ideal $I_{\mathrm{HD},n}$ generated by the $5n^4$ cubic Hom-dialgebra polynomials. -/
@[expose] noncomputable def homDialgebraIdeal (n : ℕ) : Ideal (MvPolynomial (LawVar n) R) :=
  Ideal.span (Set.range fun t : Fin 5 × Fin n × Fin n × Fin n × Fin n ↦
    homDialgebraCubicPoly R t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)

variable (R) in
/-- Defining ideal $I_{\mathrm{MHD},n}$ generated by `homDialgebraIdeal R n` and the $2n^3$
multiplicativity polynomials. -/
@[expose] noncomputable def multHomDialgebraIdeal (n : ℕ) : Ideal (MvPolynomial (LawVar n) R) :=
  Ideal.span ((Set.range fun t : Fin 5 × Fin n × Fin n × Fin n × Fin n ↦
    homDialgebraCubicPoly R t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) ∪
    Set.range fun t : Bool × Fin n × Fin n × Fin n ↦ homMultPoly R t.1 t.2.1 t.2.2.1 t.2.2.2)

/-- `homDialgebraIdeal R n` is contained in `multHomDialgebraIdeal R n`. -/
theorem homDialgebraIdeal_le_multHomDialgebraIdeal (n : ℕ) :
    homDialgebraIdeal R n ≤ multHomDialgebraIdeal R n := Ideal.span_mono Set.subset_union_left

/-- Common zero locus $Z(I) \subseteq \mathrm{LawSpace}\,R\,n$ of an ideal `I`. -/
@[expose] def lawZeroLocus (I : Ideal (MvPolynomial (LawVar n) R)) : Set (LawSpace R n) :=
  {c | ∀ f ∈ I, evalLaw c f = 0}

theorem lawZeroLocus_def (I : Ideal (MvPolynomial (LawVar n) R)) :
    lawZeroLocus I = {c | ∀ f ∈ I, evalLaw c f = 0} := rfl

@[simp, grind =] lemma mem_lawZeroLocus_iff {I : Ideal (MvPolynomial (LawVar n) R)}
    {c : LawSpace R n} : c ∈ lawZeroLocus I ↔ ∀ f ∈ I, evalLaw c f = 0 := Iff.rfl

private lemma forall_mem_span_evalLaw_eq_zero_iff
    (S : Set (MvPolynomial (LawVar n) R)) (c : LawSpace R n) :
    (∀ f ∈ Ideal.span S, evalLaw c f = 0) ↔ ∀ f ∈ S, evalLaw c f = 0 := by
  change Ideal.span S ≤ RingHom.ker (evalLaw c) ↔ S ⊆ (RingHom.ker (evalLaw c) : Set _)
  exact Ideal.span_le

variable (R) in
/-- Over any commutative ring $R$, `homDialgebraLocus R n` equals the zero locus of
`homDialgebraIdeal R n`. -/
theorem homDialgebraLocus_eq_zeroLocus (n : ℕ) :
    homDialgebraLocus R n = {c | ∀ f ∈ homDialgebraIdeal R n, evalLaw c f = 0} := by
  ext ⟨γ, δ, a⟩
  simp only [Set.mem_ofPred_eq, homDialgebraIdeal, forall_mem_span_evalLaw_eq_zero_iff,
    Set.forall_mem_range, Prod.forall, mem_homDialgebraLocus_iff_poly]
  constructor
  · intro h m i j k r; fin_cases m
    · simp [homDialgebraCubicPoly, (h i j k r).1]
    · simp [homDialgebraCubicPoly, (h i j k r).2.1]
    · simp [homDialgebraCubicPoly, (h i j k r).2.2.1]
    · simp [homDialgebraCubicPoly, (h i j k r).2.2.2.1]
    · simp [homDialgebraCubicPoly, (h i j k r).2.2.2.2]
  · intro h i j k r
    have h0 := h 0 i j k r; have h1 := h 1 i j k r; have h2 := h 2 i j k r
    have h3 := h 3 i j k r; have h4 := h 4 i j k r
    simp only [homDialgebraCubicPoly, map_sub, map_sum, map_mul, evalLaw_X_left,
      evalLaw_X_right, evalLaw_X_hom, sub_eq_zero] at h0 h1 h2 h3 h4
    exact ⟨h0, h1, h2, h3, h4⟩

variable (R) in
/-- Over any commutative ring $R$, `multHomDialgebraLocus R n` equals the zero locus of
`multHomDialgebraIdeal R n`. -/
theorem multHomDialgebraLocus_eq_zeroLocus (n : ℕ) :
    multHomDialgebraLocus R n = {c | ∀ f ∈ multHomDialgebraIdeal R n, evalLaw c f = 0} := by
  ext ⟨γ, δ, a⟩
  rw [mem_multHomDialgebraLocus_iff_poly, homDialgebraLocus_eq_zeroLocus]
  simp only [Set.mem_ofPred_eq, multHomDialgebraIdeal, homDialgebraIdeal,
    forall_mem_span_evalLaw_eq_zero_iff, Set.mem_union]
  refine ⟨fun ⟨hH, hM⟩ f hf ↦ ?_, fun h ↦ ⟨fun f hf ↦ h f (Or.inl hf), fun i j r ↦ ?_⟩⟩
  · rcases hf with hf | ⟨⟨b, i, j, r⟩, rfl⟩
    · exact hH f hf
    · cases b
      · simp [homMultPoly, (hM i j r).1]
      · simp [homMultPoly, (hM i j r).2]
  · have hL := h _ (Or.inr ⟨(false, i, j, r), rfl⟩)
    have hR := h _ (Or.inr ⟨(true, i, j, r), rfl⟩)
    simp only [homMultPoly, Bool.false_eq_true, ↓reduceIte, map_sub, map_sum, map_mul,
      evalLaw_X_left, evalLaw_X_right, evalLaw_X_hom, sub_eq_zero] at hL hR
    exact ⟨hL, hR⟩

/-- Vanishing ideal $I(S) \subseteq R[X_{i,j}^k, Y_{i,j}^k, Z_{j,i}]$ of a subset
`S : Set (LawSpace R n)`. -/
@[expose] def lawVanishingIdeal (S : Set (LawSpace R n)) : Ideal (MvPolynomial (LawVar n) R) where
  carrier := {f | ∀ c ∈ S, evalLaw c f = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hf hg c hc := by rw [map_add, hf c hc, hg c hc, add_zero]
  smul_mem' _ _ hf c hc := by rw [smul_eq_mul, map_mul, hf c hc, mul_zero]

@[simp, grind =] lemma mem_lawVanishingIdeal_iff {S : Set (LawSpace R n)}
    {f : MvPolynomial (LawVar n) R} :
    f ∈ lawVanishingIdeal S ↔ ∀ c ∈ S, evalLaw c f = 0 := Iff.rfl

private lemma subset_lawZeroLocus_iff_le_lawVanishingIdeal
    {S : Set (LawSpace R n)} {I : Ideal (MvPolynomial (LawVar n) R)} :
    S ⊆ lawZeroLocus I ↔ I ≤ lawVanishingIdeal S := forall₂_comm

private lemma lawZeroLocus_lawVanishingIdeal_lawZeroLocus (I : Ideal (MvPolynomial (LawVar n) R)) :
    lawZeroLocus (lawVanishingIdeal (lawZeroLocus I)) = lawZeroLocus I :=
  Set.Subset.antisymm (fun _ hc _ hf ↦ hc _ fun _ hd ↦ hd _ hf) fun _ hc _ hf ↦ hf _ hc
end CommRing

section ZariskiField
variable {K : Type*} [Field K] {n : ℕ}

variable (K) in
/-- The Zariski topology on `LawSpace K n` over a field $K$, whose closed sets are the zero loci
`{c | ∀ f ∈ I, evalLaw c f = 0}` of ideals `I : Ideal (MvPolynomial (LawVar n) K)`. -/
@[instance_reducible] def zariskiTopology (n : ℕ) : TopologicalSpace (LawSpace K n) :=
  TopologicalSpace.ofClosed (Set.range (lawZeroLocus (R := K) (n := n)))
    ⟨⊤, by
      ext c; simp only [mem_lawZeroLocus_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ one_ne_zero ((map_one (evalLaw c)).symm.trans (h 1 Submodule.mem_top))⟩
    (fun A hA ↦ ⟨lawVanishingIdeal (⋂₀ A), by
      refine Set.Subset.antisymm (fun c hc Z hZ ↦ ?_) (fun _ hc _ hf ↦ hf _ hc)
      rcases hA hZ with ⟨I, rfl⟩
      have hle : I ≤ lawVanishingIdeal (⋂₀ A) :=
        subset_lawZeroLocus_iff_le_lawVanishingIdeal.mp (Set.sInter_subset_of_mem hZ)
      exact fun f hf ↦ hc f (hle hf)⟩)
    (by
      rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩; refine ⟨I ⊓ J, ?_⟩
      ext c; simp only [Set.mem_union, mem_lawZeroLocus_iff, Submodule.mem_inf]
      refine ⟨fun hIJ ↦ ?_, fun h f ⟨hfI, hfJ⟩ ↦ h.elim (fun hI ↦ hI f hfI) (fun hJ ↦ hJ f hfJ)⟩
      by_cases hI : ∀ f ∈ I, evalLaw c f = 0
      · exact Or.inl hI
      · push Not at hI; rcases hI with ⟨f, hfI, hfc⟩
        refine Or.inr fun g hgJ ↦ ?_
        have hfg := hIJ (f * g) ⟨I.mul_mem_right g hfI, J.mul_mem_left f hgJ⟩
        rw [map_mul, mul_eq_zero] at hfg; exact hfg.resolve_left hfc)

/-- Closed sets of `zariskiTopology K n` are zero loci of ideals in `MvPolynomial (LawVar n) K`. -/
theorem isClosed_zariskiTopology_iff {Z : Set (LawSpace K n)} :
    IsClosed[zariskiTopology K n] Z ↔
      ∃ I : Ideal (MvPolynomial (LawVar n) K), Z = {c | ∀ f ∈ I, evalLaw c f = 0} := by
  let _ : TopologicalSpace (LawSpace K n) := zariskiTopology K n
  rw [← isOpen_compl_iff]
  change Zᶜᶜ ∈ Set.range (lawZeroLocus (R := K) (n := n)) ↔ _
  rw [compl_compl]; exact ⟨fun ⟨I, hI⟩ ↦ ⟨I, hI.symm⟩, fun ⟨I, hI⟩ ↦ ⟨I, hI.symm⟩⟩

/-- Every zero locus `{c | ∀ f ∈ I, evalLaw c f = 0}` is closed in `zariskiTopology K n`. -/
theorem isClosed_zariskiTopology_zeroLocus (I : Ideal (MvPolynomial (LawVar n) K)) :
    IsClosed[zariskiTopology K n] {c : LawSpace K n | ∀ f ∈ I, evalLaw c f = 0} :=
  isClosed_zariskiTopology_iff.mpr ⟨I, rfl⟩

/-- `homDialgebraLocus K n` is Zariski-closed in `LawSpace K n`. -/
theorem isClosed_zariskiTopology_homDialgebraLocus (n : ℕ) :
    IsClosed[zariskiTopology K n] (homDialgebraLocus K n) := by
  rw [homDialgebraLocus_eq_zeroLocus K n]; exact isClosed_zariskiTopology_zeroLocus _

/-- `multHomDialgebraLocus K n` is Zariski-closed in `LawSpace K n`. -/
theorem isClosed_zariskiTopology_multHomDialgebraLocus (n : ℕ) :
    IsClosed[zariskiTopology K n] (multHomDialgebraLocus K n) := by
  rw [multHomDialgebraLocus_eq_zeroLocus K n]; exact isClosed_zariskiTopology_zeroLocus _

/-- `(LawSpace K n, zariskiTopology K n)` is Noetherian via Hilbert's basis theorem. -/
theorem noetherianSpace_zariskiTopology (n : ℕ) :
    @TopologicalSpace.NoetherianSpace (LawSpace K n) (zariskiTopology K n) := by
  let _ : TopologicalSpace (LawSpace K n) := zariskiTopology K n
  have hComplEq : ∀ U : TopologicalSpace.Opens (LawSpace K n),
      lawZeroLocus (lawVanishingIdeal (U : Set (LawSpace K n))ᶜ) = (U : Set (LawSpace K n))ᶜ :=
    fun U ↦ by
      rcases isClosed_zariskiTopology_iff.mp U.isOpen.isClosed_compl with ⟨I, hI⟩
      rw [hI, ← lawZeroLocus_def]; exact lawZeroLocus_lawVanishingIdeal_lawZeroLocus I
  let emb : TopologicalSpace.Opens (LawSpace K n) ↪o Ideal (MvPolynomial (LawVar n) K) :=
    OrderEmbedding.ofMapLEIff (fun U ↦ lawVanishingIdeal (U : Set (LawSpace K n))ᶜ) fun U₁ U₂ ↦ by
      rw [← subset_lawZeroLocus_iff_le_lawVanishingIdeal, hComplEq U₁, Set.compl_subset_compl]
      rfl
  have hNoeth : IsNoetherianRing (MvPolynomial (LawVar n) K) := MvPolynomial.isNoetherianRing
  have _ : WellFoundedGT (Ideal (MvPolynomial (LawVar n) K)) := hNoeth.wf
  exact emb.wellFoundedGT

/-- `homDialgebraLocus K n` is a Noetherian subspace of `(LawSpace K n, zariskiTopology K n)`. -/
theorem noetherianSpace_homDialgebraLocus (n : ℕ) :
    @TopologicalSpace.NoetherianSpace (homDialgebraLocus K n)
      ((zariskiTopology K n).induced Subtype.val) :=
  @TopologicalSpace.NoetherianSpace.set (LawSpace K n) (zariskiTopology K n)
    (noetherianSpace_zariskiTopology n) (homDialgebraLocus K n)

/-- `multHomDialgebraLocus K n` is Noetherian in the induced Zariski topology. -/
theorem noetherianSpace_multHomDialgebraLocus (n : ℕ) :
    @TopologicalSpace.NoetherianSpace (multHomDialgebraLocus K n)
      ((zariskiTopology K n).induced Subtype.val) :=
  @TopologicalSpace.NoetherianSpace.set (LawSpace K n) (zariskiTopology K n)
    (noetherianSpace_zariskiTopology n) (multHomDialgebraLocus K n)
end ZariskiField
end ZariskiIdeals

/-! ### 3. Base-change $\mathrm{GL}_n(R)$-action, stabilizers, and orbit bijections -/

section BaseChangeAction
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Base-change action of $g \in \mathrm{GL}_n(R)$ on structure constants `γ`. -/
@[expose] def actStructConsts (g : Matrix.GeneralLinearGroup (Fin n) R)
    (γ : Fin n → Fin n → Fin n → R) : Fin n → Fin n → Fin n → R :=
  fun i j k ↦ ∑ p, ∑ q, ∑ r, g.val k r * (g⁻¹).val p i * (g⁻¹).val q j * γ p q r

theorem actStructConsts_def (g : Matrix.GeneralLinearGroup (Fin n) R)
    (γ : Fin n → Fin n → Fin n → R) :
    actStructConsts g γ =
      fun i j k ↦ ∑ p, ∑ q, ∑ r, g.val k r * (g⁻¹).val p i * (g⁻¹).val q j * γ p q r := rfl

@[simp, grind =] theorem actStructConsts_apply (g : Matrix.GeneralLinearGroup (Fin n) R)
    (γ : Fin n → Fin n → Fin n → R) (i j k : Fin n) :
    actStructConsts g γ i j k =
      ∑ p, ∑ q, ∑ r, g.val k r * (g⁻¹).val p i * (g⁻¹).val q j * γ p q r := rfl

@[simp, grind =] theorem actStructConsts_add (g : Matrix.GeneralLinearGroup (Fin n) R)
    (γ₁ γ₂ : Fin n → Fin n → Fin n → R) :
    actStructConsts g (γ₁ + γ₂) = actStructConsts g γ₁ + actStructConsts g γ₂ := by
  ext i j k; simp only [actStructConsts_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp, grind =] theorem actStructConsts_smul (g : Matrix.GeneralLinearGroup (Fin n) R)
    (s : R) (γ : Fin n → Fin n → Fin n → R) :
    actStructConsts g (s • γ) = s • actStructConsts g γ := by
  ext i j k; simp only [actStructConsts_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ ?_; ring

/-- Base-change action of $g \in \mathrm{GL}_n(R)$ on `c : LawSpace R n`. -/
@[expose] def actLaw (g : Matrix.GeneralLinearGroup (Fin n) R) (c : LawSpace R n) : LawSpace R n :=
  (actStructConsts g c.1, actStructConsts g c.2.1, g.val * c.2.2 * (g⁻¹).val)

theorem actLaw_def (g : Matrix.GeneralLinearGroup (Fin n) R) (c : LawSpace R n) :
    actLaw g c = (actStructConsts g c.1, actStructConsts g c.2.1, g.val * c.2.2 * (g⁻¹).val) := rfl

@[simp, grind =] theorem actLaw_fst (g : Matrix.GeneralLinearGroup (Fin n) R) (c : LawSpace R n) :
    (actLaw g c).1 = actStructConsts g c.1 := rfl

@[simp, grind =] theorem actLaw_snd_fst (g : Matrix.GeneralLinearGroup (Fin n) R)
    (c : LawSpace R n) : (actLaw g c).2.1 = actStructConsts g c.2.1 := rfl

@[simp, grind =] theorem actLaw_snd_snd (g : Matrix.GeneralLinearGroup (Fin n) R)
    (c : LawSpace R n) : (actLaw g c).2.2 = g.val * c.2.2 * (g⁻¹).val := rfl

/-- $R$-linear automorphism of `Fin n → R` induced by $g \in \mathrm{GL}_n(R)$. -/
def glLinearEquiv (g : Matrix.GeneralLinearGroup (Fin n) R) : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
  LinearEquiv.ofLinearMap g.val.mulVecLin (g⁻¹).val.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.mulVecLin_one])

@[simp, grind =] theorem glLinearEquiv_apply (g : Matrix.GeneralLinearGroup (Fin n) R)
    (x : Fin n → R) : glLinearEquiv g x = Matrix.toLin' g.val x := by rfl

@[simp, grind =] theorem glLinearEquiv_symm_apply (g : Matrix.GeneralLinearGroup (Fin n) R)
    (x : Fin n → R) : (glLinearEquiv g).symm x = Matrix.toLin' (g⁻¹).val x := by rfl

@[simp, grind =] theorem glLinearEquiv_one (n : ℕ) :
    glLinearEquiv (1 : Matrix.GeneralLinearGroup (Fin n) R) = LinearEquiv.refl R (Fin n → R) :=
  LinearEquiv.ext fun x ↦ by simp [glLinearEquiv_apply]

@[simp, grind =] theorem glLinearEquiv_mul (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) R) :
    glLinearEquiv (g₁ * g₂) = (glLinearEquiv g₂).trans (glLinearEquiv g₁) :=
  LinearEquiv.ext fun x ↦ by simp [glLinearEquiv_apply]

/-- Converts `e : (Fin n → R) ≃ₗ[R] (Fin n → R)` into `Matrix.GeneralLinearGroup (Fin n) R`. -/
def glOfLinearEquiv (e : (Fin n → R) ≃ₗ[R] (Fin n → R)) : Matrix.GeneralLinearGroup (Fin n) R where
  val := LinearMap.toMatrix' e.toLinearMap
  inv := LinearMap.toMatrix' e.symm.toLinearMap
  val_inv := by rw [← LinearMap.toMatrix'_comp, e.comp_symm, LinearMap.toMatrix'_id]
  inv_val := by rw [← LinearMap.toMatrix'_comp, e.symm_comp, LinearMap.toMatrix'_id]

@[simp, grind =] theorem glOfLinearEquiv_val (e : (Fin n → R) ≃ₗ[R] (Fin n → R)) :
    (glOfLinearEquiv e).val = LinearMap.toMatrix' e.toLinearMap := by rfl

@[grind =] theorem glOfLinearEquiv_inv_val (e : (Fin n → R) ≃ₗ[R] (Fin n → R)) :
    ((glOfLinearEquiv e)⁻¹).val = LinearMap.toMatrix' e.symm.toLinearMap := by rfl

@[simp, grind =] theorem glLinearEquiv_glOfLinearEquiv (e : (Fin n → R) ≃ₗ[R] (Fin n → R)) :
    glLinearEquiv (glOfLinearEquiv e) = e :=
  LinearEquiv.ext fun x ↦ by
    change (LinearMap.toMatrix' e.toLinearMap).mulVecLin x = e x
    rw [LinearMap.mulVecLin_toMatrix']; rfl

@[simp, grind =] theorem glOfLinearEquiv_glLinearEquiv (g : Matrix.GeneralLinearGroup (Fin n) R) :
    glOfLinearEquiv (glLinearEquiv g) = g := by
  ext i j; change LinearMap.toMatrix' g.val.mulVecLin i j = g.val i j
  rw [Matrix.toMatrix'_mulVecLin]

/-- Realizing `actStructConsts g γ` coincides with transporting `bilinearOfStructConsts n γ` along
`glLinearEquiv g`. -/
theorem bilinearOfStructConsts_actStructConsts (g : Matrix.GeneralLinearGroup (Fin n) R)
    (γ : Fin n → Fin n → Fin n → R) (x y : Fin n → R) :
    bilinearOfStructConsts n (actStructConsts g γ) x y =
      glLinearEquiv g
        (bilinearOfStructConsts n γ ((glLinearEquiv g).symm x) ((glLinearEquiv g).symm y)) := by
  let L := bilinearOfStructConsts n (actStructConsts g γ)
  let M := LinearMap.mk₂ R
    (fun u v ↦ glLinearEquiv g
      (bilinearOfStructConsts n γ ((glLinearEquiv g).symm u) ((glLinearEquiv g).symm v)))
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
  have hLM : L = M := bilinear_fin_ext fun i j ↦ funext fun k ↦ by
    change bilinearOfStructConsts n (actStructConsts g γ) (Pi.single i 1) (Pi.single j 1) k =
      g.val.mulVecLin (bilinearOfStructConsts n γ (Matrix.toLin' (g⁻¹).val (Pi.single i 1))
        (Matrix.toLin' (g⁻¹).val (Pi.single j 1))) k
    rw [bilinearOfStructConsts_single_single_apply, actStructConsts_apply,
      toLin'_single_one, toLin'_single_one]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bilinearOfStructConsts_apply,
      Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_; ring
  exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hLM) x)) y

/-- Matrix conjugation realizes transport of `Matrix.toLin' a` along `glLinearEquiv g`. -/
theorem toLin'_conj_gl (g : Matrix.GeneralLinearGroup (Fin n) R) (a : Matrix (Fin n) (Fin n) R)
    (x : Fin n → R) :
    Matrix.toLin' (g.val * a * (g⁻¹).val) x =
      glLinearEquiv g (Matrix.toLin' a ((glLinearEquiv g).symm x)) := by simp

@[simp, grind =] theorem actStructConsts_one (γ : Fin n → Fin n → Fin n → R) :
    actStructConsts (1 : Matrix.GeneralLinearGroup (Fin n) R) γ = γ := by
  apply (bilinearEquivStructConsts R n).symm.injective
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  change bilinearOfStructConsts n (actStructConsts 1 γ) x y = bilinearOfStructConsts n γ x y
  rw [bilinearOfStructConsts_actStructConsts]; simp

@[simp, grind =] theorem actStructConsts_mul (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) R)
    (γ : Fin n → Fin n → Fin n → R) :
    actStructConsts (g₁ * g₂) γ = actStructConsts g₁ (actStructConsts g₂ γ) := by
  apply (bilinearEquivStructConsts R n).symm.injective
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  change bilinearOfStructConsts n (actStructConsts (g₁ * g₂) γ) x y =
    bilinearOfStructConsts n (actStructConsts g₁ (actStructConsts g₂ γ)) x y
  simp [bilinearOfStructConsts_actStructConsts]

@[simp, grind =] theorem actLaw_one (c : LawSpace R n) :
    actLaw (1 : Matrix.GeneralLinearGroup (Fin n) R) c = c := by
  rcases c with ⟨γ, δ, a⟩; simp [actLaw_def]

@[simp, grind =] theorem actLaw_mul (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) R)
    (c : LawSpace R n) : actLaw (g₁ * g₂) c = actLaw g₁ (actLaw g₂ c) := by
  rcases c with ⟨γ, δ, a⟩
  refine Prod.ext (actStructConsts_mul g₁ g₂ γ) (Prod.ext (actStructConsts_mul g₁ g₂ δ) ?_)
  simp only [actLaw_snd_snd, mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul, mul_assoc]

variable (R) in
/-- Left `MulAction` of `Matrix.GeneralLinearGroup (Fin n) R` on `LawSpace R n` via `actLaw`. -/
@[expose, instance_reducible] def mulActionLawSpace (n : ℕ) :
    MulAction (Matrix.GeneralLinearGroup (Fin n) R) (LawSpace R n) :=
  { smul := actLaw, one_smul := actLaw_one, mul_smul := actLaw_mul }

/-- Each $g \in \mathrm{GL}_n(R)$ acts on `LawSpace R n` as an $R$-linear automorphism. -/
def actLawLinearEquiv (g : Matrix.GeneralLinearGroup (Fin n) R) :
    LawSpace R n ≃ₗ[R] LawSpace R n where
  toFun := actLaw g
  invFun := actLaw g⁻¹
  left_inv c := by rw [← actLaw_mul, inv_mul_cancel, actLaw_one]
  right_inv c := by rw [← actLaw_mul, mul_inv_cancel, actLaw_one]
  map_add' := fun ⟨γ₁, δ₁, a₁⟩ ⟨γ₂, δ₂, a₂⟩ ↦ Prod.ext (actStructConsts_add g γ₁ γ₂)
    (Prod.ext (actStructConsts_add g δ₁ δ₂)
      (by change g.val * (a₁ + a₂) * (g⁻¹).val = _; rw [mul_add, add_mul]; rfl))
  map_smul' := fun s ⟨γ, δ, a⟩ ↦ Prod.ext (actStructConsts_smul g s γ)
    (Prod.ext (actStructConsts_smul g s δ)
      (by change g.val * (s • a) * (g⁻¹).val = _; rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          rfl))

@[simp, grind =] theorem actLawLinearEquiv_apply (g : Matrix.GeneralLinearGroup (Fin n) R)
    (c : LawSpace R n) : actLawLinearEquiv g c = actLaw g c := by rfl

@[simp, grind =] theorem actLawLinearEquiv_symm_apply (g : Matrix.GeneralLinearGroup (Fin n) R)
    (c : LawSpace R n) : (actLawLinearEquiv g).symm c = actLaw g⁻¹ c := by rfl

/-- Transporting `H` along `glLinearEquiv g` transforms its structure constants by `actLaw g`. -/
theorem toLawSpace_transport_glLinearEquiv (H : HomDialgebra R (Fin n → R))
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    (H.transport (glLinearEquiv g)).toLawSpace = actLaw g H.toLawSpace := by
  have hL : (H.transport (glLinearEquiv g)).leftMul =
      bilinearOfStructConsts n (actStructConsts g H.toLawSpace.1) :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
      rw [bilinearOfStructConsts_actStructConsts, transport_leftMul_apply, toLawSpace_fst,
        ← bilinearEquivStructConsts_symm_apply, LinearEquiv.symm_apply_apply]
  have hR : (H.transport (glLinearEquiv g)).rightMul =
      bilinearOfStructConsts n (actStructConsts g H.toLawSpace.2.1) :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
      rw [bilinearOfStructConsts_actStructConsts, transport_rightMul_apply, toLawSpace_snd_fst,
        ← bilinearEquivStructConsts_symm_apply, LinearEquiv.symm_apply_apply]
  have hα : (H.transport (glLinearEquiv g)).homMap =
      Matrix.toLin' (g.val * H.toLawSpace.2.2 * (g⁻¹).val) :=
    LinearMap.ext fun x ↦ by
      rw [toLin'_conj_gl, transport_homMap_apply, toLawSpace_snd_snd]
      exact congrArg (glLinearEquiv g)
        (LinearMap.congr_fun (LinearMap.mulVecLin_toMatrix' H.homMap).symm _)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [toLawSpace_fst, hL, ← bilinearEquivStructConsts_symm_apply,
      LinearEquiv.apply_symm_apply, actLaw_fst]
  · rw [toLawSpace_snd_fst, hR, ← bilinearEquivStructConsts_symm_apply,
      LinearEquiv.apply_symm_apply, actLaw_snd_fst]
  · rw [toLawSpace_snd_snd, hα, actLaw_snd_snd]
    exact Matrix.toMatrix'_mulVecLin _

/-- `homDialgebraLocus R n` is invariant under `actLaw g`. -/
theorem actLaw_mem_homDialgebraLocus (g : Matrix.GeneralLinearGroup (Fin n) R)
    {c : LawSpace R n} (hc : c ∈ homDialgebraLocus R n) : actLaw g c ∈ homDialgebraLocus R n := by
  have h := ((ofLawSpace c hc).transport (glLinearEquiv g)).toLawSpace_mem_homDialgebraLocus
  rwa [toLawSpace_transport_glLinearEquiv, toLawSpace_ofLawSpace] at h

/-- `actLaw g c` belongs to `homDialgebraLocus R n` if and only if `c` does. -/
@[simp high, grind =] theorem actLaw_mem_homDialgebraLocus_iff
    (g : Matrix.GeneralLinearGroup (Fin n) R) {c : LawSpace R n} :
    actLaw g c ∈ homDialgebraLocus R n ↔ c ∈ homDialgebraLocus R n :=
  ⟨fun h ↦ by simpa [← actLaw_mul] using actLaw_mem_homDialgebraLocus g⁻¹ h,
    actLaw_mem_homDialgebraLocus g⟩

/-- Compatibility of `ofLawSpace` with `actLaw` and `HomDialgebra.transport`. -/
theorem ofLawSpace_actLaw (g : Matrix.GeneralLinearGroup (Fin n) R) (c : LawSpace R n)
    (hc : c ∈ homDialgebraLocus R n) :
    ofLawSpace (actLaw g c) (actLaw_mem_homDialgebraLocus g hc) =
      (ofLawSpace c hc).transport (glLinearEquiv g) := by
  apply (equivHomDialgebraLocus R n).injective; ext1; simp [toLawSpace_transport_glLinearEquiv]

/-- `multHomDialgebraLocus R n` is invariant under `actLaw g`. -/
theorem actLaw_mem_multHomDialgebraLocus (g : Matrix.GeneralLinearGroup (Fin n) R)
    {c : LawSpace R n} (hc : c ∈ multHomDialgebraLocus R n) :
    actLaw g c ∈ multHomDialgebraLocus R n := by
  rw [← isMultiplicative_ofLawSpace_iff _ (actLaw_mem_homDialgebraLocus g hc.1),
    ofLawSpace_actLaw, isMultiplicative_transport_iff]
  exact (isMultiplicative_ofLawSpace_iff c hc.1).mpr hc

/-- `actLaw g c` belongs to `multHomDialgebraLocus R n` if and only if `c` does. -/
@[simp high, grind =] theorem actLaw_mem_multHomDialgebraLocus_iff
    (g : Matrix.GeneralLinearGroup (Fin n) R) {c : LawSpace R n} :
    actLaw g c ∈ multHomDialgebraLocus R n ↔ c ∈ multHomDialgebraLocus R n :=
  ⟨fun h ↦ by simpa [← actLaw_mul] using actLaw_mem_multHomDialgebraLocus g⁻¹ h,
    actLaw_mem_multHomDialgebraLocus g⟩

/-- Restricted `MulAction` of `Matrix.GeneralLinearGroup (Fin n) R` on `homDialgebraLocus R n`. -/
instance instMulActionHomDialgebraLocus :
    MulAction (Matrix.GeneralLinearGroup (Fin n) R) (homDialgebraLocus R n) where
  smul g c := ⟨actLaw g c.val, actLaw_mem_homDialgebraLocus g c.property⟩
  one_smul c := Subtype.ext (actLaw_one c.val)
  mul_smul g₁ g₂ c := Subtype.ext (actLaw_mul g₁ g₂ c.val)

@[simp, grind =] theorem coe_smul_homDialgebraLocus (g : Matrix.GeneralLinearGroup (Fin n) R)
    (c : homDialgebraLocus R n) : ((g • c : homDialgebraLocus R n) : LawSpace R n) =
      actLaw g c.val :=
  by rfl

/-- Restricted `MulAction` of `Matrix.GeneralLinearGroup (Fin n) R` on
`multHomDialgebraLocus R n`. -/
instance instMulActionMultHomDialgebraLocus :
    MulAction (Matrix.GeneralLinearGroup (Fin n) R) (multHomDialgebraLocus R n) where
  smul g c := ⟨actLaw g c.val, actLaw_mem_multHomDialgebraLocus g c.property⟩
  one_smul c := Subtype.ext (actLaw_one c.val)
  mul_smul g₁ g₂ c := Subtype.ext (actLaw_mul g₁ g₂ c.val)

@[simp, grind =] theorem coe_smul_multHomDialgebraLocus (g : Matrix.GeneralLinearGroup (Fin n) R)
    (c : multHomDialgebraLocus R n) :
    ((g • c : multHomDialgebraLocus R n) : LawSpace R n) = actLaw g c.val := by rfl

private noncomputable def actLawPoly (g : Matrix.GeneralLinearGroup (Fin n) R) :
    MvPolynomial (LawVar n) R →+* MvPolynomial (LawVar n) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun
    | Sum.inl (i, j, k) => ∑ p, ∑ q, ∑ r,
      MvPolynomial.C (g.val k r * (g⁻¹).val p i * (g⁻¹).val q j) *
        MvPolynomial.X (Sum.inl (p, q, r))
    | Sum.inr (Sum.inl (i, j, k)) =>
        ∑ p, ∑ q, ∑ r, MvPolynomial.C (g.val k r * (g⁻¹).val p i * (g⁻¹).val q j) *
          MvPolynomial.X (Sum.inr (Sum.inl (p, q, r)))
    | Sum.inr (Sum.inr (j, i)) =>
        ∑ q, ∑ p, MvPolynomial.C (g.val j p * (g⁻¹).val q i) * MvPolynomial.X (Sum.inr (Sum.inr (p,
          q)))

private lemma evalLaw_actLaw_eq_actLawPoly (g : Matrix.GeneralLinearGroup (Fin n) R)
    (c : LawSpace R n) (f : MvPolynomial (LawVar n) R) :
    evalLaw (actLaw g c) f = evalLaw c (actLawPoly g f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [actLawPoly]
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X f v ih =>
    rw [map_mul, map_mul, map_mul, ih]; refine congrArg (evalLaw c (actLawPoly g f) * ·) ?_
    rcases v with ⟨i, j, k⟩ | ⟨i, j, k⟩ | ⟨j, i⟩
    · simp [actLawPoly]
    · simp [actLawPoly]
    · simp only [evalLaw_X_hom, actLaw_snd_snd, Matrix.mul_apply, Finset.sum_mul,
        actLawPoly, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, map_sum, map_mul, evalLaw_C]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_; ring

end BaseChangeAction

section ZariskiHomeomorph
variable {K : Type*} [Field K] {n : ℕ}

/-- Over a field $K$, `actLaw g` is continuous with respect to `zariskiTopology K n`. -/
theorem continuous_zariskiTopology_actLaw (g : Matrix.GeneralLinearGroup (Fin n) K) :
    @Continuous (LawSpace K n) (LawSpace K n) (zariskiTopology K n) (zariskiTopology K n)
      (actLaw g) := by
  let _ : TopologicalSpace (LawSpace K n) := zariskiTopology K n
  rw [continuous_iff_isClosed]; intro Z hZ
  rcases isClosed_zariskiTopology_iff.mp hZ with ⟨I, rfl⟩
  rw [isClosed_zariskiTopology_iff]
  refine ⟨Ideal.span (actLawPoly g '' (I : Set (MvPolynomial (LawVar n) K))), ?_⟩
  ext c; simp only [Set.mem_preimage, Set.mem_ofPred_eq, forall_mem_span_evalLaw_eq_zero_iff,
    Set.forall_mem_image, evalLaw_actLaw_eq_actLawPoly]; exact Iff.rfl

/-- Over a field $K$, each $g \in \mathrm{GL}_n(K)$ acts on `LawSpace K n` by a Zariski
homeomorphism. -/
def actLawHomeomorph (g : Matrix.GeneralLinearGroup (Fin n) K) :
    @Homeomorph (LawSpace K n) (LawSpace K n) (zariskiTopology K n) (zariskiTopology K n) := by
  let _ : TopologicalSpace (LawSpace K n) := zariskiTopology K n
  exact ⟨⟨actLaw g, actLaw g⁻¹, fun c ↦ by rw [← actLaw_mul, inv_mul_cancel, actLaw_one],
      fun c ↦ by rw [← actLaw_mul, mul_inv_cancel, actLaw_one]⟩,
    continuous_zariskiTopology_actLaw g, continuous_zariskiTopology_actLaw g⁻¹⟩

/-- Underlying function evaluation of `actLawHomeomorph`. -/
theorem actLawHomeomorph_toFun (g : Matrix.GeneralLinearGroup (Fin n) K) (c : LawSpace K n) :
    (actLawHomeomorph g).toFun c = actLaw g c := by rfl

/-- Restricted Zariski homeomorphism induced by $g \in \mathrm{GL}_n(K)$ on
`homDialgebraLocus K n`. -/
@[expose] def actHomDialgebraLocusHomeomorph (g : Matrix.GeneralLinearGroup (Fin n) K) :
    @Homeomorph (homDialgebraLocus K n) (homDialgebraLocus K n)
      ((zariskiTopology K n).induced Subtype.val) ((zariskiTopology K n).induced Subtype.val) := by
  let _ : TopologicalSpace (LawSpace K n) := zariskiTopology K n
  exact ⟨⟨fun c ↦ g • c, fun c ↦ g⁻¹ • c, inv_smul_smul g, smul_inv_smul g⟩,
    (continuous_zariskiTopology_actLaw g).comp continuous_subtypeVal |>.subtype_mk _,
    (continuous_zariskiTopology_actLaw g⁻¹).comp continuous_subtypeVal |>.subtype_mk _⟩

/-- Restricted Zariski homeomorphism induced by $g \in \mathrm{GL}_n(K)$ on
`multHomDialgebraLocus K n`. -/
@[expose] def actMultHomDialgebraLocusHomeomorph (g : Matrix.GeneralLinearGroup (Fin n) K) :
    @Homeomorph (multHomDialgebraLocus K n) (multHomDialgebraLocus K n)
      ((zariskiTopology K n).induced Subtype.val) ((zariskiTopology K n).induced Subtype.val) := by
  let _ : TopologicalSpace (LawSpace K n) := zariskiTopology K n
  exact ⟨⟨fun c ↦ g • c, fun c ↦ g⁻¹ • c, inv_smul_smul g, smul_inv_smul g⟩,
    (continuous_zariskiTopology_actLaw g).comp continuous_subtypeVal |>.subtype_mk _,
    (continuous_zariskiTopology_actLaw g⁻¹).comp continuous_subtypeVal |>.subtype_mk _⟩
end ZariskiHomeomorph

section BaseChangeOrbits
variable {R : Type*} [CommRing R] {n : ℕ}

private lemma transport_eq_iff_isHomDialgebraHom (H₁ H₂ : HomDialgebra R (Fin n → R))
    (e : (Fin n → R) ≃ₗ[R] (Fin n → R)) :
    H₁.transport e = H₂ ↔ IsHomDialgebraHom H₁ H₂ e.toLinearMap := by
  rw [HomDialgebra.ext_iff, isHomDialgebraHom_iff]
  constructor
  · rintro ⟨hL, hR, hα⟩; refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, LinearMap.ext fun x ↦ ?_⟩
    · simpa [transport_leftMul_apply] using
        congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hL) (e x))) (e y)
    · simpa [transport_rightMul_apply] using
        congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hR) (e x))) (e y)
    · simpa [transport_homMap_apply] using congrFun (congrArg DFunLike.coe hα) (e x)
  · rintro ⟨hL, hR, hα⟩
    refine ⟨LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_,
      LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_, LinearMap.ext fun u ↦ ?_⟩
    · simpa [transport_leftMul_apply] using hL (e.symm u) (e.symm v)
    · simpa [transport_rightMul_apply] using hR (e.symm u) (e.symm v)
    · simpa [transport_homMap_apply] using LinearMap.congr_fun hα (e.symm u)

/-- $g \in \mathrm{GL}_n(R)$ fixes $c \in \mathcal{H}d_n(R)$ iff `glLinearEquiv g` is an
automorphism of `ofLawSpace c.1 c.2`. -/
theorem mem_stabilizer_homDialgebraLocus_iff (c : homDialgebraLocus R n)
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    g ∈ MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin n) R) c ↔
      IsHomDialgebraHom (ofLawSpace c.val c.property) (ofLawSpace c.val c.property)
        (glLinearEquiv g).toLinearMap := by
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, coe_smul_homDialgebraLocus,
    ← transport_eq_iff_isHomDialgebraHom, ← ofLawSpace_actLaw g c.val c.property]
  exact ⟨fun h ↦ by congr 1, fun h ↦ by
    simpa only [toLawSpace_ofLawSpace] using congrArg HomDialgebra.toLawSpace h⟩

/-- Group isomorphism between the $\mathrm{GL}_n(R)$-stabilizer of `c` and `Aut (ofLawSpace c)`. -/
def stabilizerMulEquivAut (c : homDialgebraLocus R n) :
    MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin n) R) c ≃* Aut
      (ofLawSpace c.val c.property) where
  toFun g :=
    let hg := (mem_stabilizer_homDialgebraLocus_iff c g.val).mp g.property
    ⟨glLinearEquiv g.val, hg.1, hg.2.1, fun x ↦ LinearMap.congr_fun hg.2.2 x⟩
  invFun φ := ⟨glOfLinearEquiv φ.toLinearEquiv, (mem_stabilizer_homDialgebraLocus_iff c _).mpr <| by
    rw [glLinearEquiv_glOfLinearEquiv]; exact φ.toHomDialgebraHom.isHomDialgebraHom⟩
  left_inv g := Subtype.ext (glOfLinearEquiv_glLinearEquiv g.val)
  right_inv φ := HomDialgebraEquiv.ext fun x ↦
    congrFun (congrArg DFunLike.coe (glLinearEquiv_glOfLinearEquiv φ.toLinearEquiv)) x
  map_mul' g₁ g₂ := HomDialgebraEquiv.ext fun x ↦ by
    change glLinearEquiv (g₁.val * g₂.val) x = glLinearEquiv g₁.val (glLinearEquiv g₂.val x)
    rw [glLinearEquiv_mul]; rfl

@[simp, grind =] theorem stabilizerMulEquivAut_apply (c : homDialgebraLocus R n)
    (g : MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin n) R) c) (x : Fin n → R) :
    stabilizerMulEquivAut c g x = Matrix.toLin' g.val.val x := by rfl

@[simp, grind =] theorem stabilizerMulEquivAut_symm_coe (c : homDialgebraLocus R n)
    (φ : Aut (ofLawSpace c.val c.property)) :
    ((stabilizerMulEquivAut c).symm φ : Matrix.GeneralLinearGroup (Fin n) R) =
      glOfLinearEquiv φ.toLinearEquiv := by rfl

/-- Orbit-isomorphism theorem: `c₁, c₂ : homDialgebraLocus R n` lie in the same
$\mathrm{GL}_n(R)$-orbit iff `ofLawSpace c₁.1 c₁.2` and `ofLawSpace c₂.1 c₂.2` are isomorphic. -/
theorem actLaw_orbit_iff_nonempty_equiv (c₁ c₂ : homDialgebraLocus R n) :
    (∃ g : Matrix.GeneralLinearGroup (Fin n) R, actLaw g c₁.val = c₂.val) ↔
      Nonempty (HomDialgebraEquiv (ofLawSpace c₁.val c₁.property) (ofLawSpace c₂.val c₂.property))
        := by
  constructor
  · rintro ⟨g, hg⟩
    have hEq : (ofLawSpace c₁.val c₁.property).transport (glLinearEquiv g) =
      ofLawSpace c₂.val c₂.property := by
      rw [← ofLawSpace_actLaw g c₁.val c₁.property]; congr 1
    exact ⟨hEq ▸ (ofLawSpace c₁.val c₁.property).transportEquiv (glLinearEquiv g)⟩
  · rintro ⟨φ⟩; refine ⟨glOfLinearEquiv φ.toLinearEquiv, ?_⟩
    have hTr : (ofLawSpace c₁.val c₁.property).transport (glLinearEquiv
      (glOfLinearEquiv φ.toLinearEquiv)) =
        ofLawSpace c₂.val c₂.property := by
      rw [glLinearEquiv_glOfLinearEquiv, transport_eq_iff_isHomDialgebraHom]
      exact φ.toHomDialgebraHom.isHomDialgebraHom
    simpa only [toLawSpace_ofLawSpace] using congrArg HomDialgebra.toLawSpace
      ((ofLawSpace_actLaw (glOfLinearEquiv φ.toLinearEquiv) c₁.val c₁.property).trans hTr)

variable (R) in
/-- Equivalence relation on `homDialgebraLocus R n` induced by `HomDialgebraEquiv`. -/
@[expose] def isoSetoid (n : ℕ) : Setoid (homDialgebraLocus R n) where
  r c₁ c₂ :=
    Nonempty (HomDialgebraEquiv (ofLawSpace c₁.val c₁.property) (ofLawSpace c₂.val c₂.property))
  iseqv := ⟨fun _ ↦ ⟨HomDialgebraEquiv.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

@[simp, grind =] theorem isoSetoid_rel_iff {c₁ c₂ : homDialgebraLocus R n} :
    (isoSetoid R n).r c₁ c₂ ↔
      Nonempty (HomDialgebraEquiv (ofLawSpace c₁.val c₁.property)
        (ofLawSpace c₂.val c₂.property)) :=
        Iff.rfl

variable (R) in
/-- Canonical bijection $\mathrm{GL}_n(R) \backslash \mathcal{H}d_n(R) \simeq
\mathcal{H}d_n(R) / {\cong}$. -/
def orbitQuotientEquivIsoQuotient (n : ℕ) :
    MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) R) (homDialgebraLocus R n) ≃
      Quotient (isoSetoid R n) :=
  Quotient.congrRight fun c₁ c₂ ↦ by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    simp only [Subtype.ext_iff, coe_smul_homDialgebraLocus]
    exact (actLaw_orbit_iff_nonempty_equiv c₂ c₁).trans ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩

@[simp, grind =] theorem orbitQuotientEquivIsoQuotient_mk (c : homDialgebraLocus R n) :
    orbitQuotientEquivIsoQuotient R n (Quotient.mk'' c) = Quotient.mk (isoSetoid R n) c := by rfl

@[simp, grind =] theorem orbitQuotientEquivIsoQuotient_symm_mk (c : homDialgebraLocus R n) :
    (orbitQuotientEquivIsoQuotient R n).symm (Quotient.mk (isoSetoid R n) c) =
      Quotient.mk'' c := by rfl

variable (R) in
/-- Equivalence relation on `multHomDialgebraLocus R n` induced by `HomDialgebraEquiv`. -/
@[expose] def multIsoSetoid (n : ℕ) : Setoid (multHomDialgebraLocus R n) where
  r c₁ c₂ :=
    Nonempty (HomDialgebraEquiv (ofLawSpace c₁.val c₁.property.1) (ofLawSpace c₂.val c₂.property.1))
  iseqv := ⟨fun _ ↦ ⟨HomDialgebraEquiv.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

variable (R) in
/-- Canonical bijection $\mathrm{GL}_n(R) \backslash \mathcal{MH}d_n(R) \simeq
\mathcal{MH}d_n(R) / {\cong}$. -/
@[expose] def multOrbitQuotientEquivIsoQuotient (n : ℕ) :
    MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) R)
        (multHomDialgebraLocus R n) ≃ Quotient (multIsoSetoid R n) :=
  Quotient.congrRight fun c₁ c₂ ↦ by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    simp only [Subtype.ext_iff, coe_smul_multHomDialgebraLocus]
    exact (actLaw_orbit_iff_nonempty_equiv ⟨c₂.val, c₂.property.1⟩ ⟨c₁.val, c₁.property.1⟩).trans
      ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩

/-- Every Hom-dialgebra $H$ on a rank-$n$ free $R$-module (`e : A ≃ₗ[R] (Fin n → R)`) is isomorphic
to `ofLawSpace c.1 c.2` for some `c : homDialgebraLocus R n`, lying in `multHomDialgebraLocus R n`
iff `H.IsMultiplicative`. -/
theorem exists_mem_homDialgebraLocus_nonempty_equiv_of_linearEquiv
    {A : Type*} [AddCommGroup A] [Module R A] (H : HomDialgebra R A) (e : A ≃ₗ[R] (Fin n → R)) :
    ∃ c : homDialgebraLocus R n,
      Nonempty (HomDialgebraEquiv H (ofLawSpace c.val c.property)) ∧
        (c.val ∈ multHomDialgebraLocus R n ↔ H.IsMultiplicative) := by
  let H' : HomDialgebra R (Fin n → R) := H.transport e
  refine ⟨⟨H'.toLawSpace, H'.toLawSpace_mem_homDialgebraLocus⟩, ?_, ?_⟩
  · rw [ofLawSpace_toLawSpace]; exact ⟨H.transportEquiv e⟩
  · rw [toLawSpace_mem_multHomDialgebraLocus_iff, isMultiplicative_transport_iff]

end BaseChangeOrbits

/-- Every $n$-dimensional Hom-dialgebra $H$ over a field $K$ (`Module.finrank K A = n`) is
isomorphic to `ofLawSpace c.1 c.2` for some `c : homDialgebraLocus K n`, with
`c.1 ∈ multHomDialgebraLocus K n` iff `H.IsMultiplicative`. -/
theorem exists_mem_homDialgebraLocus_nonempty_equiv_of_finrank_eq
    {K A : Type*} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A] {n : ℕ}
    (H : HomDialgebra K A) (hn : Module.finrank K A = n) :
    ∃ c : homDialgebraLocus K n,
      Nonempty (HomDialgebraEquiv H (ofLawSpace c.val c.property)) ∧
        (c.val ∈ multHomDialgebraLocus K n ↔ H.IsMultiplicative) :=
  exists_mem_homDialgebraLocus_nonempty_equiv_of_linearEquiv H
    (LinearEquiv.ofFinrankEq A (Fin n → K) (hn.trans (Module.finrank_fin_fun (R := K)).symm))
end HomDialgebra

namespace Dialgebra
section DialgebraOrbits
variable {R : Type*} [CommRing R] {n : ℕ}

/-- `dialgebraLocus R n` is invariant under componentwise `HomDialgebra.actStructConsts g`. -/
theorem actStructConsts_mem_dialgebraLocus (g : Matrix.GeneralLinearGroup (Fin n) R)
    {p : (Fin n → Fin n → Fin n → R) × (Fin n → Fin n → Fin n → R)} (hp : p ∈ dialgebraLocus R n) :
    (HomDialgebra.actStructConsts g p.1, HomDialgebra.actStructConsts g p.2) ∈
      dialgebraLocus R n := by
  rw [mem_dialgebraLocus_iff]
  have h1 : g.val * (1 : Matrix (Fin n) (Fin n) R) * (g⁻¹).val = 1 := by
    rw [mul_one, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one]
  simpa only [HomDialgebra.actLaw_def, h1] using HomDialgebra.actLaw_mem_homDialgebraLocus g hp

/-- Left action of `Matrix.GeneralLinearGroup (Fin n) R` on `dialgebraLocus R n`. -/
instance instMulActionDialgebraLocus :
    MulAction (Matrix.GeneralLinearGroup (Fin n) R) (dialgebraLocus R n) where
  smul g p := ⟨(HomDialgebra.actStructConsts g p.val.1, HomDialgebra.actStructConsts g p.val.2),
    actStructConsts_mem_dialgebraLocus g p.property⟩
  one_smul p := Subtype.ext <| Prod.ext (HomDialgebra.actStructConsts_one p.val.1)
    (HomDialgebra.actStructConsts_one p.val.2)
  mul_smul g₁ g₂ p := Subtype.ext <| Prod.ext (HomDialgebra.actStructConsts_mul g₁ g₂ p.val.1)
    (HomDialgebra.actStructConsts_mul g₁ g₂ p.val.2)

@[simp, grind =] theorem coe_smul_dialgebraLocus (g : Matrix.GeneralLinearGroup (Fin n) R)
    (p : dialgebraLocus R n) :
    ((g • p : dialgebraLocus R n) :
      (Fin n → Fin n → Fin n → R) × (Fin n → Fin n → Fin n → R)) =
      (HomDialgebra.actStructConsts g p.val.1, HomDialgebra.actStructConsts g p.val.2) := by rfl

variable (R) in
/-- Equivalence relation on `dialgebraLocus R n` given by $R$-linear dialgebra isomorphism. -/
@[expose] def isoSetoid (n : ℕ) : Setoid (dialgebraLocus R n) where
  r p₁ p₂ := Nonempty (HomDialgebraEquiv (ofDialgebraLocus p₁.val p₁.property).toHomDialgebra
    (ofDialgebraLocus p₂.val p₂.property).toHomDialgebra)
  iseqv := ⟨fun _ ↦ ⟨HomDialgebraEquiv.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

variable (R) in
/-- Canonical bijection $\mathrm{GL}_n(R) \backslash \mathcal{D}_n(R) \simeq
\mathcal{D}_n(R) / {\cong}$. -/
@[expose] def orbitQuotientEquivIsoQuotient (n : ℕ) :
    MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) R) (dialgebraLocus R n) ≃
      Quotient (isoSetoid R n) :=
  Quotient.congrRight fun p₁ p₂ ↦ by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    simp only [Subtype.ext_iff, coe_smul_dialgebraLocus]
    have hOrbit :
        (∃ g : Matrix.GeneralLinearGroup (Fin n) R,
          (HomDialgebra.actStructConsts g p₂.val.1, HomDialgebra.actStructConsts g p₂.val.2) =
            p₁.val) ↔
        (∃ g : Matrix.GeneralLinearGroup (Fin n) R,
          HomDialgebra.actLaw g (p₂.val.1, p₂.val.2, 1) = (p₁.val.1, p₁.val.2, 1)) :=
      exists_congr fun g ↦ by
        have h1 : g.val * (1 : Matrix (Fin n) (Fin n) R) * (g⁻¹).val = 1 := by
          rw [mul_one, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.GeneralLinearGroup.coe_one]
        rw [HomDialgebra.actLaw_def, h1]; simp [Prod.ext_iff]
    rw [hOrbit, HomDialgebra.actLaw_orbit_iff_nonempty_equiv ⟨(p₂.val.1, p₂.val.2, 1), p₂.property⟩
      ⟨(p₁.val.1, p₁.val.2, 1), p₁.property⟩]
    change Nonempty _ ↔ Nonempty _
    rw [← toHomDialgebra_ofDialgebraLocus p₂.val p₂.property,
      ← toHomDialgebra_ofDialgebraLocus p₁.val p₁.property]
    exact ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩

/-- Two points of `dialgebraLocus R n` are `isoSetoid`-equivalent iff their canonical `Carrier`
diassociative rings are isomorphic via `DialgebraEquiv`. -/
theorem isoSetoid_rel_iff_nonempty_dialgebraEquiv {p₁ p₂ : dialgebraLocus R n} :
    (isoSetoid R n).r p₁ p₂ ↔
      Nonempty (DialgebraEquiv R (ofDialgebraLocus p₁.val p₁.property).Carrier
        (ofDialgebraLocus p₂.val p₂.property).Carrier) :=
  (homDialgebraEquivEquivDialgebraEquiv (ofDialgebraLocus p₁.val p₁.property)
    (ofDialgebraLocus p₂.val p₂.property)).nonempty_congr

/-- Every canonical associative dialgebra `(A, ⊣, ⊢)` on a rank-$n$ free $R$-module is
`DialgebraEquiv` to `(ofDialgebraLocus p.1 p.2).Carrier` for some `p : dialgebraLocus R n`. -/
theorem exists_mem_dialgebraLocus_nonempty_dialgebraEquiv_of_linearEquiv
    {A : Type*} [DiassociativeRing A] [DialgebraModule R A] (e : A ≃ₗ[R] (Fin n → R)) :
    ∃ p : dialgebraLocus R n,
      Nonempty (DialgebraEquiv R A (ofDialgebraLocus p.val p.property).Carrier) := by
  let D := DiassociativeRing.toDialgebra R A
  let H : HomDialgebra R (Fin n → R) := D.toHomDialgebra.transport e
  have hId : H.homMap = LinearMap.id := LinearMap.ext fun x ↦ by
    simp [H, HomDialgebra.transport_homMap_apply]
  have hα : H.toLawSpace.2.2 = 1 := by
    rw [HomDialgebra.toLawSpace_snd_snd, hId, LinearMap.toMatrix'_id]
  have hp : (H.toLawSpace.1, H.toLawSpace.2.1) ∈ dialgebraLocus R n := by
    rw [mem_dialgebraLocus_iff, ← hα]; exact H.toLawSpace_mem_homDialgebraLocus
  refine ⟨⟨(H.toLawSpace.1, H.toLawSpace.2.1), hp⟩, ⟨?_⟩⟩
  have hEq : (ofDialgebraLocus (H.toLawSpace.1, H.toLawSpace.2.1) hp).toHomDialgebra = H := by
    refine HomDialgebra.ext ?_ ?_ ?_
    · rw [Dialgebra.toHomDialgebra_leftMul, ofDialgebraLocus_leftMul,
        ← HomDialgebra.bilinearEquivStructConsts_symm_apply]
      exact (HomDialgebra.bilinearEquivStructConsts R n).symm_apply_apply H.leftMul
    · rw [Dialgebra.toHomDialgebra_rightMul, ofDialgebraLocus_rightMul,
        ← HomDialgebra.bilinearEquivStructConsts_symm_apply]
      exact (HomDialgebra.bilinearEquivStructConsts R n).symm_apply_apply H.rightMul
    · rw [Dialgebra.toHomDialgebra_homMap, hId]
  have e₁ : HomDialgebraEquiv D.toHomDialgebra
      (ofDialgebraLocus (H.toLawSpace.1, H.toLawSpace.2.1) hp).toHomDialgebra :=
    hEq.symm ▸ D.toHomDialgebra.transportEquiv e
  exact (Carrier.equivSelf R A).trans <|
    homDialgebraEquivEquivDialgebraEquiv D (ofDialgebraLocus (H.toLawSpace.1, H.toLawSpace.2.1) hp)
      e₁

/-- Every $n$-dimensional canonical associative dialgebra over a field $K$ is `DialgebraEquiv` to
`(ofDialgebraLocus p.1 p.2).Carrier` for some `p : dialgebraLocus K n`. -/
theorem exists_mem_dialgebraLocus_nonempty_dialgebraEquiv_of_finrank_eq
    {K A : Type*} [Field K] [DiassociativeRing A] [DialgebraModule K A] [FiniteDimensional K A]
    {n : ℕ} (hn : Module.finrank K A = n) :
    ∃ p : dialgebraLocus K n,
      Nonempty (DialgebraEquiv K A (ofDialgebraLocus p.val p.property).Carrier) :=
  exists_mem_dialgebraLocus_nonempty_dialgebraEquiv_of_linearEquiv
    (LinearEquiv.ofFinrankEq A (Fin n → K) (hn.trans (Module.finrank_fin_fun (R := K)).symm))
end DialgebraOrbits
end Dialgebra

/-! ### 4. Positive and negative `[Nontrivial R]` witnesses on `LawSpace R 2` -/

namespace HomDialgebra
section Witnesses
variable {R : Type*} [CommRing R]

/-- Left structure constants on `Fin 2 → R` of Loday's projection dialgebra. -/
@[expose] def projLeftConsts : Fin 2 → Fin 2 → Fin 2 → R :=
  fun i j k ↦ if j = 0 ∧ i = k then 1 else 0

/-- Right structure constants on `Fin 2 → R` of Loday's projection dialgebra. -/
@[expose] def projRightConsts : Fin 2 → Fin 2 → Fin 2 → R :=
  fun i j k ↦ if i = 0 ∧ j = k then 1 else 0

/-- Canonical non-associative projection dialgebra law on `LawSpace R 2`. -/
@[expose] def projLaw : LawSpace R 2 := (projLeftConsts, projRightConsts, 1)

theorem projLaw_def : (projLaw : LawSpace R 2) = (projLeftConsts, projRightConsts, 1) := rfl

/-- `projLaw` belongs to `homDialgebraLocus R 2`. -/
theorem projLaw_mem_homDialgebraLocus : (projLaw : LawSpace R 2) ∈ homDialgebraLocus R 2 := by
  rw [projLaw_def, mem_homDialgebraLocus_iff_poly]; intro i j k r
  simp only [Fin.sum_univ_two, Matrix.one_apply, projLeftConsts, projRightConsts]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases r <;> simp

/-- `projLaw` belongs to `multHomDialgebraLocus R 2`. -/
theorem projLaw_mem_multHomDialgebraLocus :
    (projLaw : LawSpace R 2) ∈ multHomDialgebraLocus R 2 := by
  refine ⟨projLaw_mem_homDialgebraLocus, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> simp [projLaw_def]

/-- Over a nontrivial commutative ring $R$, `projLaw.1 ≠ projLaw.2.1`. -/
theorem projLaw_left_ne_right [Nontrivial R] :
    (projLaw : LawSpace R 2).1 ≠ (projLaw : LawSpace R 2).2.1 := by
  intro h; have h101 := congrFun (congrFun (congrFun h 1) 0) 1
  simp [projLaw_def, projLeftConsts, projRightConsts] at h101

/-- Canonical `DialgebraEquiv` identifying the dialgebra realization of `projLaw` with
`DiassocWitness R`. -/
def projLawCarrierEquiv :
    DialgebraEquiv R
      (Dialgebra.ofDialgebraLocus (R := R) (projLeftConsts, projRightConsts)
        projLaw_mem_homDialgebraLocus).Carrier
      (DiassocWitness R) where
  toFun x := DiassocWitness.of (Dialgebra.Carrier.toInner x)
  invFun x := Dialgebra.Carrier.of _ (DiassocWitness.toInner x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_dashv' x y := funext fun k ↦ by
    change (∑ i : Fin 2, ∑ j : Fin 2, x.toInner i * y.toInner j * projLeftConsts i j k) =
      x.toInner k * y.toInner 0
    simp only [Fin.sum_univ_two, projLeftConsts]
    fin_cases k <;> simp
  map_vdash' x y := funext fun k ↦ by
    change (∑ i : Fin 2, ∑ j : Fin 2, x.toInner i * y.toInner j * projRightConsts i j k) =
      x.toInner 0 * y.toInner k
    simp only [Fin.sum_univ_two, projRightConsts]
    fin_cases k <;> simp

@[simp] theorem projLawCarrierEquiv_apply
    (x : (Dialgebra.ofDialgebraLocus (R := R) (projLeftConsts, projRightConsts)
      projLaw_mem_homDialgebraLocus).Carrier) :
    projLawCarrierEquiv x = DiassocWitness.of (Dialgebra.Carrier.toInner x) := by rfl

/-- Coordinate-swapping involution matrix in $\mathrm{GL}_2(R)$ exchanging $e_0$ and $e_1$. -/
def swapGL2 : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of fun i j : Fin 2 ↦ if i ≠ j then 1 else 0
  inv := Matrix.of fun i j : Fin 2 ↦ if i ≠ j then 1 else 0
  val_inv := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp

/-- Over a nontrivial commutative ring $R$, `swapGL2` moves `projLaw` to a distinct point in its
$\mathrm{GL}_2(R)$-orbit. -/
theorem actLaw_swapGL2_projLaw_ne [Nontrivial R] :
    actLaw (swapGL2 : Matrix.GeneralLinearGroup (Fin 2) R) projLaw ≠ projLaw := by
  intro h; have h000 := congrFun (congrFun (congrFun (congrArg Prod.fst h) 0) 0) 0
  change (∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin 2,
    (if (0 : Fin 2) ≠ r then (1 : R) else 0) * (if p ≠ 0 then 1 else 0) *
      (if q ≠ 0 then 1 else 0) * projLeftConsts p q r) = projLeftConsts 0 0 0 at h000
  simp [Fin.sum_univ_two, projLeftConsts] at h000

/-- Nilpotent Hom-dialgebra law on `LawSpace R 2` satisfying the five Hom-dialgebra axioms without
being multiplicative. -/
@[expose] def nonMultNilLaw : LawSpace R 2 :=
  (fun i j k ↦ if i = 0 ∧ j = 0 ∧ k = 1 then 1 else 0, 0,
    Matrix.of fun j i ↦ if j = 0 ∧ i = 0 then 1 else 0)

/-- `nonMultNilLaw` belongs to `homDialgebraLocus R 2`. -/
theorem nonMultNilLaw_mem_homDialgebraLocus :
    (nonMultNilLaw : LawSpace R 2) ∈ homDialgebraLocus R 2 := by
  rw [nonMultNilLaw, mem_homDialgebraLocus_iff_poly]; intro i j k r
  simp only [Fin.sum_univ_two, Matrix.of_apply, Pi.zero_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases r <;> simp

/-- Over any nontrivial commutative ring $R$, `nonMultNilLaw` lies outside
`multHomDialgebraLocus R 2`. -/
theorem nonMultNilLaw_notMem_multHomDialgebraLocus [Nontrivial R] :
    (nonMultNilLaw : LawSpace R 2) ∉ multHomDialgebraLocus R 2 := by
  rw [nonMultNilLaw, mem_multHomDialgebraLocus_iff_poly]; rintro ⟨_, hM⟩
  have h001 := (hM 0 0 1).1; simp [Fin.sum_univ_two] at h001

/-- Over any nontrivial commutative ring $R$, `multHomDialgebraLocus R 2` is a strict subset of
`homDialgebraLocus R 2`. -/
theorem multHomDialgebraLocus_ssubset_homDialgebraLocus [Nontrivial R] :
    multHomDialgebraLocus R 2 ⊂ homDialgebraLocus R 2 :=
  Set.ssubset_iff_subset_ne.mpr ⟨multHomDialgebraLocus_subset_homDialgebraLocus 2, fun hEq ↦
    nonMultNilLaw_notMem_multHomDialgebraLocus (hEq ▸ nonMultNilLaw_mem_homDialgebraLocus)⟩

/-- Coordinate-swapped non-diassociative triple on `LawSpace R 2`. -/
@[expose] def swapLaw : LawSpace R 2 :=
  (fun i j k ↦ if i = j ∧ i ≠ k then 1 else 0, fun i j k ↦ if i = j ∧ i ≠ k then 1 else 0, 1)

/-- Over any nontrivial commutative ring $R$, `swapLaw` lies outside `homDialgebraLocus R 2`. -/
theorem swapLaw_notMem_homDialgebraLocus [Nontrivial R] :
    (swapLaw : LawSpace R 2) ∉ homDialgebraLocus R 2 := by
  rw [swapLaw, mem_homDialgebraLocus_iff_poly]; intro h
  have h0111 := (h 0 1 1 1).1; simp [Fin.sum_univ_two, Matrix.one_apply] at h0111
end Witnesses
end HomDialgebra

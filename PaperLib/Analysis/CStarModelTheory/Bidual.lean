module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Bidual of a C*-Algebra, Completely Positive Maps, and Weak-* Ultralimits

This module develops the Banach-space bidual $A^{**}$ of a complex normed space or unital
C*-algebra $A$, the $2 \times 2$ Kadison–Schwarz matrix positivity criterion, unital and
contractive completely positive maps between unital C*-algebras (`UCPMap`, `CCPMap`) bridging
directly to Mathlib's `CompletelyPositiveMap`, matrix positivity on $M_k(A^{**})$ by duality
with positive linear functionals on $M_k(A)$, and unital completely positive maps into the bidual
(`UCPBidualMap`) together with normal composition and Banach–Alaoglu weak-* ultralimits.

## Main declarations
- `CStarAlgebra.Bidual`, `CStarAlgebra.WeakBidual`, `CStarAlgebra.evalBidual`,
  `CStarAlgebra.dualMap`, `CStarAlgebra.bidualMap`: Banach double dual, weak-* topology,
  canonical isometric embedding, transpose, and double transpose.
- `CStarAlgebra.cstarMatrix_complex_nonneg_iff_posSemidef`, `CStarAlgebra.cstarMatrix_diag_nonneg`,
  `CStarAlgebra.twoByTwoContraction`, `CStarAlgebra.twoByTwoContraction_nonneg_iff_norm_le_one`:
  positivity of complex C*-matrices via `Matrix.PosSemidef`, diagonal positivity, and the
  $2 \times 2$ matrix contraction criterion.
- `CStarAlgebra.UCPMap`, `CStarAlgebra.UCPMap.norm_apply_le`,
  `CStarAlgebra.UCPMap.toCompletelyPositiveMap`, `CStarAlgebra.UCPMap.ofCompletelyPositiveMap`:
  unital completely positive maps without a redundant contractivity field, proving contractivity
  from $2$-positivity.
- `CStarAlgebra.CCPMap`: contractive completely positive maps.
- `CStarAlgebra.cstarMatrixSingle`, `CStarAlgebra.matrixEntryFunctional`,
  `CStarAlgebra.IsMatrixPositive`: matrix positivity on $M_k(A^{**})$.
- `CStarAlgebra.UCPBidualMap`, `CStarAlgebra.UCPBidualMap.compUCP`,
  `CStarAlgebra.UCPBidualMap.compUCPMap`, `CStarAlgebra.UCPBidualMap.ultralimit`:
  unital completely positive maps $B \to A^{**}$, normal composition, and pointwise weak-*
  ultralimits via Banach–Alaoglu compactness (`WeakDual.isCompact_closedBall`).
-/

@[expose] public section

open scoped ComplexOrder CStarAlgebra NNReal
open Filter Topology

namespace CStarAlgebra

/-! ### 1. Banach-space bidual and weak-* topology -/

section BidualBasic

/-- The Banach double dual $A^{**} = (A^*)^*$ of a complex normed space $A$. -/
abbrev Bidual (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A] : Type _ :=
  StrongDual ℂ (StrongDual ℂ A)

/-- The bidual $A^{**}$ equipped with the weak-* (ultraweak) topology. -/
abbrev WeakBidual (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A] : Type _ :=
  WeakDual ℂ (StrongDual ℂ A)

/-- The canonical bounded linear embedding of a complex normed space $A$ into its bidual
$A^{**}$. -/
noncomputable def evalBidual (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A] :
    A →L[ℂ] Bidual A :=
  NormedSpace.inclusionInDoubleDual ℂ A

variable {A B C : Type*}
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]

@[simp] lemma evalBidual_apply (a : A) (f : StrongDual ℂ A) : evalBidual A a f = f a := rfl

@[simp] lemma evalBidual_norm (a : A) : ‖evalBidual A a‖ = ‖a‖ :=
  (NormedSpace.inclusionInDoubleDualLi ℂ).norm_map a

/-- The canonical embedding `evalBidual A` is injective. -/
lemma evalBidual_injective : Function.Injective (evalBidual A) :=
  (NormedSpace.inclusionInDoubleDualLi (E := A) ℂ).injective

lemma evalBidual_inj {a₁ a₂ : A} : evalBidual A a₁ = evalBidual A a₂ ↔ a₁ = a₂ :=
  evalBidual_injective.eq_iff

lemma opNorm_evalBidual_le_one : ‖evalBidual A‖ ≤ 1 :=
  NormedSpace.inclusionInDoubleDual_norm_le ℂ A

/-- The Banach-space transpose (adjoint) $T^* : B^* \to A^*$ of a continuous linear map
$T : A \to B$. -/
noncomputable def dualMap (T : A →L[ℂ] B) : StrongDual ℂ B →L[ℂ] StrongDual ℂ A :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.comp T
      map_add' := fun f g ↦ by ext a; simp
      map_smul' := fun c f ↦ by ext a; simp }
    ‖T‖ fun f ↦ by simpa [mul_comm] using f.opNorm_comp_le T

@[simp] lemma dualMap_apply (T : A →L[ℂ] B) (f : StrongDual ℂ B) (a : A) :
    dualMap T f a = f (T a) := rfl

lemma opNorm_dualMap_le (T : A →L[ℂ] B) : ‖dualMap T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

/-- The double transpose $T^{**} : A^{**} \to B^{**}$ of a continuous linear map $T : A \to B$. -/
noncomputable def bidualMap (T : A →L[ℂ] B) : Bidual A →L[ℂ] Bidual B := dualMap (dualMap T)

@[simp] lemma bidualMap_apply (T : A →L[ℂ] B) (Φ : Bidual A) (f : StrongDual ℂ B) :
    bidualMap T Φ f = Φ (f.comp T) := rfl

@[simp] lemma bidualMap_evalBidual (T : A →L[ℂ] B) (a : A) :
    bidualMap T (evalBidual A a) = evalBidual B (T a) := by ext f; rfl

lemma opNorm_bidualMap_le (T : A →L[ℂ] B) : ‖bidualMap T‖ ≤ ‖T‖ :=
  (opNorm_dualMap_le (dualMap T)).trans (opNorm_dualMap_le T)

@[simp] lemma bidualMap_comp (S : B →L[ℂ] C) (T : A →L[ℂ] B) :
    bidualMap (S.comp T) = (bidualMap S).comp (bidualMap T) := by ext Φ f; rfl

@[simp] lemma bidualMap_id :
    bidualMap (ContinuousLinearMap.id ℂ A) = ContinuousLinearMap.id ℂ (Bidual A) := by ext Φ f; rfl

end BidualBasic

/-! ### 2. C*-matrix positivity helpers and $2 \times 2$ Kadison–Schwarz criterion -/

section CStarMatrixHelpers

private lemma partialOrder_eq_of_starOrderedRing {R : Type*} [NonUnitalRing R] [StarRing R]
    (o₁ o₂ : PartialOrder R) (h₁ : @StarOrderedRing R _ o₁ _) (h₂ : @StarOrderedRing R _ o₂ _) :
    o₁ = o₂ := by
  refine PartialOrder.ext fun x y ↦ ?_
  rw [@StarOrderedRing.le_iff R _ o₁ _ h₁, @StarOrderedRing.le_iff R _ o₂ _ h₂]

private lemma starRingHom_map_nonneg {R S : Type*} [NonUnitalRing R] [StarRing R]
    [PartialOrder R] [StarOrderedRing R] [NonUnitalRing S] [StarRing S]
    [PartialOrder S] [StarOrderedRing S] (f : R →⋆ₙ+* S) {x : R} (hx : 0 ≤ x) :
    0 ≤ f x := by
  rw [StarOrderedRing.nonneg_iff] at hx ⊢
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨s, rfl⟩
    exact AddSubmonoid.subset_closure ⟨f s, by rw [map_mul, map_star]⟩
  | zero => rw [map_zero]; exact AddSubmonoid.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact AddSubmonoid.add_mem _ hy hz

/-- A complex C*-matrix $M \in M_k(\mathbb{C})$ is positive in the C*-algebra order if and only if
its underlying matrix is positive semidefinite. -/
lemma cstarMatrix_complex_nonneg_iff_posSemidef {k : ℕ} (M : CStarMatrix (Fin k) (Fin k) ℂ) :
    0 ≤ M ↔ (CStarMatrix.ofMatrix.symm M).PosSemidef := by
  open scoped MatrixOrder in
  rw [← Matrix.nonneg_iff_posSemidef]
  let e : Matrix (Fin k) (Fin k) ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ :=
    CStarMatrix.ofMatrixStarAlgEquiv
  exact ⟨fun hM ↦ starRingHom_map_nonneg e.symm.toNonUnitalStarRingHom hM,
    fun hM ↦ starRingHom_map_nonneg e.toNonUnitalStarRingHom hM⟩

/-- Every diagonal entry of a positive C*-matrix is nonnegative. -/
lemma cstarMatrix_diag_nonneg {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {k : ℕ}
    {M : CStarMatrix (Fin k) (Fin k) A} (hM : 0 ≤ M) (i : Fin k) :
    0 ≤ M i i := by
  rw [StarOrderedRing.nonneg_iff] at hM
  induction hM using AddSubmonoid.closure_induction with
  | mem X hX =>
    rcases hX with ⟨S, rfl⟩
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply]
    exact Finset.sum_nonneg fun r _ ↦ star_mul_self_nonneg (S r i)
  | zero => simp
  | add X Y _ _ hX hY => exact add_nonneg hX hY

/-- The $2 \times 2$ Hermitian block matrix $\begin{pmatrix} 1 & a \\ a^* & 1 \end{pmatrix}$ in
`CStarMatrix (Fin 2) (Fin 2) A`. -/
def twoByTwoContraction {A : Type*} [One A] [Star A] (a : A) :
    CStarMatrix (Fin 2) (Fin 2) A :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => a
    | 1, 0 => star a
    | 1, 1 => 1)

@[simp] lemma twoByTwoContraction_00 {A : Type*} [One A] [Star A] (a : A) :
    twoByTwoContraction a 0 0 = 1 := rfl

@[simp] lemma twoByTwoContraction_01 {A : Type*} [One A] [Star A] (a : A) :
    twoByTwoContraction a 0 1 = a := rfl

@[simp] lemma twoByTwoContraction_10 {A : Type*} [One A] [Star A] (a : A) :
    twoByTwoContraction a 1 0 = star a := rfl

@[simp] lemma twoByTwoContraction_11 {A : Type*} [One A] [Star A] (a : A) :
    twoByTwoContraction a 1 1 = 1 := rfl

/-- If `‖a‖ ≤ 1` in a unital C*-algebra $A$, then the $2 \times 2$ matrix
$\begin{pmatrix} 1 & a \\ a^* & 1 \end{pmatrix}$ is positive in $M_2(A)$. -/
lemma twoByTwoContraction_nonneg_of_norm_le_one {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a : A} (ha : ‖a‖ ≤ 1) :
    0 ≤ twoByTwoContraction a := by
  have hnorm : ‖star a * a‖ ≤ 1 := by
    rw [CStarRing.norm_star_mul_self]
    exact (mul_le_of_le_one_left (norm_nonneg a) ha).trans ha
  have hsub : 0 ≤ (1 : A) - star a * a := sub_nonneg.mpr <|
    (CStarAlgebra.norm_le_one_iff_of_nonneg (star a * a) (star_mul_self_nonneg a)).mp hnorm
  obtain ⟨s, hs_sa, -, hs_mul⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
      (.of_nonneg hsub) (.nnreal_of_nonneg hsub)
  let X : CStarMatrix (Fin 2) (Fin 2) A :=
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦
      match i, j with | 0, 0 => 1 | 0, 1 => a | 1, 0 => 0 | 1, 1 => s)
  have hfac : twoByTwoContraction a = star X * X := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two,
        hs_sa.star_eq, hs_mul]
  rw [hfac]
  exact star_mul_self_nonneg X

/-- If $\begin{pmatrix} 1 & b \\ b^* & 1 \end{pmatrix} \ge 0$ in $M_2(B)$, then $b^* b \le 1$. -/
lemma star_mul_self_le_one_of_twoByTwoContraction_nonneg {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {b : B} (hb : 0 ≤ twoByTwoContraction b) :
    star b * b ≤ 1 := by
  let X : CStarMatrix (Fin 2) (Fin 2) B :=
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦
      match i, j with | 0, 0 => -b | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 0)
  have hdiag : 0 ≤ (star X * twoByTwoContraction b * X) 0 0 :=
    cstarMatrix_diag_nonneg (star_left_conjugate_nonneg hb X) 0
  have hval : (star X * twoByTwoContraction b * X) 0 0 = 1 - star b * b := by
    simp [X, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two, sub_eq_add_neg,
      add_comm]
  rw [hval] at hdiag
  exact sub_nonneg.mp hdiag

/-- If $\begin{pmatrix} 1 & b \\ b^* & 1 \end{pmatrix} \ge 0$ in $M_2(B)$, then $\|b\| \le 1$. -/
lemma norm_le_one_of_twoByTwoContraction_nonneg {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {b : B} (hb : 0 ≤ twoByTwoContraction b) :
    ‖b‖ ≤ 1 := by
  have hnorm : ‖star b * b‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg (star b * b) (star_mul_self_nonneg b)).mpr
      (star_mul_self_le_one_of_twoByTwoContraction_nonneg hb)
  rw [CStarRing.norm_star_mul_self, ← sq] at hnorm
  exact (sq_le_one_iff₀ (norm_nonneg b)).mp hnorm

/-- In a unital C*-algebra, $\begin{pmatrix} 1 & a \\ a^* & 1 \end{pmatrix} \ge 0$ if and only if
$\|a\| \le 1$. -/
lemma twoByTwoContraction_nonneg_iff_norm_le_one {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a : A} :
    0 ≤ twoByTwoContraction a ↔ ‖a‖ ≤ 1 :=
  ⟨norm_le_one_of_twoByTwoContraction_nonneg, twoByTwoContraction_nonneg_of_norm_le_one⟩

end CStarMatrixHelpers

/-! ### 3. Unital and contractive completely positive maps (`UCPMap`, `CCPMap`) -/

section UCPAndCCP

/-- A unital completely positive (u.c.p.) map between unital C*-algebras $A$ and $B$.
Contractivity ($\|\varphi(a)\| \le \|a\|$) is deduced from $2$-positivity rather than stored as a
redundant field. -/
structure UCPMap (A B : Type*) [CStarAlgebra A] [CStarAlgebra B] extends A →ₗ[ℂ] B where
  /-- A unital completely positive map preserves the multiplicative identity. -/
  map_one' : toLinearMap 1 = 1
  /-- Entrywise application preserves matrix positivity for every $k \in \mathbb{N}$. -/
  map_cstarMatrix_nonneg' :
    ∀ [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
      (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A), 0 ≤ M → 0 ≤ M.map toLinearMap

namespace UCPMap

variable {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]

/-- `FunLike` instance for `UCPMap A B`. -/
instance instFunLike : FunLike (UCPMap A B) A B where
  coe φ := φ.toLinearMap
  coe_injective φ ψ h := by cases φ; cases ψ; congr; exact DFunLike.coe_injective h

/-- `LinearMapClass` instance for `UCPMap A B`. -/
instance instLinearMapClass : LinearMapClass (UCPMap A B) ℂ A B where
  map_add φ := map_add φ.toLinearMap
  map_smulₛₗ φ := map_smulₛₗ φ.toLinearMap

/-- `OneHomClass` instance for `UCPMap A B`. -/
instance instOneHomClass : OneHomClass (UCPMap A B) A B where
  map_one φ := φ.map_one'

@[simp] lemma coe_toLinearMap (φ : UCPMap A B) : ⇑φ.toLinearMap = φ := rfl

@[simp] lemma toLinearMap_apply (φ : UCPMap A B) (a : A) : φ.toLinearMap a = φ a := rfl

@[simp] lemma map_one (φ : UCPMap A B) : φ 1 = 1 := φ.map_one'

@[ext]
lemma ext {φ ψ : UCPMap A B} (h : ∀ a : A, φ a = ψ a) : φ = ψ := DFunLike.ext φ ψ h

lemma map_cstarMatrix_nonneg [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B] (φ : UCPMap A B)
    (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A) (hM : 0 ≤ M) :
    0 ≤ M.map φ :=
  φ.map_cstarMatrix_nonneg' k M hM

/-- Reinterpret a `UCPMap A B` as a Mathlib `CompletelyPositiveMap`. -/
def toCompletelyPositiveMap [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B] (φ : UCPMap A B) : A →CP B where
  toLinearMap := φ.toLinearMap
  map_cstarMatrix_nonneg' k M hM := φ.map_cstarMatrix_nonneg' k M hM

@[simp] lemma toCompletelyPositiveMap_apply [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B] (φ : UCPMap A B) (a : A) :
    φ.toCompletelyPositiveMap a = φ a := rfl

/-- Construct a `UCPMap A B` from a unital Mathlib `CompletelyPositiveMap`. -/
def ofCompletelyPositiveMap [oA : PartialOrder A] [sA : StarOrderedRing A]
    [oB : PartialOrder B] [sB : StarOrderedRing B] (φ : A →CP B) (h1 : φ 1 = 1) : UCPMap A B where
  toLinearMap := φ.toLinearMap
  map_one' := h1
  map_cstarMatrix_nonneg' := fun {oA' sA' oB' sB'} k M hM ↦ by
    obtain rfl := partialOrder_eq_of_starOrderedRing oA oA' sA sA'
    obtain rfl := partialOrder_eq_of_starOrderedRing oB oB' sB sB'
    exact φ.map_cstarMatrix_nonneg' k M hM

@[simp] lemma ofCompletelyPositiveMap_apply [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B] (φ : A →CP B) (h1 : φ 1 = 1) (a : A) :
    ofCompletelyPositiveMap φ h1 a = φ a := rfl

/-- `CompletelyPositiveMapClass` instance for `UCPMap A B`. -/
instance instCompletelyPositiveMapClass [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B] :
    CompletelyPositiveMapClass (UCPMap A B) A B where
  map_cstarMatrix_nonneg' φ := φ.map_cstarMatrix_nonneg

/-- Every unital completely positive map is positive. -/
lemma map_nonneg [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B] (φ : UCPMap A B) {a : A} (ha : 0 ≤ a) :
    0 ≤ φ a :=
  _root_.map_nonneg φ.toCompletelyPositiveMap ha

/-- Every unital completely positive map preserves the involution `star`. -/
lemma map_star (φ : UCPMap A B) (a : A) : φ (star a) = star (φ a) := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  let _ := CStarAlgebra.spectralOrder B
  let _ := CStarAlgebra.spectralOrderedRing B
  exact StarHomClass.map_star φ.toCompletelyPositiveMap a

/-- `StarHomClass` instance for `UCPMap A B`. -/
instance instStarHomClass : StarHomClass (UCPMap A B) A B where
  map_star := map_star

/-- Every unital completely positive map between unital C*-algebras is contractive. -/
theorem norm_apply_le (φ : UCPMap A B) (a : A) : ‖φ a‖ ≤ ‖a‖ := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  let _ := CStarAlgebra.spectralOrder B
  let _ := CStarAlgebra.spectralOrderedRing B
  by_cases ha : a = 0
  · simp [ha]
  · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let u : A := (‖a‖⁻¹ : ℂ) • a
    have hu_norm : ‖u‖ ≤ 1 := by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hMφ : 0 ≤ (twoByTwoContraction u).map φ :=
      φ.map_cstarMatrix_nonneg 2 _ (twoByTwoContraction_nonneg_of_norm_le_one hu_norm)
    have heq : (twoByTwoContraction u).map φ = twoByTwoContraction (φ u) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [φ.map_one, φ.map_star]
    rw [heq] at hMφ
    have hmul : ‖a‖⁻¹ * ‖φ a‖ ≤ 1 := by
      simpa [u, map_smul, norm_smul] using norm_le_one_of_twoByTwoContraction_nonneg hMφ
    exact ((inv_mul_le_iff₀ hpos).mp hmul).trans (by simp)

/-- Bundle a `UCPMap A B` as a continuous linear map of operator norm at most $1$. -/
noncomputable def toContinuousLinearMap (φ : UCPMap A B) : A →L[ℂ] B :=
  φ.toLinearMap.mkContinuous 1 fun a ↦ by simpa using φ.norm_apply_le a

@[simp] lemma toContinuousLinearMap_apply (φ : UCPMap A B) (a : A) :
    φ.toContinuousLinearMap a = φ a := rfl

lemma opNorm_toContinuousLinearMap_le_one (φ : UCPMap A B) : ‖φ.toContinuousLinearMap‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le φ.toLinearMap zero_le_one _

/-- Every unital $*$-algebra homomorphism $f : A \to B$ induces a `UCPMap A B`. -/
def ofStarAlgHom (f : A →⋆ₐ[ℂ] B) : UCPMap A B where
  toLinearMap := f.toLinearMap
  map_one' := _root_.map_one f
  map_cstarMatrix_nonneg' k M hM :=
    CompletelyPositiveMapClass.map_cstarMatrix_nonneg' f k M hM

@[simp] lemma ofStarAlgHom_apply (f : A →⋆ₐ[ℂ] B) (a : A) : ofStarAlgHom f a = f a := rfl

variable (A) in
/-- The identity map on a unital C*-algebra $A$ as a `UCPMap A A`. -/
def id : UCPMap A A := ofStarAlgHom (StarAlgHom.id ℂ A)

@[simp] lemma id_apply (a : A) : UCPMap.id A a = a := rfl

/-- Composition of unital completely positive maps `ψ : UCPMap B C` and `φ : UCPMap A B`. -/
noncomputable def comp (ψ : UCPMap B C) (φ : UCPMap A B) : UCPMap A C where
  toLinearMap := ψ.toLinearMap.comp φ.toLinearMap
  map_one' := by simp
  map_cstarMatrix_nonneg' k M hM := by
    let _ := CStarAlgebra.spectralOrder B
    let _ := CStarAlgebra.spectralOrderedRing B
    have hmap : M.map (ψ.toLinearMap.comp φ.toLinearMap) = (M.map φ).map ψ := by ext i j; rfl
    rw [hmap]
    exact ψ.map_cstarMatrix_nonneg k (M.map φ) (φ.map_cstarMatrix_nonneg k M hM)

@[simp] lemma comp_apply (ψ : UCPMap B C) (φ : UCPMap A B) (a : A) : ψ.comp φ a = ψ (φ a) := rfl

@[simp] lemma comp_id (φ : UCPMap A B) : φ.comp (UCPMap.id A) = φ := by ext a; rfl

@[simp] lemma id_comp (φ : UCPMap A B) : (UCPMap.id B).comp φ = φ := by ext a; rfl

lemma comp_assoc {D : Type*} [CStarAlgebra D]
    (χ : UCPMap C D) (ψ : UCPMap B C) (φ : UCPMap A B) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext a; rfl

end UCPMap

/-- A contractive completely positive (c.c.p.) map between unital C*-algebras $A$ and $B$. -/
structure CCPMap (A B : Type*) [CStarAlgebra A] [CStarAlgebra B] extends A →L[ℂ] B where
  /-- A contractive completely positive map satisfies $\|\varphi(a)\| \le \|a\|$. -/
  norm_apply_le' : ∀ a : A, ‖toContinuousLinearMap a‖ ≤ ‖a‖
  /-- Entrywise application preserves matrix positivity for every $k \in \mathbb{N}$. -/
  map_cstarMatrix_nonneg' :
    ∀ [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
      (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A), 0 ≤ M → 0 ≤ M.map toContinuousLinearMap

namespace CCPMap

variable {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]

/-- `FunLike` instance for `CCPMap A B`. -/
instance instFunLike : FunLike (CCPMap A B) A B where
  coe φ := φ.toContinuousLinearMap
  coe_injective φ ψ h := by cases φ; cases ψ; congr; exact DFunLike.coe_injective h

/-- `ContinuousLinearMapClass` instance for `CCPMap A B`. -/
instance instContinuousLinearMapClass : ContinuousLinearMapClass (CCPMap A B) ℂ A B where
  map_add φ := map_add φ.toContinuousLinearMap
  map_smulₛₗ φ := map_smulₛₗ φ.toContinuousLinearMap
  map_continuous φ := φ.toContinuousLinearMap.continuous

@[simp] lemma coe_toContinuousLinearMap (φ : CCPMap A B) : ⇑φ.toContinuousLinearMap = φ := rfl

@[simp] lemma toContinuousLinearMap_apply (φ : CCPMap A B) (a : A) :
    φ.toContinuousLinearMap a = φ a := rfl

@[ext] lemma ext {φ ψ : CCPMap A B} (h : ∀ a : A, φ a = ψ a) : φ = ψ := DFunLike.ext φ ψ h

lemma norm_apply_le (φ : CCPMap A B) (a : A) : ‖φ a‖ ≤ ‖a‖ := φ.norm_apply_le' a

lemma opNorm_toContinuousLinearMap_le_one (φ : CCPMap A B) : ‖φ.toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by simpa using φ.norm_apply_le a

lemma map_cstarMatrix_nonneg [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B] (φ : CCPMap A B)
    (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A) (hM : 0 ≤ M) :
    0 ≤ M.map φ := φ.map_cstarMatrix_nonneg' k M hM

/-- Reinterpret a `CCPMap A B` as a Mathlib `CompletelyPositiveMap`. -/
def toCompletelyPositiveMap [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B] (φ : CCPMap A B) : A →CP B where
  toLinearMap := φ.toContinuousLinearMap.toLinearMap
  map_cstarMatrix_nonneg' k M hM := φ.map_cstarMatrix_nonneg' k M hM

variable (A B) in
/-- The zero map between unital C*-algebras as a `CCPMap A B`. -/
noncomputable def zero : CCPMap A B where
  toContinuousLinearMap := 0
  norm_apply_le' a := by simp
  map_cstarMatrix_nonneg' k M _ := by
    have hzero : M.map (0 : A →L[ℂ] B) = 0 := by ext i j; simp
    rw [hzero]

@[simp] lemma zero_apply (a : A) : CCPMap.zero A B a = 0 := rfl

variable (A) in
/-- The identity map on a unital C*-algebra $A$ as a `CCPMap A A`. -/
noncomputable def id : CCPMap A A where
  toContinuousLinearMap := ContinuousLinearMap.id ℂ A
  norm_apply_le' _ := le_rfl
  map_cstarMatrix_nonneg' _ _ hM := by simpa using hM

@[simp] lemma id_apply (a : A) : CCPMap.id A a = a := rfl

/-- Composition of contractive completely positive maps `ψ : CCPMap B C` and `φ : CCPMap A B`. -/
noncomputable def comp (ψ : CCPMap B C) (φ : CCPMap A B) : CCPMap A C where
  toContinuousLinearMap := ψ.toContinuousLinearMap.comp φ.toContinuousLinearMap
  norm_apply_le' a := (ψ.norm_apply_le (φ a)).trans (φ.norm_apply_le a)
  map_cstarMatrix_nonneg' k M hM := by
    let _ := CStarAlgebra.spectralOrder B
    let _ := CStarAlgebra.spectralOrderedRing B
    have hmap : M.map (ψ.toContinuousLinearMap.comp φ.toContinuousLinearMap) =
        (M.map φ).map ψ := by ext i j; rfl
    rw [hmap]
    exact ψ.map_cstarMatrix_nonneg k (M.map φ) (φ.map_cstarMatrix_nonneg k M hM)

@[simp] lemma comp_apply (ψ : CCPMap B C) (φ : CCPMap A B) (a : A) : ψ.comp φ a = ψ (φ a) := rfl

end CCPMap

/-- View any `UCPMap A B` as a `CCPMap A B`. -/
noncomputable def UCPMap.toCCPMap {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : UCPMap A B) : CCPMap A B where
  toContinuousLinearMap := φ.toContinuousLinearMap
  norm_apply_le' := φ.norm_apply_le
  map_cstarMatrix_nonneg' k M hM := φ.map_cstarMatrix_nonneg k M hM

@[simp] lemma UCPMap.toCCPMap_apply {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : UCPMap A B) (a : A) : φ.toCCPMap a = φ a := rfl

/-- Every unital $*$-algebra homomorphism $f : A \to B$ induces a `CCPMap A B`. -/
noncomputable def CCPMap.ofStarAlgHom {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) : CCPMap A B := (UCPMap.ofStarAlgHom f).toCCPMap

@[simp] lemma CCPMap.ofStarAlgHom_apply {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) (a : A) : CCPMap.ofStarAlgHom f a = f a := rfl

end UCPAndCCP

/-! ### 4. Matrix positivity on `Bidual A` and `UCPBidualMap` -/

section MatrixPositivity

variable {A C : Type*} [CStarAlgebra A] [CStarAlgebra C]

/-- The continuous linear map inserting $a \in A$ into the $(i, j)$ entry of a $k \times k$
C*-matrix over $A$ and $0$ elsewhere. -/
noncomputable def cstarMatrixSingle
    (k : ℕ) (i j : Fin k) : A →L[ℂ] CStarMatrix (Fin k) (Fin k) A where
  toFun a := CStarMatrix.ofMatrix (Matrix.of fun r s ↦ if r = i ∧ s = j then a else 0)
  map_add' a₁ a₂ := by
    ext r s
    simp only [CStarMatrix.add_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    split_ifs <;> simp
  map_smul' c a := by
    ext r s
    simp only [CStarMatrix.smul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      RingHom.id_apply]
    split_ifs <;> simp
  cont := by
    refine continuous_pi fun r ↦ continuous_pi fun s ↦ ?_
    change Continuous fun a : A ↦ if r = i ∧ s = j then a else 0
    split_ifs
    · exact continuous_id
    · exact continuous_const

@[simp] lemma cstarMatrixSingle_apply
    (k : ℕ) (i j r s : Fin k) (a : A) :
    cstarMatrixSingle k i j a r s = if r = i ∧ s = j then a else 0 := rfl

/-- Every matrix $M \in M_k(A)$ decomposes as the sum of its single-entry matrices. -/
lemma sum_cstarMatrixSingle
    (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A) :
    (∑ i : Fin k, ∑ j : Fin k, cstarMatrixSingle k i j (M i j)) = M := by
  ext r s
  let evalRS : CStarMatrix (Fin k) (Fin k) A →+ A :=
    { toFun := fun N ↦ N r s, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hsum (G : Fin k → CStarMatrix (Fin k) (Fin k) A) :
      (∑ i : Fin k, G i) r s = ∑ i : Fin k, G i r s := map_sum evalRS G Finset.univ
  rw [hsum]
  simp_rw [hsum, cstarMatrixSingle_apply]
  rw [Fintype.sum_eq_single r, Fintype.sum_eq_single s]
  · simp
  · intro j hj; simp [Ne.symm hj]
  · intro i hi; simp [Ne.symm hi]

/-- The $(i, j)$ entry continuous linear functional $A \to \mathbb{C}$ extracted from a positive
linear functional $F : M_k(A) \to \mathbb{C}$. -/
noncomputable def matrixEntryFunctional [PartialOrder A] [StarOrderedRing A]
    {k : ℕ} (F : CStarMatrix (Fin k) (Fin k) A →ₚ[ℂ] ℂ) (i j : Fin k) :
    StrongDual ℂ A :=
  (⟨F.toLinearMap, map_continuous F⟩ : StrongDual ℂ (CStarMatrix (Fin k) (Fin k) A)).comp
    (cstarMatrixSingle k i j)

@[simp] lemma matrixEntryFunctional_apply [PartialOrder A] [StarOrderedRing A]
    {k : ℕ} (F : CStarMatrix (Fin k) (Fin k) A →ₚ[ℂ] ℂ) (i j : Fin k) (a : A) :
    matrixEntryFunctional F i j a = F (cstarMatrixSingle k i j a) := rfl

/-- A matrix $X \in M_k(A^{**})$ is matrix-positive if it pairs nonnegatively with every positive
linear functional $F : M_k(A) \to \mathbb{C}$. -/
def IsMatrixPositive (k : ℕ) (X : CStarMatrix (Fin k) (Fin k) (Bidual A)) : Prop :=
  ∀ ⦃_ : PartialOrder A⦄ [StarOrderedRing A] (F : CStarMatrix (Fin k) (Fin k) A →ₚ[ℂ] ℂ),
    0 ≤ ∑ i : Fin k, ∑ j : Fin k, X i j (matrixEntryFunctional F i j)

/-- Characterization of `IsMatrixPositive` using any fixed `StarOrderedRing` order on $A$. -/
lemma isMatrixPositive_iff [oA : PartialOrder A] [sA : StarOrderedRing A]
    {k : ℕ} {X : CStarMatrix (Fin k) (Fin k) (Bidual A)} :
    IsMatrixPositive k X ↔
      ∀ F : CStarMatrix (Fin k) (Fin k) A →ₚ[ℂ] ℂ,
        0 ≤ ∑ i : Fin k, ∑ j : Fin k, X i j (matrixEntryFunctional F i j) := by
  refine ⟨fun h F ↦ h F, fun h o s F ↦ ?_⟩
  obtain rfl := partialOrder_eq_of_starOrderedRing oA o sA s
  exact h F

lemma isMatrixPositive_zero (k : ℕ) : IsMatrixPositive (A := A) k 0 := by
  intro _ _ F; simp

lemma IsMatrixPositive.add {k : ℕ} {X Y : CStarMatrix (Fin k) (Fin k) (Bidual A)}
    (hX : IsMatrixPositive k X) (hY : IsMatrixPositive k Y) :
    IsMatrixPositive k (X + Y) := by
  intro _ _ F
  simp only [CStarMatrix.add_apply, add_apply, Finset.sum_add_distrib]
  exact add_nonneg (hX F) (hY F)

/-- Every positive matrix $M \in M_k(A)$ maps under `evalBidual A` to a matrix-positive element
of $M_k(A^{**})$. -/
lemma isMatrixPositive_map_evalBidual [PartialOrder A] [StarOrderedRing A]
    (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A) (hM : 0 ≤ M) :
    IsMatrixPositive k (M.map (evalBidual A)) := by
  rw [isMatrixPositive_iff]
  intro F
  have hsum :
      (∑ i : Fin k, ∑ j : Fin k,
        (M.map (evalBidual A)) i j (matrixEntryFunctional F i j)) = F M := by
    calc
      (∑ i : Fin k, ∑ j : Fin k, F (cstarMatrixSingle k i j (M i j))) =
          F (∑ i : Fin k, ∑ j : Fin k, cstarMatrixSingle k i j (M i j)) := by simp [map_sum]
      _ = F M := by rw [sum_cstarMatrixSingle]
  rw [hsum]
  exact F.map_nonneg hM

/-- The double transpose of a `UCPMap` preserves matrix positivity. -/
lemma IsMatrixPositive.map_bidualMap_ucp (φ : UCPMap C A) {k : ℕ}
    {X : CStarMatrix (Fin k) (Fin k) (Bidual C)} (hX : IsMatrixPositive k X) :
    IsMatrixPositive k (X.map (bidualMap φ.toContinuousLinearMap)) := by
  intro _ _ F
  let _ := CStarAlgebra.spectralOrder C
  let _ := CStarAlgebra.spectralOrderedRing C
  let mapPos : CStarMatrix (Fin k) (Fin k) C →ₚ[ℂ] CStarMatrix (Fin k) (Fin k) A :=
    PositiveLinearMap.mk₀ (CStarMatrix.mapₗ φ.toLinearMap) fun M hM ↦
      φ.map_cstarMatrix_nonneg k M hM
  let G : CStarMatrix (Fin k) (Fin k) C →ₚ[ℂ] ℂ := F.comp mapPos
  have hG (i j : Fin k) :
      matrixEntryFunctional G i j =
        (matrixEntryFunctional F i j).comp φ.toContinuousLinearMap := by
    ext c
    have hsingle : (cstarMatrixSingle k i j c).map φ = cstarMatrixSingle k i j (φ c) := by
      ext r s; simp only [CStarMatrix.map_apply, cstarMatrixSingle_apply]
      split_ifs
      · rfl
      · exact map_zero φ
    change F ((cstarMatrixSingle k i j c).map φ) = F (cstarMatrixSingle k i j (φ c))
    rw [hsingle]
  simpa only [CStarMatrix.map_apply, bidualMap_apply, hG] using hX G

/-- Non-vacuity witness for `IsMatrixPositive` on $\mathbb{C}$: $(1) \in M_1(\mathbb{C}^{**})$ is
matrix-positive. -/
lemma isMatrixPositive_one_complex :
    IsMatrixPositive 1 (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ evalBidual ℂ 1)) := by
  have h := isMatrixPositive_map_evalBidual 1 (1 : CStarMatrix (Fin 1) (Fin 1) ℂ) zero_le_one
  have heq : (1 : CStarMatrix (Fin 1) (Fin 1) ℂ).map (evalBidual ℂ) =
      CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ evalBidual ℂ 1) := by
    ext i j; fin_cases i; fin_cases j; rfl
  rwa [← heq]

/-- Non-tautology witness for `IsMatrixPositive` on $\mathbb{C}$: $(-1) \in M_1(\mathbb{C}^{**})$
is not matrix-positive. -/
lemma not_isMatrixPositive_neg_one_complex :
    ¬ IsMatrixPositive 1
        (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ -evalBidual ℂ 1)) := by
  intro h
  let e : CStarMatrix (Fin 1) (Fin 1) ℂ →⋆ₐ[ℂ] ℂ :=
    (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm.toStarAlgHom
  let F : CStarMatrix (Fin 1) (Fin 1) ℂ →ₚ[ℂ] ℂ := PositiveLinearMap.ofClass e
  have hF : F (cstarMatrixSingle 1 0 0 1) ≤ 0 := by simpa [Fin.sum_univ_one] using h F
  have h1 : F (cstarMatrixSingle 1 0 0 1) = 1 := rfl
  rw [h1] at hF
  exact (by simp [Complex.le_def] : ¬ (1 : ℂ) ≤ 0) hF

end MatrixPositivity

section UCPBidualMap

/-- A unital completely positive contractive map from a unital C*-algebra $B$ into the bidual
$A^{**}$ of a unital C*-algebra $A$. -/
structure UCPBidualMap (B A : Type*) [CStarAlgebra B] [CStarAlgebra A]
    extends B →L[ℂ] Bidual A where
  /-- A unital completely positive bidual map sends $1 \in B$ to $\widehat{1} \in A^{**}$. -/
  map_one' : toContinuousLinearMap 1 = evalBidual A 1
  /-- A unital completely positive bidual map is contractive ($\|\Phi(b)\| \le \|b\|$). -/
  norm_apply_le' : ∀ b : B, ‖toContinuousLinearMap b‖ ≤ ‖b‖
  /-- Entrywise application to any positive matrix over $B$ is matrix-positive over $A^{**}$. -/
  map_matrix_nonneg' :
    ∀ [PartialOrder B] [StarOrderedRing B] (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) B),
      0 ≤ M → IsMatrixPositive k (M.map toContinuousLinearMap)

namespace UCPBidualMap

variable {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]

/-- `FunLike` instance for `UCPBidualMap B A`. -/
instance instFunLike : FunLike (UCPBidualMap B A) B (Bidual A) where
  coe Φ := Φ.toContinuousLinearMap
  coe_injective Φ Ψ h := by cases Φ; cases Ψ; congr; exact DFunLike.coe_injective h

/-- `ContinuousLinearMapClass` instance for `UCPBidualMap B A`. -/
instance instContinuousLinearMapClass :
    ContinuousLinearMapClass (UCPBidualMap B A) ℂ B (Bidual A) where
  map_add Φ := map_add Φ.toContinuousLinearMap
  map_smulₛₗ Φ := map_smulₛₗ Φ.toContinuousLinearMap
  map_continuous Φ := Φ.toContinuousLinearMap.continuous

@[simp] lemma coe_toContinuousLinearMap (Φ : UCPBidualMap B A) : ⇑Φ.toContinuousLinearMap = Φ := rfl

@[simp] lemma toContinuousLinearMap_apply (Φ : UCPBidualMap B A) (b : B) :
    Φ.toContinuousLinearMap b = Φ b := rfl

@[simp] lemma map_one (Φ : UCPBidualMap B A) : Φ 1 = evalBidual A 1 := Φ.map_one'

@[ext] lemma ext {Φ Ψ : UCPBidualMap B A} (h : ∀ b : B, Φ b = Ψ b) : Φ = Ψ := DFunLike.ext Φ Ψ h

lemma ext_apply {Φ Ψ : UCPBidualMap B A} (h : ∀ (b : B) (f : StrongDual ℂ A), Φ b f = Ψ b f) :
    Φ = Ψ := by ext b f; exact h b f

lemma map_one_apply (Φ : UCPBidualMap B A) (f : StrongDual ℂ A) : Φ 1 f = f 1 := by
  rw [map_one, evalBidual_apply]

lemma norm_apply_le (Φ : UCPBidualMap B A) (b : B) : ‖Φ b‖ ≤ ‖b‖ := Φ.norm_apply_le' b

lemma opNorm_toContinuousLinearMap_le_one (Φ : UCPBidualMap B A) :
    ‖Φ.toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b ↦ by simpa using Φ.norm_apply_le b

lemma norm_apply_apply_le (Φ : UCPBidualMap B A) (b : B) (f : StrongDual ℂ A) :
    ‖Φ b f‖ ≤ ‖b‖ * ‖f‖ :=
  (Φ b).le_opNorm f |>.trans (mul_le_mul_of_nonneg_right (Φ.norm_apply_le b) (norm_nonneg f))

lemma map_matrix_nonneg [PartialOrder B] [StarOrderedRing B]
    (Φ : UCPBidualMap B A) (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) B) (hM : 0 ≤ M) :
    IsMatrixPositive k (M.map Φ) := Φ.map_matrix_nonneg' k M hM

/-- Canonical conversion of a `UCPMap B A` into a `UCPBidualMap B A` via `evalBidual A`. -/
noncomputable def ofUCPMap (φ : UCPMap B A) : UCPBidualMap B A where
  toContinuousLinearMap := (evalBidual A).comp φ.toContinuousLinearMap
  map_one' := by simp
  norm_apply_le' b := by simpa [evalBidual_norm] using φ.norm_apply_le b
  map_matrix_nonneg' k M hM := by
    let _ := CStarAlgebra.spectralOrder A
    let _ := CStarAlgebra.spectralOrderedRing A
    have hmap : M.map ((evalBidual A).comp φ.toContinuousLinearMap) =
        (M.map φ).map (evalBidual A) := by ext i j; rfl
    rw [hmap]
    exact isMatrixPositive_map_evalBidual k (M.map φ) (φ.map_cstarMatrix_nonneg k M hM)

@[simp] lemma ofUCPMap_apply (φ : UCPMap B A) (b : B) : ofUCPMap φ b = evalBidual A (φ b) := rfl

/-- Every unital $*$-algebra homomorphism $f : B \to A$ induces a `UCPBidualMap B A`. -/
noncomputable def ofStarAlgHom (f : B →⋆ₐ[ℂ] A) : UCPBidualMap B A :=
  ofUCPMap (UCPMap.ofStarAlgHom f)

@[simp] lemma ofStarAlgHom_apply (f : B →⋆ₐ[ℂ] A) (b : B) :
    ofStarAlgHom f b = evalBidual A (f b) := rfl

/-- Precomposing a `UCPBidualMap C A` with a `UCPMap B C`. -/
noncomputable def compUCPMap (Φ : UCPBidualMap C A) (ψ : UCPMap B C) : UCPBidualMap B A where
  toContinuousLinearMap := Φ.toContinuousLinearMap.comp ψ.toContinuousLinearMap
  map_one' := by simp
  norm_apply_le' b := (Φ.norm_apply_le (ψ b)).trans (ψ.norm_apply_le b)
  map_matrix_nonneg' k M hM := by
    let _ := CStarAlgebra.spectralOrder C
    let _ := CStarAlgebra.spectralOrderedRing C
    have hmap : M.map (Φ.toContinuousLinearMap.comp ψ.toContinuousLinearMap) =
        (M.map ψ).map Φ := by ext i j; rfl
    rw [hmap]
    exact Φ.map_matrix_nonneg k (M.map ψ) (ψ.map_cstarMatrix_nonneg k M hM)

@[simp] lemma compUCPMap_apply (Φ : UCPBidualMap C A) (ψ : UCPMap B C) (b : B) :
    Φ.compUCPMap ψ b = Φ (ψ b) := rfl

/-- Pullback of continuous linear functionals $A^* \to C^*$ induced by $\Phi : C \to A^{**}$. -/
noncomputable def pullbackCLM (Φ : UCPBidualMap C A) : StrongDual ℂ A →L[ℂ] StrongDual ℂ C :=
  (dualMap Φ.toContinuousLinearMap).comp (evalBidual (StrongDual ℂ A))

@[simp] lemma pullbackCLM_apply (Φ : UCPBidualMap C A) (f : StrongDual ℂ A) (c : C) :
    Φ.pullbackCLM f c = Φ c f := rfl

lemma opNorm_pullbackCLM_le_one (Φ : UCPBidualMap C A) : ‖Φ.pullbackCLM‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖dualMap Φ.toContinuousLinearMap‖ ≤ 1 :=
    (opNorm_dualMap_le Φ.toContinuousLinearMap).trans Φ.opNorm_toContinuousLinearMap_le_one
  exact (mul_le_of_le_one_right (norm_nonneg _) opNorm_evalBidual_le_one).trans h1

/-- The canonical normal extension $\Phi^{**} : C^{**} \to A^{**}$ of $\Phi : C \to A^{**}$. -/
noncomputable def normalExt (Φ : UCPBidualMap C A) : Bidual C →L[ℂ] Bidual A :=
  dualMap Φ.pullbackCLM

@[simp] lemma normalExt_apply (Φ : UCPBidualMap C A) (X : Bidual C) (f : StrongDual ℂ A) :
    Φ.normalExt X f = X (Φ.pullbackCLM f) := rfl

@[simp] lemma normalExt_evalBidual (Φ : UCPBidualMap C A) (c : C) :
    Φ.normalExt (evalBidual C c) = Φ c := by ext f; rfl

lemma opNorm_normalExt_le_one (Φ : UCPBidualMap C A) : ‖Φ.normalExt‖ ≤ 1 :=
  (opNorm_dualMap_le Φ.pullbackCLM).trans Φ.opNorm_pullbackCLM_le_one

private noncomputable def pullbackMatrixFunctional [PartialOrder A] [StarOrderedRing A]
    [PartialOrder C] [StarOrderedRing C] (Φ : UCPBidualMap C A) (k : ℕ)
    (F : CStarMatrix (Fin k) (Fin k) A →ₚ[ℂ] ℂ) : CStarMatrix (Fin k) (Fin k) C →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun M ↦ ∑ i : Fin k, ∑ j : Fin k, Φ (M i j) (matrixEntryFunctional F i j)
      map_add' := fun M N ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r M ↦ by simp [Finset.mul_sum] }
    fun M hM ↦ Φ.map_matrix_nonneg k M hM F

private lemma matrixEntryFunctional_pullbackMatrixFunctional [PartialOrder A] [StarOrderedRing A]
    [PartialOrder C] [StarOrderedRing C] (Φ : UCPBidualMap C A) (k : ℕ)
    (F : CStarMatrix (Fin k) (Fin k) A →ₚ[ℂ] ℂ) (i j : Fin k) :
    matrixEntryFunctional (Φ.pullbackMatrixFunctional k F) i j =
      Φ.pullbackCLM (matrixEntryFunctional F i j) := by
  ext c
  change (∑ r : Fin k, ∑ s : Fin k,
    Φ (cstarMatrixSingle k i j c r s) (matrixEntryFunctional F r s)) =
    Φ c (matrixEntryFunctional F i j)
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single j]
  · simp
  · intro s hs; simp [hs]
  · intro r hr; simp [hr]

/-- Normal composition $\Phi^{**} \circ \Psi : B \to A^{**}$ of `Φ : UCPBidualMap C A` and
`Ψ : UCPBidualMap B C`. -/
noncomputable def compUCP (Φ : UCPBidualMap C A) (Ψ : UCPBidualMap B C) : UCPBidualMap B A where
  toContinuousLinearMap := Φ.normalExt.comp Ψ.toContinuousLinearMap
  map_one' := by simp
  norm_apply_le' b := by
    refine (Φ.normalExt.le_opNorm (Ψ b)).trans ?_
    exact (mul_le_mul_of_nonneg_right Φ.opNorm_normalExt_le_one (norm_nonneg _)).trans
      (by simpa using Ψ.norm_apply_le b)
  map_matrix_nonneg' k M hM := by
    intro _ _ F
    let _ := CStarAlgebra.spectralOrder C
    let _ := CStarAlgebra.spectralOrderedRing C
    simpa only [CStarMatrix.map_apply, ContinuousLinearMap.comp_apply, toContinuousLinearMap_apply,
      normalExt_apply, matrixEntryFunctional_pullbackMatrixFunctional] using
      Ψ.map_matrix_nonneg k M hM (Φ.pullbackMatrixFunctional k F)

@[simp] lemma compUCP_apply (Φ : UCPBidualMap C A) (Ψ : UCPBidualMap B C) (b : B) :
    Φ.compUCP Ψ b = Φ.normalExt (Ψ b) := rfl

lemma compUCP_apply_apply (Φ : UCPBidualMap C A) (Ψ : UCPBidualMap B C) (b : B)
    (f : StrongDual ℂ A) : Φ.compUCP Ψ b f = Ψ b (Φ.pullbackCLM f) := rfl

lemma compUCP_eq_of_eq_evalBidual (Φ : UCPBidualMap C A) (Ψ : UCPBidualMap B C) (b : B) (c : C)
    (h : Ψ b = evalBidual C c) : Φ.compUCP Ψ b = Φ c := by
  rw [compUCP_apply, h, normalExt_evalBidual]

section Postcomp

/-- Postcompose a `UCPBidualMap B C` with a `UCPMap C A` via the double transpose
`bidualMap : Bidual C →L[ℂ] Bidual A`. -/
noncomputable def postcompUCPMap (φ : UCPMap C A) (Φ : UCPBidualMap B C) : UCPBidualMap B A where
  toContinuousLinearMap := (bidualMap φ.toContinuousLinearMap).comp Φ.toContinuousLinearMap
  map_one' := by simp
  norm_apply_le' b := by
    refine ((bidualMap φ.toContinuousLinearMap).le_opNorm (Φ b)).trans ?_
    have h1 : ‖bidualMap φ.toContinuousLinearMap‖ ≤ 1 :=
      (opNorm_bidualMap_le _).trans φ.opNorm_toContinuousLinearMap_le_one
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by simpa using Φ.norm_apply_le b)
  map_matrix_nonneg' k M hM := by
    have hmap : M.map ((bidualMap φ.toContinuousLinearMap).comp Φ.toContinuousLinearMap) =
        (M.map Φ).map (bidualMap φ.toContinuousLinearMap) := by ext i j; rfl
    rw [hmap]
    exact (Φ.map_matrix_nonneg k M hM).map_bidualMap_ucp φ

@[simp]
lemma postcompUCPMap_apply (φ : UCPMap C A) (Φ : UCPBidualMap B C) (b : B) :
    Φ.postcompUCPMap φ b = bidualMap φ.toContinuousLinearMap (Φ b) := rfl

lemma postcompUCPMap_eq_of_eq_evalBidual (φ : UCPMap C A) (Φ : UCPBidualMap B C) (b : B) (c : C)
    (h : Φ b = evalBidual C c) :
    Φ.postcompUCPMap φ b = evalBidual A (φ c) := by
  rw [postcompUCPMap_apply, h, bidualMap_evalBidual]
  rfl

/-- Postcompose a `UCPBidualMap B C` with a unital $*$-algebra homomorphism `j : C →⋆ₐ[ℂ] A` via
the double transpose `bidualMap : Bidual C →L[ℂ] Bidual A`. -/
noncomputable def postcompStarAlgHom (j : C →⋆ₐ[ℂ] A) (Φ : UCPBidualMap B C) :
    UCPBidualMap B A :=
  Φ.postcompUCPMap (UCPMap.ofStarAlgHom j)

@[simp]
lemma postcompStarAlgHom_apply (j : C →⋆ₐ[ℂ] A) (Φ : UCPBidualMap B C) (b : B) :
    Φ.postcompStarAlgHom j b =
      bidualMap (UCPMap.ofStarAlgHom j).toContinuousLinearMap (Φ b) := rfl

lemma postcompStarAlgHom_eq_of_eq_evalBidual (j : C →⋆ₐ[ℂ] A) (Φ : UCPBidualMap B C) (b : B)
    (c : C) (h : Φ b = evalBidual C c) :
    Φ.postcompStarAlgHom j b = evalBidual A (j c) :=
  Φ.postcompUCPMap_eq_of_eq_evalBidual (UCPMap.ofStarAlgHom j) b c h

end Postcomp

end UCPBidualMap

end UCPBidualMap

end CStarAlgebra

end

public section

open scoped ComplexOrder CStarAlgebra NNReal
open Filter Topology

namespace CStarAlgebra

namespace UCPBidualMap

section Ultralimit

variable {I A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

private lemma exists_weakBidual_ultralimit (ω : Ultrafilter I) (Φ : I → UCPBidualMap B A) (b : B) :
    ∃ x : WeakBidual A,
      x ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : Bidual A) ‖b‖ ∧
        Tendsto (fun i ↦ StrongDual.toWeakDual (Φ i b)) (ω : Filter I) (𝓝 x) := by
  have hmem : ∀ i : I, StrongDual.toWeakDual (Φ i b) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : Bidual A) ‖b‖ := fun i ↦ by
    change Φ i b ∈ Metric.closedBall (0 : Bidual A) ‖b‖
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Φ i).norm_apply_le b
  exact (WeakDual.isCompact_closedBall (0 : Bidual A) ‖b‖).ultrafilter_le_nhds'
    (ω.map fun i ↦ StrongDual.toWeakDual (Φ i b))
    (Filter.mem_map.mpr (Filter.Eventually.of_forall hmem))

private noncomputable def ultralimitVal (ω : Ultrafilter I) (Φ : I → UCPBidualMap B A) (b : B) :
    Bidual A :=
  WeakDual.toStrongDual (limUnder (ω : Filter I) fun i ↦ StrongDual.toWeakDual (Φ i b))

private lemma tendsto_ultralimitVal (ω : Ultrafilter I) (Φ : I → UCPBidualMap B A) (b : B) :
    Tendsto (fun i ↦ StrongDual.toWeakDual (Φ i b)) (ω : Filter I)
      (𝓝 (StrongDual.toWeakDual (ultralimitVal ω Φ b))) := by
  obtain ⟨x, _, hx⟩ := exists_weakBidual_ultralimit ω Φ b
  exact tendsto_nhds_limUnder ⟨x, hx⟩

private lemma tendsto_ultralimitVal_apply (ω : Ultrafilter I) (Φ : I → UCPBidualMap B A)
    (b : B) (f : StrongDual ℂ A) :
    Tendsto (fun i ↦ Φ i b f) (ω : Filter I) (𝓝 (ultralimitVal ω Φ b f)) :=
  (WeakDual.tendsto_iff_forall_eval_tendsto.mp (tendsto_ultralimitVal ω Φ b)) f

private lemma norm_ultralimitVal_le (ω : Ultrafilter I) (Φ : I → UCPBidualMap B A) (b : B) :
    ‖ultralimitVal ω Φ b‖ ≤ ‖b‖ := by
  obtain ⟨x, hxK, hx⟩ := exists_weakBidual_ultralimit ω Φ b
  rw [ultralimitVal, hx.limUnder_eq]
  simpa [Metric.mem_closedBall, dist_zero_right] using hxK

/-- Pointwise weak-* ultralimit of `Φ : I → UCPBidualMap B A` along `ω : Ultrafilter I`,
constructed via Banach–Alaoglu compactness (`WeakDual.isCompact_closedBall`). -/
noncomputable def ultralimit (ω : Ultrafilter I) (Φ : I → UCPBidualMap B A) :
    UCPBidualMap B A where
  toContinuousLinearMap :=
    LinearMap.mkContinuous
      { toFun := ultralimitVal ω Φ
        map_add' := fun b₁ b₂ ↦ by
          ext f
          refine tendsto_nhds_unique (tendsto_ultralimitVal_apply ω Φ (b₁ + b₂) f) ?_
          simpa only [map_add, add_apply] using
            (tendsto_ultralimitVal_apply ω Φ b₁ f).add (tendsto_ultralimitVal_apply ω Φ b₂ f)
        map_smul' := fun r b ↦ by
          ext f
          refine tendsto_nhds_unique (tendsto_ultralimitVal_apply ω Φ (r • b) f) ?_
          simpa only [map_smul, smul_apply, smul_eq_mul, RingHom.id_apply] using
            (tendsto_ultralimitVal_apply ω Φ b f).const_mul r }
      1 fun b ↦ by simpa using norm_ultralimitVal_le ω Φ b
  map_one' := by
    ext f
    refine tendsto_nhds_unique (tendsto_ultralimitVal_apply ω Φ 1 f) ?_
    simpa only [map_one_apply, evalBidual_apply] using tendsto_const_nhds
  norm_apply_le' := norm_ultralimitVal_le ω Φ
  map_matrix_nonneg' k M hM := fun _ _ F ↦ by
    have ht : Tendsto (fun idx : I ↦ ∑ i : Fin k, ∑ j : Fin k,
        Φ idx (M i j) (matrixEntryFunctional F i j)) (ω : Filter I)
        (𝓝 (∑ i : Fin k, ∑ j : Fin k,
          ultralimitVal ω Φ (M i j) (matrixEntryFunctional F i j))) :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
        tendsto_ultralimitVal_apply ω Φ (M i j) _
    exact ge_of_tendsto ht
      (Filter.Eventually.of_forall fun idx ↦ (Φ idx).map_matrix_nonneg k M hM F)

/-- Weak-* convergence of `i ↦ Φ i b` to `ultralimit ω Φ b` in `WeakBidual A` along `ω`. -/
lemma ultralimit_apply_tendsto (ω : Ultrafilter I) (Φ : I → UCPBidualMap B A) (b : B) :
    Tendsto (fun i ↦ StrongDual.toWeakDual (Φ i b)) (ω : Filter I)
      (𝓝 (StrongDual.toWeakDual (ultralimit ω Φ b))) :=
  tendsto_ultralimitVal ω Φ b

/-- Scalar convergence of `i ↦ Φ i b f` to `ultralimit ω Φ b f` along `ω`. -/
lemma ultralimit_apply_eval_tendsto (ω : Ultrafilter I) (Φ : I → UCPBidualMap B A)
    (b : B) (f : StrongDual ℂ A) :
    Tendsto (fun i ↦ Φ i b f) (ω : Filter I) (𝓝 (ultralimit ω Φ b f)) :=
  tendsto_ultralimitVal_apply ω Φ b f

/-- If `Φ i b = y` eventually along `ω`, then `ultralimit ω Φ b = y`. -/
lemma ultralimit_apply_eq_of_eventually_eq (ω : Ultrafilter I) (Φ : I → UCPBidualMap B A)
    (b : B) (y : Bidual A) (h : ∀ᶠ i in (ω : Filter I), Φ i b = y) :
    ultralimit ω Φ b = y := by
  have hweak : StrongDual.toWeakDual (ultralimit ω Φ b) = StrongDual.toWeakDual y :=
    tendsto_nhds_unique (ultralimit_apply_tendsto ω Φ b)
      (tendsto_const_nhds.congr' (h.mono fun i hi ↦ by dsimp only; rw [hi]))
  exact StrongDual.toWeakDual.injective hweak

end Ultralimit

end UCPBidualMap

/-! ### 5. Non-vacuity witnesses -/

section NonVacuity

/-- Non-vacuity witness: `UCPMap ℂ ℂ` is inhabited by the identity map. -/
lemma nonempty_ucpMap_complex : Nonempty (UCPMap ℂ ℂ) := ⟨UCPMap.id ℂ⟩

/-- Non-vacuity witness: `UCPBidualMap ℂ ℂ` is inhabited by the canonical embedding of `id ℂ`. -/
lemma nonempty_ucpBidualMap_complex : Nonempty (UCPBidualMap ℂ ℂ) :=
  ⟨UCPBidualMap.ofStarAlgHom (StarAlgHom.id ℂ ℂ)⟩

end NonVacuity

end CStarAlgebra

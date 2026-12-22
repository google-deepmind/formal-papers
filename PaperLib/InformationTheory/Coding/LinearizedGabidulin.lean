module

public import PaperLib.FieldTheory.Finite.TraceAdjointEquiv
public import PaperLib.InformationTheory.Coding.Gabidulin
public import TauCeti.Algebra.OreExtension.Degree
public import TauCeti.InformationTheory.Coding.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Vector Rank Support, Skew Linearized Polynomials, Trace Adjoint, and Gabidulin Bridge

This module develops the skew-polynomial ($q$-polynomial) theory and row-support characterization
for vector rank-metric and Gabidulin codes over finite field extensions $L / K$, complementing
`PaperLib.InformationTheory.Coding.Gabidulin`:

1. **Vector rank metric and row support (`RankMetric`)**:
   - `RankMetric.colSupport K L x`: the $K$-subspace of $L$ spanned by the entries of
     $x : \iota \to L$.
   - `RankMetric.rowSupport K L x`: the $K$-subspace of $\iota \to K$ spanned by coordinate
     projections $i \mapsto \varphi(x_i)$ for $\varphi \in \mathrm{Hom}_K(L, K)$, shown to coincide
     with the row space of the basis-extension matrix `RankMetric.extMatrix K L B x` for every
     $K$-basis $B$ of $L$.
   - `RankMetric.rankWeight K L x`: the rank weight $\mathrm{rk}_K(x) = \dim_K \mathrm{Supp}(x)$,
     proved equal to `RankMetric.vectorRankWeight K x`, to $\dim_K \mathrm{RowSupp}(x)$, and to
     $\mathrm{rank}(\mathrm{Ext}_B(x))$ for any finite $K$-basis $B$ of $L$.
   - `RankMetric.vectorRankDist K L x y` and `RankMetric.rankMinDist K L C`: the induced vector
     rank distance and minimum nonzero rank weight of a linear code $C \le \iota \to L$.
2. **Skew linearized ($q$-)polynomials (`RankMetric.QPoly`)**:
   - `RankMetric.evalSkewPoly`: general evaluation ring homomorphism $L[X; \sigma] \to+*
     \mathrm{End}_K(L)$ for any $\sigma : L \to_K L$.
   - `RankMetric.QPoly K L`: the skew polynomial ring $L[X; \sigma]$ twisted by the
     $K$-Frobenius endomorphism $\sigma = \mathrm{FiniteField.frobeniusAlgHom}\ K\ L$, with
     subspaces `RankMetric.qPolyLT K L k` ($\deg_q < k$) and `RankMetric.qPolyLE K L k`
     ($\deg_q \le k$).
   - `RankMetric.evalQPoly K L`: the evaluation ring homomorphism
     $P \mapsto (x \mapsto \sum_i p_i x^{q^i}) \in \mathrm{End}_K(L)$, kernel dimension bound
     $\dim_K \ker(P) \le \deg_q(P)$ for $P \neq 0$, rank `RankMetric.qPolyRank K L P`,
     surjectivity onto $\mathrm{End}_K(L)$, `RankMetric.evalQPolyEquiv`, and right Euclidean
     division `RankMetric.exists_rightDivMod`.
   - `RankMetric.qPolyAdjoint K L P`: the trace-form adjoint $q$-polynomial modulo $X^m - 1$,
     satisfying $\mathrm{Tr}_{L/K}(P(x) y) = \mathrm{Tr}_{L/K}(x P^\vee(y))$,
     `evalQPoly K L (qPolyAdjoint K L P) = (evalQPoly K L P).traceAdjoint`, and
     $\mathrm{Im}(P^\vee) = (\ker P)^\perp$.
3. **Bridge to `RankMetric.gabidulinCode`**:
   - `RankMetric.mem_gabidulinCode_iff_qPolyLT`: characterization of membership in
     `RankMetric.gabidulinCode K g k` via `RankMetric.qPolyLT K L k` and `RankMetric.evalQPoly`.
   - `RankMetric.rankWeight_evalQPoly_eq_qPolyRank` and `RankMetric.rankMinDist_gabidulinCode`:
     rank-weight preservation in full length and MRD Singleton distance $n - k + 1$.

## Main declarations

* `RankMetric.colSupport`, `RankMetric.extMatrix`, `RankMetric.rowSupport`,
  `RankMetric.rankWeight`, `RankMetric.vectorRankDist`, `RankMetric.rankMinDist`: vector rank
  metric definitions, basis-independence theorems, and equivalence with `vectorRankWeight`.
* `RankMetric.evalSkewPoly`, `RankMetric.QPoly`, `RankMetric.qPolyLT`, `RankMetric.qPolyLE`,
  `RankMetric.evalQPoly`, `RankMetric.finEquivQPolyLT`, `RankMetric.evalQPolyEquiv`,
  `RankMetric.qPolyRank`, `RankMetric.qPolyAdjoint`, `RankMetric.evalQPoly_qPolyAdjoint`,
  `RankMetric.exists_rightDivMod`: linearized polynomial evaluation, rank, trace-adjoint, and
  right Euclidean division.
* `RankMetric.mem_gabidulinCode_iff_qPolyLT`, `RankMetric.rankWeight_evalQPoly_eq_qPolyRank`,
  `RankMetric.rankMinDist_gabidulinCode`: bridge to `RankMetric.gabidulinCode` and MRD Singleton
  bound equality.

## References

* Maxime Bombar, Alain Couvreur, *Right-hand side decoding of Gabidulin codes and applications*,
  arXiv:2112.07322 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix

namespace RankMetric

/-! ### Vector Rank Metric over Field Extensions -/

section VectorRank

variable (K L : Type*) {ι : Type*} [Field K] [Field L] [Algebra K L]

/-- The column support $\mathrm{Supp}_K(x) \le L$ of a vector $x : \iota \to L$, defined as the
$K$-linear span of its entries. -/
@[expose] def colSupport (x : ι → L) : Submodule K L :=
  Submodule.span K (Set.range x)

/-- Definition equation for `RankMetric.colSupport`. -/
theorem colSupport_def (x : ι → L) :
    colSupport K L x = Submodule.span K (Set.range x) := rfl

/-- The coordinate extension matrix $\mathrm{Ext}_B(x) \in M_{\kappa \times \iota}(K)$ of
$x : \iota \to L$ with respect to a $K$-basis $B : \mathrm{Module.Basis}\ \kappa\ K\ L$, whose
$(j, i)$-entry is the $j$-th $B$-coordinate of $x_i$. -/
@[expose] def extMatrix {κ : Type*} (B : Module.Basis κ K L) (x : ι → L) : Matrix κ ι K :=
  Matrix.of fun j i ↦ B.repr (x i) j

/-- Entry evaluation of `RankMetric.extMatrix`. -/
@[simp, grind =]
theorem extMatrix_apply {κ : Type*} (B : Module.Basis κ K L) (x : ι → L) (j : κ) (i : ι) :
    extMatrix K L B x j i = B.repr (x i) j := rfl

/-- The $K$-linear functional evaluation map `(L →ₗ[K] K) →ₗ[K] (ι → K)` sending $\varphi$ to
`fun i ↦ φ (x i)`. -/
@[expose] def dualEvalMap (x : ι → L) : (L →ₗ[K] K) →ₗ[K] (ι → K) where
  toFun φ i := φ (x i)
  map_add' φ ψ := by ext i; simp
  map_smul' c φ := by ext i; simp

/-- Entry evaluation of `RankMetric.dualEvalMap`. -/
@[simp, grind =]
theorem dualEvalMap_apply (x : ι → L) (φ : L →ₗ[K] K) (i : ι) :
    dualEvalMap K L x φ i = φ (x i) := rfl

/-- The row support $\mathrm{RowSupp}_K(x) \le (\iota \to K)$ of a vector $x : \iota \to L$,
defined basis-independently as the image of $K$-linear functionals on $L$ evaluated on $x$. -/
@[expose] def rowSupport (x : ι → L) : Submodule K (ι → K) :=
  LinearMap.range (dualEvalMap K L x)

/-- Definition equation for `RankMetric.rowSupport`. -/
theorem rowSupport_def (x : ι → L) :
    rowSupport K L x = LinearMap.range (dualEvalMap K L x) := rfl

/-- Characterization of membership in `RankMetric.rowSupport`. -/
@[simp, grind =]
theorem mem_rowSupport_iff (x : ι → L) (v : ι → K) :
    v ∈ rowSupport K L x ↔ ∃ φ : L →ₗ[K] K, ∀ i, φ (x i) = v i := by
  simp [rowSupport_def, funext_iff]

/-- For any $K$-basis $B : \mathrm{Module.Basis}\ \kappa\ K\ L$ (with $\kappa$ finite), the row
support of $x$ coincides with the row space `LinearMap.range (extMatrix K L B x).vecMulLinear` of
the extension matrix $\mathrm{Ext}_B(x)$. -/
theorem rowSupport_eq_range_vecMulLinear {κ : Type*} [Fintype κ]
    (B : Module.Basis κ K L) (x : ι → L) :
    rowSupport K L x = LinearMap.range (Matrix.vecMulLinear (extMatrix K L B x)) := by
  classical
  ext v
  simp only [mem_rowSupport_iff, LinearMap.mem_range, Matrix.vecMulLinear_apply]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun j ↦ φ (B j), funext fun i ↦ ?_⟩
    rw [← hφ i]
    conv_rhs => rw [← B.sum_repr (x i)]
    rw [map_sum]
    simp [Matrix.vecMul, dotProduct, mul_comm]
  · rintro ⟨y, rfl⟩
    refine ⟨∑ j : κ, y j • B.coord j, fun i ↦ ?_⟩
    simp [Matrix.vecMul, dotProduct]

/-- The rank weight $\mathrm{rk}_K(x)$ of $x : \iota \to L$, defined as the $K$-dimension of its
column support $\mathrm{Supp}_K(x)$. -/
@[expose] def rankWeight (x : ι → L) : ℕ :=
  Module.finrank K (colSupport K L x)

/-- Definition equation for `RankMetric.rankWeight`. -/
theorem rankWeight_def (x : ι → L) :
    rankWeight K L x = Module.finrank K (colSupport K L x) := rfl

/-- `RankMetric.rankWeight` coincides definitionally with `RankMetric.vectorRankWeight`. -/
theorem rankWeight_eq_vectorRankWeight (x : ι → L) :
    rankWeight K L x = vectorRankWeight K x := rfl

/-- The rank weight of $x$ equals the $K$-dimension of its row support $\mathrm{RowSupp}_K(x)$
when $\iota$ is finite. -/
theorem rankWeight_eq_finrank_rowSupport [Finite ι] (x : ι → L) :
    rankWeight K L x = Module.finrank K (rowSupport K L x) := by
  classical
  let S := colSupport K L x
  let res : (S →ₗ[K] K) →ₗ[K] (ι → K) :=
    { toFun := fun ψ i ↦ ψ ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
      map_add' := fun ψ₁ ψ₂ ↦ by ext i; simp
      map_smul' := fun c ψ ↦ by ext i; simp }
  have hcomp : dualEvalMap K L x = res.comp S.subtype.dualMap := by
    ext φ i
    rfl
  have hres_inj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro ψ hψ
    ext ⟨y, hy⟩
    rw [LinearMap.mem_ker, funext_iff] at hψ
    simp only [LinearMap.zero_apply, Pi.zero_apply] at hψ ⊢
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩
      exact hψ i
    | zero => exact map_zero ψ
    | add u v hu_mem hv_mem hu hv =>
      have hadd : (⟨u + v, Submodule.add_mem S hu_mem hv_mem⟩ : S) =
          ⟨u, hu_mem⟩ + ⟨v, hv_mem⟩ := rfl
      rw [hadd, map_add, hu, hv, add_zero]
    | smul c u hu_mem hu =>
      have hsmul : (⟨c • u, Submodule.smul_mem S c hu_mem⟩ : S) = c • ⟨u, hu_mem⟩ := rfl
      rw [hsmul, map_smul, hu, smul_zero]
  have hsurj : Function.Surjective S.subtype.dualMap :=
    LinearMap.dualMap_surjective_iff.mpr S.injective_subtype
  have hrange : rowSupport K L x = LinearMap.range res := by
    rw [rowSupport_def, hcomp, LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj,
      Submodule.map_top]
  rw [rankWeight_def, hrange, LinearEquiv.finrank_eq (LinearEquiv.ofInjective res hres_inj).symm]
  have : FiniteDimensional K S :=
    FiniteDimensional.span_of_finite K (Set.finite_range x)
  exact LinearEquiv.finrank_eq (Module.Basis.ofVectorSpace K S).toDualEquiv

/-- For any finite $K$-basis $B$ of $L$, the rank weight of $x$ equals the matrix rank of
$\mathrm{Ext}_B(x)$. -/
theorem rankWeight_eq_rank_extMatrix {κ : Type*} [Finite κ]
    (B : Module.Basis κ K L) (x : ι → L) :
    rankWeight K L x = (extMatrix K L B x).rank :=
  (rank_basisCoordMatrix B x).symm

/-- The zero vector has rank weight $0$. -/
@[simp]
theorem rankWeight_zero : rankWeight K L (0 : ι → L) = 0 := by
  have h : colSupport K L (0 : ι → L) = ⊥ := by
    rw [colSupport_def, eq_bot_iff, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp
  rw [rankWeight_def, h, finrank_bot]

/-- A vector has rank weight $0$ if and only if it is the zero vector. -/
@[simp]
theorem rankWeight_eq_zero_iff [Finite ι] (x : ι → L) :
    rankWeight K L x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    by_contra hxi
    have hline : Submodule.span K ({x i} : Set L) ≤ colSupport K L x :=
      (Submodule.span_singleton_le_iff_mem (x i) (colSupport K L x)).mpr
        (Submodule.subset_span ⟨i, rfl⟩)
    have : FiniteDimensional K (colSupport K L x) :=
      FiniteDimensional.span_of_finite K (Set.finite_range x)
    have : FiniteDimensional K (Submodule.span K ({x i} : Set L)) :=
      FiniteDimensional.span_of_finite K (Set.finite_singleton (x i))
    have h1 : Module.finrank K (Submodule.span K ({x i} : Set L)) = 1 :=
      finrank_span_singleton hxi
    have hle : Module.finrank K (Submodule.span K ({x i} : Set L)) ≤ rankWeight K L x :=
      LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hline)
    omega
  · rintro rfl
    exact rankWeight_zero K L

/-- Negating a vector preserves its rank weight. -/
@[simp]
theorem rankWeight_neg (x : ι → L) : rankWeight K L (-x) = rankWeight K L x := by
  have h : colSupport K L (-x) = colSupport K L x := by
    apply le_antisymm <;> rw [colSupport_def, Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · exact Submodule.neg_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    · have hmem : (-x) i ∈ colSupport K L (-x) := Submodule.subset_span ⟨i, rfl⟩
      simpa using Submodule.neg_mem _ hmem
  rw [rankWeight_def, rankWeight_def, h]

/-- Scaling by a nonzero element of $L$ preserves rank weight. -/
theorem rankWeight_smul_of_ne_zero {a : L} (ha : a ≠ 0) (x : ι → L) :
    rankWeight K L (a • x) = rankWeight K L x := by
  let mulA : L ≃ₗ[K] L :=
    { toFun := fun z ↦ a * z
      map_add' := mul_add a
      map_smul' := fun c z ↦ by simp [Algebra.smul_def]; ring
      invFun := fun z ↦ a⁻¹ * z
      left_inv := fun z ↦ inv_mul_cancel_left₀ ha z
      right_inv := fun z ↦ mul_inv_cancel_left₀ ha z }
  have hmap : (colSupport K L x).map mulA.toLinearMap = colSupport K L (a • x) := by
    rw [colSupport_def, colSupport_def, Submodule.map_span]
    congr 1
    ext z
    simp [mulA, Set.mem_range]
  rw [rankWeight_def, rankWeight_def, ← hmap, LinearEquiv.finrank_map_eq]

/-- Triangle inequality (subadditivity) for vector rank weight. -/
theorem rankWeight_add_le [Finite ι] (x y : ι → L) :
    rankWeight K L (x + y) ≤ rankWeight K L x + rankWeight K L y := by
  have hsub : colSupport K L (x + y) ≤ colSupport K L x ⊔ colSupport K L y := by
    rw [colSupport_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.add_mem_sup
      (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional K (colSupport K L (x + y)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range (x + y))
  have : FiniteDimensional K (colSupport K L x) :=
    FiniteDimensional.span_of_finite K (Set.finite_range x)
  have : FiniteDimensional K (colSupport K L y) :=
    FiniteDimensional.span_of_finite K (Set.finite_range y)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (colSupport K L x) (colSupport K L y)
  have hmono : rankWeight K L (x + y) ≤ Module.finrank K ↥(colSupport K L x ⊔ colSupport K L y) :=
    LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hsub)
  simp only [rankWeight_def] at hmono ⊢
  omega

/-- The rank weight of $x : \iota \to L$ is bounded above by `Fintype.card ι`. -/
theorem rankWeight_le_card [Fintype ι] (x : ι → L) :
    rankWeight K L x ≤ Fintype.card ι := by
  classical
  rw [rankWeight_def, colSupport_def]
  calc
    Module.finrank K ↥(Submodule.span K (Set.range x)) ≤
        (Set.range x).toFinset.card := finrank_span_le_card (Set.range x)
    _ ≤ Fintype.card ι := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le

/-- The rank weight of $x : \iota \to L$ is bounded above by `Module.finrank K L`. -/
theorem rankWeight_le_finrank [FiniteDimensional K L] (x : ι → L) :
    rankWeight K L x ≤ Module.finrank K L :=
  Submodule.finrank_le (colSupport K L x)

/-- The vector rank distance $d_K(x, y) = \mathrm{rk}_K(x - y)$ between two vectors
$x, y : \iota \to L$. -/
@[expose] def vectorRankDist (x y : ι → L) : ℕ :=
  rankWeight K L (x - y)

/-- Definition equation for `RankMetric.vectorRankDist`. -/
theorem vectorRankDist_def (x y : ι → L) :
    vectorRankDist K L x y = rankWeight K L (x - y) := rfl

@[simp]
theorem vectorRankDist_self (x : ι → L) : vectorRankDist K L x x = 0 := by
  simp [vectorRankDist_def]

theorem vectorRankDist_comm (x y : ι → L) :
    vectorRankDist K L x y = vectorRankDist K L y x := by
  rw [vectorRankDist_def, vectorRankDist_def, ← neg_sub, rankWeight_neg]

theorem vectorRankDist_triangle [Finite ι] (x y z : ι → L) :
    vectorRankDist K L x z ≤ vectorRankDist K L x y + vectorRankDist K L y z := by
  rw [vectorRankDist_def, vectorRankDist_def, vectorRankDist_def,
    show x - z = (x - y) + (y - z) by abel]
  exact rankWeight_add_le K L (x - y) (y - z)

@[simp]
theorem vectorRankDist_eq_zero_iff [Finite ι] (x y : ι → L) :
    vectorRankDist K L x y = 0 ↔ x = y := by
  rw [vectorRankDist_def, rankWeight_eq_zero_iff, sub_eq_zero]

/-- The minimum nonzero rank weight $d_{\min}(C)$ of a linear code $C \le (\iota \to L)$. -/
@[expose] def rankMinDist (C : TauCeti.LinearCode L ι) : ℕ :=
  sInf {d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ rankWeight K L c = d}

/-- Every nonzero codeword $c \in C$ satisfies $d_{\min}(C) \le \mathrm{rk}_K(c)$. -/
theorem rankMinDist_le_rankWeight {C : TauCeti.LinearCode L ι} {c : ι → L}
    (hc : c ∈ C) (hne : c ≠ 0) :
    rankMinDist K L C ≤ rankWeight K L c :=
  Nat.sInf_le ⟨c, hc, hne, rfl⟩

/-- Lower bound characterization for `RankMetric.rankMinDist`. -/
theorem le_rankMinDist {C : TauCeti.LinearCode L ι} {d : ℕ}
    (hne : ∃ c ∈ C, c ≠ 0) (h : ∀ c ∈ C, c ≠ 0 → d ≤ rankWeight K L c) :
    d ≤ rankMinDist K L C := by
  rcases hne with ⟨c₀, hc₀, hc₀_ne⟩
  refine le_csInf ⟨rankWeight K L c₀, c₀, hc₀, hc₀_ne, rfl⟩ ?_
  rintro _ ⟨c, hc, hne', rfl⟩
  exact h c hc hne'

end VectorRank

/-! ### General Skew-Polynomial Evaluation -/

section SkewEval

open TauCeti.OreExtension

/-- Evaluation ring homomorphism `L[X; σ] →+* (L →ₗ[K] L)` sending `P = ∑ i, p_i X^i` to the
`K`-linear endomorphism `x ↦ ∑ i, p_i * σ^[i](x)` for any `K`-algebra endomorphism
`σ : L →ₐ[K] L`. -/
@[expose] def evalSkewPoly {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    (σ : L →ₐ[K] L) : TauCeti.OreExtension σ 0 →+* (L →ₗ[K] L) :=
  lift (Algebra.lsmul K K L).toRingHom σ.toLinearMap fun a ↦
    LinearMap.ext fun x ↦ by
      simp only [LinearMap.add_apply, mul_apply_eq_comp]
      change σ (a * x) = σ a * σ x + 0 * x
      rw [map_mul, zero_mul, add_zero]

/-- Evaluation of a skew monomial `a X^i` at `x ∈ L`. -/
@[simp]
theorem evalSkewPoly_monomial {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    (σ : L →ₐ[K] L) (i : ℕ) (a x : L) :
    evalSkewPoly σ (monomial i a) x = a * (σ : L → L)^[i] x := by
  simp only [evalSkewPoly, lift_apply, eval₂_monomial]
  change ((Algebra.lsmul K K L a) * σ.toLinearMap ^ i) x = _
  rw [mul_apply_eq_comp]
  change a * (σ.toLinearMap ^ i) x = _
  congr 1
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ih]
    rfl

/-- Evaluation of a constant skew polynomial `C a` at `x ∈ L`. -/
@[simp]
theorem evalSkewPoly_C {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    (σ : L →ₐ[K] L) (a x : L) :
    evalSkewPoly σ (C a) x = a * x := by
  rw [← monomial_zero_left, evalSkewPoly_monomial, Function.iterate_zero, id_eq]

/-- Evaluation of the skew indeterminate `X` at `x ∈ L`. -/
@[simp]
theorem evalSkewPoly_X {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    (σ : L →ₐ[K] L) (x : L) :
    evalSkewPoly σ X x = σ x := by
  rw [show (X : TauCeti.OreExtension σ 0) = monomial 1 1 by simp [X_eq_monomial],
    evalSkewPoly_monomial, Function.iterate_one, one_mul]

/-- Evaluation of `X ^ i` at `x ∈ L`. -/
theorem evalSkewPoly_X_pow {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    (σ : L →ₐ[K] L) (i : ℕ) (x : L) :
    evalSkewPoly σ (X ^ i) x = (σ : L → L)^[i] x := by
  rw [X_pow_eq_monomial, evalSkewPoly_monomial, one_mul]

/-- Evaluation of an `L`-scalar multiple `c • P` at `x ∈ L`. -/
@[simp]
theorem evalSkewPoly_smul {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    (σ : L →ₐ[K] L) (c : L) (P : TauCeti.OreExtension σ 0) (x : L) :
    evalSkewPoly σ (c • P) x = c * evalSkewPoly σ P x := by
  have h : c • P = C c * P := by
    ext i
    simp [coeff_C_mul]
  rw [h, map_mul, mul_apply_eq_comp, evalSkewPoly_C]

end SkewEval

/-! ### Linearized ($q$-)Polynomials over Finite Field Extensions -/

section LinearizedPolynomialsCommRing

open TauCeti.OreExtension

variable (K L : Type*) [Field K] [Fintype K] [CommRing L] [Algebra K L]

/-- The ring $\mathcal{L} = L[X; \sigma]$ of linearized ($q$-)polynomials over a finite field
extension $L / K$, realized as the Ore extension with zero derivation twisted by the $K$-Frobenius
endomorphism $\sigma = \mathrm{FiniteField.frobeniusAlgHom}\ K\ L$. -/
abbrev QPoly := TauCeti.OreExtension (FiniteField.frobeniusAlgHom K L) 0

/-- The $L$-subspace $\mathcal{L}_{< k}$ of linearized polynomials of $q$-degree strictly less
than $k$ (equal to $\bot$ when $k = 0$). -/
@[expose] def qPolyLT (k : ℕ) : Submodule L (QPoly K L) where
  carrier := {P | ∀ i, k ≤ i → coeff P i = 0}
  zero_mem' := fun _ _ ↦ by simp
  add_mem' {P Q} hP hQ i hi := by simp [hP i hi, hQ i hi]
  smul_mem' c {P} hP i hi := by simp [hP i hi]

/-- Membership characterization for `RankMetric.qPolyLT`. -/
@[simp, grind =]
theorem mem_qPolyLT_iff {k : ℕ} {P : QPoly K L} :
    P ∈ qPolyLT K L k ↔ ∀ i, k ≤ i → coeff P i = 0 := Iff.rfl

/-- For positive $k$, $P \in \mathcal{L}_{< k}$ if and only if $P.\mathrm{natDegree} < k$. -/
theorem mem_qPolyLT_iff_natDegree_lt {k : ℕ} (hk : 0 < k) {P : QPoly K L} :
    P ∈ qPolyLT K L k ↔ P.natDegree < k := by
  rw [mem_qPolyLT_iff]
  constructor
  · intro h
    have hle : P.natDegree ≤ k - 1 := natDegree_le_iff.mpr fun i hi ↦ h i (by omega)
    omega
  · intro h i hi
    exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le h hi)

/-- `qPolyLT K L 0` is the zero submodule. -/
@[simp]
theorem qPolyLT_zero : qPolyLT K L 0 = ⊥ := by
  ext P
  simp only [mem_qPolyLT_iff, Nat.zero_le, forall_true_left, Submodule.mem_bot]
  exact ⟨fun h ↦ TauCeti.OreExtension.ext fun i ↦ by rw [h i, coeff_zero],
    fun h i ↦ by simp [h]⟩

/-- The $L$-subspace $\mathcal{L}_{\le k}$ of linearized polynomials of $q$-degree at most $k$. -/
@[expose] def qPolyLE (k : ℕ) : Submodule L (QPoly K L) where
  carrier := {P | P.natDegree ≤ k}
  zero_mem' := by simp
  add_mem' {P Q} hP hQ := (natDegree_add_le P Q).trans (max_le hP hQ)
  smul_mem' c {P} hP := by
    have h : c • P = C c * P := by
      ext i
      simp [coeff_C_mul]
    rw [h]
    exact (natDegree_mul_le (C c) P).trans (by simpa using hP)

/-- Membership characterization for `RankMetric.qPolyLE`. -/
@[simp, grind =]
theorem mem_qPolyLE_iff {k : ℕ} {P : QPoly K L} :
    P ∈ qPolyLE K L k ↔ P.natDegree ≤ k := Iff.rfl

/-- Evaluation ring homomorphism $\mathcal{L} \to+* \mathrm{End}_K(L)$ sending
$P = \sum_i p_i X^i$ to the $K$-linear endomorphism $x \mapsto \sum_i p_i \sigma^i(x)$. -/
@[expose] def evalQPoly : QPoly K L →+* (L →ₗ[K] L) :=
  evalSkewPoly (FiniteField.frobeniusAlgHom K L)

/-- Definitional unfolding of `RankMetric.evalQPoly` in terms of `RankMetric.evalSkewPoly`. -/
theorem evalQPoly_def :
    evalQPoly K L = evalSkewPoly (FiniteField.frobeniusAlgHom K L) := rfl

/-- Evaluation of a monomial $a X^i$ at $x \in L$. -/
@[simp]
theorem evalQPoly_monomial (i : ℕ) (a x : L) :
    evalQPoly K L (monomial i a) x = a * (FiniteField.frobeniusAlgHom K L : L → L)^[i] x :=
  evalSkewPoly_monomial (FiniteField.frobeniusAlgHom K L) i a x

/-- Evaluation of a constant $C(a)$ at $x \in L$. -/
@[simp]
theorem evalQPoly_C (a x : L) :
    evalQPoly K L (C a) x = a * x :=
  evalSkewPoly_C (FiniteField.frobeniusAlgHom K L) a x

/-- Evaluation of $X$ at $x \in L$. -/
@[simp]
theorem evalQPoly_X (x : L) :
    evalQPoly K L X x = FiniteField.frobeniusAlgHom K L x :=
  evalSkewPoly_X (FiniteField.frobeniusAlgHom K L) x

/-- Evaluation of $X^i$ at $x \in L$. -/
theorem evalQPoly_X_pow (i : ℕ) (x : L) :
    evalQPoly K L (X ^ i) x = (FiniteField.frobeniusAlgHom K L : L → L)^[i] x :=
  evalSkewPoly_X_pow (FiniteField.frobeniusAlgHom K L) i x

/-- Evaluation of an $L$-scalar multiple $c \cdot P$ at $x \in L$. -/
@[simp]
theorem evalQPoly_smul (c : L) (P : QPoly K L) (x : L) :
    evalQPoly K L (c • P) x = c * evalQPoly K L P x :=
  evalSkewPoly_smul (FiniteField.frobeniusAlgHom K L) c P x

/-- Linear equivalence `(Fin k → L) ≃ₗ[L] qPolyLT K L k`. -/
@[expose] def finEquivQPolyLT (k : ℕ) : (Fin k → L) ≃ₗ[L] qPolyLT K L k where
  toFun c := ⟨∑ i : Fin k, monomial i.val (c i), by
    rw [mem_qPolyLT_iff]
    intro j hj
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [coeff_monomial, ite_eq_right (by omega)]⟩
  map_add' c₁ c₂ := by
    ext j
    simp [finsetSum_coeff, Finset.sum_add_distrib]
  map_smul' a c := by
    ext j
    simp [finsetSum_coeff, Finset.mul_sum]
  invFun P i := coeff P.val i.val
  left_inv c := by
    ext i
    simp only [finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
      simp [this]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  right_inv P := by
    ext j
    simp only [finsetSum_coeff, coeff_monomial]
    by_cases hjm : j < k
    · rw [Finset.sum_eq_single ⟨j, hjm⟩]
      · simp
      · intro i _ hij
        have : i.val ≠ j := fun h ↦ hij (Fin.ext h)
        simp [this]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · push Not at hjm
      rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega)]
      exact ((mem_qPolyLT_iff K L).mp P.property j hjm).symm

/-- Inverse evaluation of `RankMetric.finEquivQPolyLT`. -/
@[simp]
theorem finEquivQPolyLT_symm_apply (k : ℕ) (P : qPolyLT K L k) (i : Fin k) :
    (finEquivQPolyLT K L k).symm P i = coeff P.val i.val := rfl

/-- Evaluation of `evalQPoly K L (finEquivQPolyLT K L k c).1 x` as a Frobenius power sum. -/
theorem evalQPoly_finEquivQPolyLT_apply (k : ℕ) (c : Fin k → L) (x : L) :
    evalQPoly K L (finEquivQPolyLT K L k c).val x =
      ∑ i : Fin k, c i * x ^ (Fintype.card K ^ i.val) := by
  simp only [finEquivQPolyLT, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    map_sum, LinearMap.sum_apply, evalQPoly_monomial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  induction (j : ℕ) with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, FiniteField.coe_frobeniusAlgHom, pow_succ, pow_mul]

/-- The $L$-dimension of $\mathcal{L}_{< k}$ equals $k$. -/
theorem finrank_qPolyLT [Nontrivial L] (k : ℕ) : Module.finrank L (qPolyLT K L k) = k := by
  rw [← LinearEquiv.finrank_eq (finEquivQPolyLT K L k), Module.finrank_pi, Fintype.card_fin]

end LinearizedPolynomialsCommRing

section LinearizedPolynomials

open TauCeti.OreExtension

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]

/-- The rank $\mathrm{rk}_K(P)$ of a linearized polynomial $P \in \mathcal{L}$, defined as the
$K$-dimension of the image of `evalQPoly K L P`. -/
@[expose] def qPolyRank (P : QPoly K L) : ℕ :=
  Module.finrank K (LinearMap.range (evalQPoly K L P))

/-- Definition equation for `RankMetric.qPolyRank`. -/
theorem qPolyRank_def (P : QPoly K L) :
    qPolyRank K L P = Module.finrank K (LinearMap.range (evalQPoly K L P)) := rfl

/-- Rank-nullity identity for linearized polynomials over a finite-dimensional extension. -/
theorem qPolyRank_add_finrank_ker [FiniteDimensional K L] (P : QPoly K L) :
    qPolyRank K L P + Module.finrank K (LinearMap.ker (evalQPoly K L P)) = Module.finrank K L :=
  LinearMap.finrank_range_add_finrank_ker (evalQPoly K L P)

/-- Right Euclidean division in $\mathcal{L}$: for any $A, B \in \mathcal{L}$ with $B \neq 0$,
there exist $Q, R \in \mathcal{L}$ such that $A = Q \cdot B + R$ and either $R = 0$ or
$R.\mathrm{natDegree} < B.\mathrm{natDegree}$. -/
theorem exists_rightDivMod {A B : QPoly K L} (hB : B ≠ 0) :
    ∃ Q R : QPoly K L, A = Q * B + R ∧ (R = 0 ∨ R.natDegree < B.natDegree) := by
  have hσ_inj : Function.Injective (FiniteField.frobeniusAlgHom K L) :=
    (FiniteField.frobeniusAlgHom K L).injective
  have hB_lc : B.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hB
  suffices h : ∀ n : ℕ, ∀ A : QPoly K L, A.natDegree ≤ n →
      ∃ Q R : QPoly K L, A = Q * B + R ∧ (R = 0 ∨ R.natDegree < B.natDegree) from
    h A.natDegree A le_rfl
  intro n
  induction n with
  | zero =>
    intro A hA
    by_cases hB0 : B.natDegree = 0
    · have hA_eq : A = CRingHom (coeff A 0) := by
        ext i
        cases i with
        | zero => simp
        | succ i =>
          rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA (Nat.zero_lt_succ i))]
          simp
      have hB_eq : B = CRingHom (coeff B 0) := by
        ext i
        cases i with
        | zero => simp
        | succ i =>
          rw [coeff_eq_zero_of_natDegree_lt (lt_of_eq_of_lt hB0 (Nat.zero_lt_succ i))]
          simp
      refine ⟨CRingHom (coeff A 0 * (coeff B 0)⁻¹), 0, ?_, Or.inl rfl⟩
      have hb0 : coeff B 0 ≠ 0 := by
        simpa [leadingCoeff_def, hB0] using hB_lc
      calc
        A = CRingHom (coeff A 0) := hA_eq
        _ = CRingHom (coeff A 0 * ((coeff B 0)⁻¹ * coeff B 0)) := by
          rw [inv_mul_cancel₀ hb0, mul_one]
        _ = CRingHom (coeff A 0 * (coeff B 0)⁻¹) * CRingHom (coeff B 0) + 0 := by
          rw [← mul_assoc, map_mul, add_zero]
        _ = CRingHom (coeff A 0 * (coeff B 0)⁻¹) * B + 0 := by rw [← hB_eq]
    · exact ⟨0, A, by simp, Or.inr (lt_of_le_of_lt hA (Nat.pos_of_ne_zero hB0))⟩
  | succ n ih =>
    intro A hA
    by_cases hlt : A.natDegree < B.natDegree
    · exact ⟨0, A, by simp, Or.inr hlt⟩
    push Not at hlt
    set d := A.natDegree - B.natDegree
    have hd_add : d + B.natDegree = A.natDegree := Nat.sub_add_cancel hlt
    set c := A.leadingCoeff * ((FiniteField.frobeniusAlgHom K L : L → L)^[d] B.leadingCoeff)⁻¹
    set A' := A - monomial d c * B
    by_cases hA'0 : A' = 0
    · refine ⟨monomial d c, 0, ?_, Or.inl rfl⟩
      have hsub0 : A = monomial d c * B := sub_eq_zero.mp hA'0
      simpa using hsub0
    have hA'_deg : A'.natDegree ≤ n := by
      have hsub_le : A'.natDegree ≤ max A.natDegree (monomial d c * B).natDegree :=
        (natDegree_add_le A (-(monomial d c * B))).trans (by
          have hneg : (-(monomial d c * B)).natDegree ≤ (monomial d c * B).natDegree :=
            natDegree_le_iff.mpr fun i hi ↦ by
              rw [coeff_neg, coeff_eq_zero_of_natDegree_lt hi, neg_zero]
          exact max_le_max_left _ hneg)
      have hmul_le : (monomial d c * B).natDegree ≤ A.natDegree :=
        (natDegree_mul_le (monomial d c) B).trans
          ((Nat.add_le_add_right (natDegree_monomial_le d c) B.natDegree).trans_eq hd_add)
      have htop : coeff A' A.natDegree = 0 := by
        have hlc_ne : (FiniteField.frobeniusAlgHom K L : L → L)^[d] B.leadingCoeff ≠ 0 :=
          fun h0 ↦ hB_lc ((hσ_inj.iterate d).eq_iff.mp (h0.trans (iterate_map_zero _ d).symm))
        rw [coeff_sub, ← hd_add,
          coeff_mul_add_eq_of_natDegree_le (natDegree_monomial_le d c) le_rfl,
          coeff_monomial, ite_eq_left rfl, hd_add]
        have hc : c * (FiniteField.frobeniusAlgHom K L : L → L)^[d] (coeff B B.natDegree) =
            coeff A A.natDegree := by
          have hlc : c * (FiniteField.frobeniusAlgHom K L : L → L)^[d] B.leadingCoeff =
              A.leadingCoeff := by
            dsimp [c]
            rw [mul_assoc, inv_mul_cancel₀ hlc_ne, mul_one]
          simpa only [leadingCoeff_def] using hlc
        rw [hc, sub_self]
      have hlt_A : A'.natDegree < A.natDegree := by
        by_contra hge
        push Not at hge
        have heq : A'.natDegree = A.natDegree :=
          le_antisymm (hsub_le.trans (max_le le_rfl hmul_le)) hge
        have hne_lc : coeff A' A.natDegree ≠ 0 := by
          rw [← heq, ← leadingCoeff_def]
          exact leadingCoeff_eq_zero.not.mpr hA'0
        exact hne_lc htop
      omega
    obtain ⟨Q', R, hdecomp, hR⟩ := ih A' hA'_deg
    refine ⟨monomial d c + Q', R, ?_, hR⟩
    rw [add_mul, add_assoc, ← hdecomp]
    simp [A']

/-- Uniqueness of right Euclidean division in $\mathcal{L}$. -/
theorem rightDivMod_unique {B Q₁ R₁ Q₂ R₂ : QPoly K L} (hB : B ≠ 0)
    (heq : Q₁ * B + R₁ = Q₂ * B + R₂)
    (hR₁ : R₁ = 0 ∨ R₁.natDegree < B.natDegree)
    (hR₂ : R₂ = 0 ∨ R₂.natDegree < B.natDegree) :
    Q₁ = Q₂ ∧ R₁ = R₂ := by
  have hσ_inj : Function.Injective (FiniteField.frobeniusAlgHom K L) :=
    (FiniteField.frobeniusAlgHom K L).injective
  have : NoZeroDivisors (QPoly K L) :=
    noZeroDivisors (δ := (0 : TauCeti.SigmaDerivation (FiniteField.frobeniusAlgHom K L))) hσ_inj
  have hdiff : (Q₁ - Q₂) * B = R₂ - R₁ := by
    rw [sub_mul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm R₂, heq])
  have hQ : Q₁ - Q₂ = 0 := by
    by_contra hne
    have hdeg_lhs : ((Q₁ - Q₂) * B).natDegree = (Q₁ - Q₂).natDegree + B.natDegree :=
      natDegree_mul hσ_inj hne hB
    have hneg : (-R₁).natDegree ≤ R₁.natDegree :=
      natDegree_le_iff.mpr fun i hi ↦ by
        rw [coeff_neg, coeff_eq_zero_of_natDegree_lt hi, neg_zero]
    rcases hR₁ with rfl | h1 <;> rcases hR₂ with rfl | h2
    · rw [sub_self] at hdiff
      exact mul_ne_zero hne hB hdiff
    · rw [hdiff, sub_zero] at hdeg_lhs
      omega
    · rw [hdiff, zero_sub] at hdeg_lhs
      omega
    · have hdeg_rhs : (R₂ - R₁).natDegree < B.natDegree :=
        (natDegree_add_le R₂ (-R₁)).trans_lt (max_lt h2 (hneg.trans_lt h1))
      rw [hdiff] at hdeg_lhs
      omega
  have hQ_eq : Q₁ = Q₂ := sub_eq_zero.mp hQ
  refine ⟨hQ_eq, ?_⟩
  rw [hQ_eq] at heq
  exact add_left_cancel heq

/-- Any root in $L$ of $z^q = z$ (with $q = |K|$) lies in the image of $K \hookrightarrow L$. -/
private lemma mem_range_algebraMap_of_pow_card_eq {z : L}
    (hz : z ^ Fintype.card K = z) :
    z ∈ Set.range (algebraMap K L) := by
  classical
  let q := Fintype.card K
  have hq_pos : 1 ≤ q := Fintype.card_pos
  let S : Finset L := Finset.univ.image (algebraMap K L)
  have hS_card : S.card = q := by
    rw [Finset.card_image_of_injective _ (algebraMap K L).injective, Finset.card_univ]
  let f : Polynomial L := Polynomial.X ^ q - Polynomial.X
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 : f.coeff 1 = 0 := by simp [h0]
    have hq_ne1 : q ≠ 1 := (Fintype.one_lt_card (α := K)).ne'
    simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one,
      ite_eq_right hq_ne1.symm, zero_sub, neg_eq_zero, one_ne_zero] at h1
  have hroots : ∀ w ∈ S, Polynomial.IsRoot f w := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨c, _, rfl⟩
    simp only [f, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      ← map_pow]
    rw [FiniteField.pow_card, sub_self]
  have hdeg : f.natDegree ≤ q := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp [hq_pos]
  by_contra hnot
  have hz_not : z ∉ S := by
    simpa [S] using hnot
  have hcard_le : (insert z S).card ≤ f.natDegree := by
    refine Polynomial.card_le_degree_of_subset_roots (p := f) (Z := insert z S) fun w hw ↦ ?_
    rw [Polynomial.mem_roots hf_ne]
    rcases Finset.mem_insert.mp hw with hwz | hw'
    · subst hwz
      simp only [f, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      exact sub_eq_zero.mpr hz
    · exact hroots w hw'
  rw [Finset.card_insert_of_notMem hz_not, hS_card] at hcard_le
  omega

/-- The kernel of a nonzero linearized polynomial $P \in \mathcal{L}$ has $K$-dimension at most
$P.\mathrm{natDegree}$. -/
theorem finrank_ker_evalQPoly_le [FiniteDimensional K L] {P : QPoly K L} (hP : P ≠ 0) :
    Module.finrank K (LinearMap.ker (evalQPoly K L P)) ≤ P.natDegree := by
  have hσ_inj : Function.Injective (FiniteField.frobeniusAlgHom K L) :=
    (FiniteField.frobeniusAlgHom K L).injective
  suffices h : ∀ n : ℕ, ∀ P : QPoly K L, P ≠ 0 → P.natDegree = n →
      Module.finrank K (LinearMap.ker (evalQPoly K L P)) ≤ n from
    h P.natDegree P hP rfl
  intro n
  induction n with
  | zero =>
    intro P hP hdeg
    have hP_eq : P = C (coeff P 0) := by
      ext i
      cases i with
      | zero => simp
      | succ i =>
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_eq_of_lt hdeg (Nat.zero_lt_succ i))]
        simp
    have hc0 : coeff P 0 ≠ 0 := by
      simpa [leadingCoeff_def, hdeg] using leadingCoeff_eq_zero.not.mpr hP
    have hker : LinearMap.ker (evalQPoly K L P) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, hP_eq, evalQPoly_C, mul_eq_zero] at hx
      rcases hx with h0 | rfl
      · exact (hc0 h0).elim
      · exact Submodule.zero_mem _
    rw [hker, finrank_bot]
  | succ n ih =>
    intro P hP hdeg
    by_cases hker0 : LinearMap.ker (evalQPoly K L P) = ⊥
    · rw [hker0, finrank_bot]
      exact Nat.zero_le _
    obtain ⟨u, hu_mem, hu_ne⟩ := (Submodule.ne_bot_iff _).mp hker0
    rw [LinearMap.mem_ker] at hu_mem
    let q := Fintype.card K
    have hq_pos : 1 ≤ q := Fintype.card_pos
    let Q₀ : QPoly K L := X - C (u ^ (q - 1))
    have hQ₀_deg : Q₀.natDegree = 1 := by
      refine le_antisymm ?_ (le_natDegree_of_ne_zero (by simp [Q₀]))
      refine natDegree_le_iff.mpr fun i hi ↦ ?_
      cases i with
      | zero => omega
      | succ i =>
        cases i with
        | zero => omega
        | succ i => simp [Q₀]
    have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦ by simp [h0] at hQ₀_deg
    have hQ₀_u : evalQPoly K L Q₀ u = 0 := by
      simp only [Q₀, map_sub, LinearMap.sub_apply, evalQPoly_X, evalQPoly_C,
        FiniteField.coe_frobeniusAlgHom]
      rw [← pow_succ, Nat.sub_add_cancel hq_pos, sub_self]
    obtain ⟨Q, R, hdecomp, hR⟩ := exists_rightDivMod K L (A := P) hQ₀_ne
    have hR_eq : R = C (coeff R 0) := by
      rcases hR with rfl | hlt
      · simp
      · ext i
        cases i with
        | zero => simp
        | succ i =>
          rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (by omega))]
          simp
    have hR_zero : R = 0 := by
      have hev := congrArg (fun f : L →ₗ[K] L ↦ f u) (congrArg (evalQPoly K L) hdecomp)
      rw [hu_mem, map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp, hQ₀_u,
        map_zero, zero_add, hR_eq, evalQPoly_C, zero_eq_mul] at hev
      rcases hev with hcR | rfl
      · rw [hR_eq, hcR, map_zero]
      · exact (hu_ne rfl).elim
    rw [hR_zero, add_zero] at hdecomp
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hP (by simp [hdecomp, h0])
    have hQ_deg : Q.natDegree = n := by
      have hmul := natDegree_mul hσ_inj hQ_ne hQ₀_ne
      rw [← hdecomp, hdeg, hQ₀_deg] at hmul
      omega
    let resQ₀ : LinearMap.ker (evalQPoly K L P) →ₗ[K] LinearMap.ker (evalQPoly K L Q) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨evalQPoly K L Q₀ x, by
          rw [LinearMap.mem_ker] at hx ⊢
          rw [hdecomp, map_mul, mul_apply_eq_comp] at hx
          exact hx⟩
        map_add' := fun x y ↦ by ext; simp
        map_smul' := fun c x ↦ by ext; simp }
    have hrn := LinearMap.finrank_range_add_finrank_ker resQ₀
    have hrange_le : Module.finrank K (LinearMap.range resQ₀) ≤
        Module.finrank K (LinearMap.ker (evalQPoly K L Q)) :=
      Submodule.finrank_le _
    have hker_Q_le : Module.finrank K (LinearMap.ker (evalQPoly K L Q)) ≤ n :=
      ih Q hQ_ne hQ_deg
    have hker_res_le : Module.finrank K (LinearMap.ker resQ₀) ≤ 1 := by
      let emb : LinearMap.ker resQ₀ →ₗ[K] Submodule.span K ({u} : Set L) :=
        { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, by
            rw [LinearMap.mem_ker, Subtype.ext_iff] at hx
            change evalQPoly K L Q₀ x = 0 at hx
            by_cases hx0 : x = 0
            · subst hx0; exact Submodule.zero_mem _
            · simp only [Q₀, map_sub, LinearMap.sub_apply, evalQPoly_X, evalQPoly_C,
                FiniteField.coe_frobeniusAlgHom, sub_eq_zero] at hx
              have hq_split : u ^ q = u ^ (q - 1) * u := by
                rw [← pow_succ, Nat.sub_add_cancel hq_pos]
              have hz_pow : (x * u⁻¹) ^ q = x * u⁻¹ := by
                rw [mul_pow, hx, inv_pow, hq_split]
                field_simp [hu_ne]
              rcases mem_range_algebraMap_of_pow_card_eq K L hz_pow with ⟨c, hc⟩
              rw [Submodule.mem_span_singleton]
              refine ⟨c, ?_⟩
              rw [Algebra.smul_def, hc]
              exact inv_mul_cancel_right₀ hu_ne x⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hemb_inj : Function.Injective emb := by
        intro a b hab
        have hval : (emb a).val = (emb b).val := congrArg Subtype.val hab
        exact Subtype.ext (Subtype.ext hval)
      exact (LinearMap.finrank_le_finrank_of_injective hemb_inj).trans
        (finrank_span_singleton hu_ne).le
    omega

/-- The trace-form adjoint $P^\vee \in \mathcal{L}$ of a linearized polynomial $P \in \mathcal{L}$
with respect to the extension $L/K$ of degree $m = [L:K]$, defined by sending each monomial
$p_i X^i$ to $\sigma^{r(i)}(p_i) X^{r(i)}$ where $r(i) = (m - (i \bmod m)) \bmod m$. -/
@[expose] def qPolyAdjoint (P : QPoly K L) : QPoly K L :=
  ∑ i ∈ P.toFinsupp.support,
    let m := Module.finrank K L
    let r := (m - i % m) % m
    monomial r ((FiniteField.frobeniusAlgHom K L : L → L)^[r] (coeff P i))

/-- Definition equation for `RankMetric.qPolyAdjoint`. -/
theorem qPolyAdjoint_def (P : QPoly K L) :
    qPolyAdjoint K L P = ∑ i ∈ P.toFinsupp.support,
      let m := Module.finrank K L
      let r := (m - i % m) % m
      monomial r ((FiniteField.frobeniusAlgHom K L : L → L)^[r] (coeff P i)) := rfl

/-- The $K$-Frobenius endomorphism preserves the field trace $\mathrm{Tr}_{L/K}$. -/
private lemma trace_frobeniusAlgHom_iterate [Finite L] (r : ℕ) (z : L) :
    Algebra.trace K L ((FiniteField.frobeniusAlgHom K L : L → L)^[r] z) = Algebra.trace K L z := by
  let e : L ≃ₗ[K] L := (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toLinearEquiv
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ← ih]
    set w := (FiniteField.frobeniusAlgHom K L : L → L)^[r] z
    have hconj : e.toLinearMap ∘ₗ Algebra.lmul K L w ∘ₗ e.symm.toLinearMap =
        Algebra.lmul K L ((FiniteField.frobeniusAlgHom K L) w) := by
      ext y
      change (FiniteField.frobeniusAlgEquivOfAlgebraic K L)
        (w * (FiniteField.frobeniusAlgEquivOfAlgebraic K L).symm y) =
        (FiniteField.frobeniusAlgHom K L) w * y
      rw [map_mul, AlgEquiv.apply_symm_apply]
      rfl
    rw [Algebra.trace_apply, Algebra.trace_apply, ← hconj]
    exact LinearMap.trace_conj' (Algebra.lmul K L w) e

/-- Evaluation of `qPolyAdjoint K L` on a single monomial. -/
private lemma qPolyAdjoint_monomial (i : ℕ) (a : L) :
    qPolyAdjoint K L (monomial i a) =
      monomial ((Module.finrank K L - i % Module.finrank K L) % Module.finrank K L)
        ((FiniteField.frobeniusAlgHom K L : L → L)^[(Module.finrank K L - i % Module.finrank K L) %
          Module.finrank K L] a) := by
  by_cases ha : a = 0
  · subst ha
    have h0 : qPolyAdjoint K L 0 = 0 := by simp [qPolyAdjoint]
    simpa using h0
  · have hsupp : (monomial i a : QPoly K L).toFinsupp.support = {i} := by
      ext j
      rw [Finsupp.mem_support_iff, ← coeff_def, coeff_monomial, Finset.mem_singleton]
      split_ifs with h
      · subst h; simp [ha]
      · simp [Ne.symm h]
    rw [qPolyAdjoint, hsupp, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

/-- Additivity of `qPolyAdjoint K L`. -/
private lemma qPolyAdjoint_add (P Q : QPoly K L) :
    qPolyAdjoint K L (P + Q) = qPolyAdjoint K L P + qPolyAdjoint K L Q := by
  let S := P.toFinsupp.support ∪ Q.toFinsupp.support
  have hsubPQ : (P + Q).toFinsupp.support ⊆ S := by
    intro i hi
    rw [Finsupp.mem_support_iff, ← coeff_def, coeff_add] at hi
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
      ← coeff_def, ← coeff_def]
    by_contra hboth
    push Not at hboth
    exact hi (by simp [hboth.1, hboth.2])
  have h1 : qPolyAdjoint K L (P + Q) = ∑ i ∈ S,
      let m := Module.finrank K L
      let r := (m - i % m) % m
      monomial r ((FiniteField.frobeniusAlgHom K L : L → L)^[r] (coeff (P + Q) i)) := by
    rw [qPolyAdjoint, Finset.sum_subset hsubPQ]
    intro i _ hi
    rw [Finsupp.notMem_support_iff, ← coeff_def] at hi
    simp [hi]
  have h2 : qPolyAdjoint K L P = ∑ i ∈ S,
      let m := Module.finrank K L
      let r := (m - i % m) % m
      monomial r ((FiniteField.frobeniusAlgHom K L : L → L)^[r] (coeff P i)) := by
    rw [qPolyAdjoint, Finset.sum_subset Finset.subset_union_left]
    intro i _ hi
    rw [Finsupp.notMem_support_iff, ← coeff_def] at hi
    simp [hi]
  have h3 : qPolyAdjoint K L Q = ∑ i ∈ S,
      let m := Module.finrank K L
      let r := (m - i % m) % m
      monomial r ((FiniteField.frobeniusAlgHom K L : L → L)^[r] (coeff Q i)) := by
    rw [qPolyAdjoint, Finset.sum_subset Finset.subset_union_right]
    intro i _ hi
    rw [Finsupp.notMem_support_iff, ← coeff_def] at hi
    simp [hi]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [coeff_add, map_add]

/-- Trace-form adjunction identity: $\mathrm{Tr}_{L/K}(P(x) y) = \mathrm{Tr}_{L/K}(x P^\vee(y))$
for all $P \in \mathcal{L}$ and $x, y \in L$. -/
theorem traceForm_evalQPoly_left [Finite L] (P : QPoly K L) (x y : L) :
    Algebra.traceForm K L (evalQPoly K L P x) y =
      Algebra.traceForm K L x (evalQPoly K L (qPolyAdjoint K L P) y) := by
  have hσ_order : (FiniteField.frobeniusAlgHom K L) ^ Module.finrank K L = 1 := by
    rw [← FiniteField.orderOf_frobeniusAlgHom K L]
    exact pow_orderOf_eq_one _
  induction P using induction_on with
  | zero =>
    have h0 : qPolyAdjoint K L 0 = 0 := by simp [qPolyAdjoint]
    simp [h0]
  | add i a P hi ha ih =>
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, qPolyAdjoint_add, map_add,
      LinearMap.add_apply, map_add, ih, add_left_inj, qPolyAdjoint_monomial,
      evalQPoly_monomial, evalQPoly_monomial, Algebra.traceForm_apply, Algebra.traceForm_apply]
    set m := Module.finrank K L
    set r := (m - i % m) % m
    have hm_pos : 0 < m := Module.finrank_pos
    have hdiv : m ∣ (i + r) := by
      refine Nat.dvd_of_mod_eq_zero ?_
      dsimp [r]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hdiv_mod := Nat.div_add_mod i m
      have hmod_lt : i % m < m := Nat.mod_lt i hm_pos
      have hsum : i + (m - i % m) = (i / m + 1) * m := by
        calc
          i + (m - i % m) = (m * (i / m) + i % m) + (m - i % m) := by rw [hdiv_mod]
          _ = m * (i / m) + m := by omega
          _ = (i / m + 1) * m := by ring
      rw [hsum, Nat.mul_mod_left]
    rcases hdiv with ⟨t, ht⟩
    have hm_id : (FiniteField.frobeniusAlgHom K L : L → L)^[m] x = x := by
      have := congrArg (fun f : L →ₐ[K] L ↦ f x) hσ_order
      simpa [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using this
    have hiter_id : (FiniteField.frobeniusAlgHom K L : L → L)^[r]
        ((FiniteField.frobeniusAlgHom K L : L → L)^[i] x) = x := by
      rw [← Function.iterate_add_apply, Nat.add_comm r i, ht]
      clear ht
      induction t with
      | zero => rfl
      | succ t iht =>
        rw [Nat.mul_succ, Function.iterate_add_apply, hm_id, iht]
    have hmap_mul : ∀ (s : ℕ) (u v : L),
        (FiniteField.frobeniusAlgHom K L : L → L)^[s] (u * v) =
          (FiniteField.frobeniusAlgHom K L : L → L)^[s] u *
          (FiniteField.frobeniusAlgHom K L : L → L)^[s] v := by
      intro s u v
      induction s with
      | zero => rfl
      | succ s ihs => simp [Function.iterate_succ_apply', ihs, map_mul]
    calc
      Algebra.trace K L (a * (FiniteField.frobeniusAlgHom K L : L → L)^[i] x * y)
        = Algebra.trace K L ((FiniteField.frobeniusAlgHom K L : L → L)^[r]
            (a * (FiniteField.frobeniusAlgHom K L : L → L)^[i] x * y)) :=
          (trace_frobeniusAlgHom_iterate K L r _).symm
      _ = Algebra.trace K L ((FiniteField.frobeniusAlgHom K L : L → L)^[r] a *
            (FiniteField.frobeniusAlgHom K L : L → L)^[r]
              ((FiniteField.frobeniusAlgHom K L : L → L)^[i] x) *
            (FiniteField.frobeniusAlgHom K L : L → L)^[r] y) := by
          rw [hmap_mul, hmap_mul]
      _ = Algebra.trace K L (x * ((FiniteField.frobeniusAlgHom K L : L → L)^[r] a *
            (FiniteField.frobeniusAlgHom K L : L → L)^[r] y)) := by
          rw [hiter_id]
          ring_nf

/-- Degree bound for the trace adjoint of a linearized polynomial supported in $\{n, \dots, m\}$. -/
theorem natDegree_qPolyAdjoint_le {n : ℕ} (hn : 0 < n)
    (hnm : n ≤ Module.finrank K L) {P : QPoly K L}
    (hsupp : ∀ i, coeff P i ≠ 0 → n ≤ i ∧ i ≤ Module.finrank K L) :
    (qPolyAdjoint K L P).natDegree ≤ Module.finrank K L - n := by
  refine natDegree_le_iff.mpr fun j hj ↦ ?_
  rw [qPolyAdjoint, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hci : coeff P i ≠ 0 := by simpa [coeff_def] using Finsupp.mem_support_iff.mp hi
  obtain ⟨hni, him⟩ := hsupp i hci
  set m := Module.finrank K L
  have hr_le : (m - i % m) % m ≤ m - n := by
    by_cases him_eq : i = m
    · subst him_eq
      simp only [Nat.mod_self, Nat.sub_zero]
      omega
    · have hilt : i < m := lt_of_le_of_ne him him_eq
      rw [Nat.mod_eq_of_lt hilt, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [coeff_monomial, ite_eq_right (by omega)]

/-- The image of $P^\vee$ coincides with the trace-form orthogonal complement $(\ker P)^\perp$. -/
theorem range_evalQPoly_qPolyAdjoint [Finite L] (P : QPoly K L) :
    LinearMap.range (evalQPoly K L (qPolyAdjoint K L P)) =
      LinearMap.BilinForm.orthogonal (Algebra.traceForm K L)
        (LinearMap.ker (evalQPoly K L P)) := by
  have hnd : (Algebra.traceForm K L).Nondegenerate := traceForm_nondegenerate K L
  have hrefl : (Algebra.traceForm K L).IsRefl := by
    intro x y h
    rw [Algebra.traceForm_apply, mul_comm, ← Algebra.traceForm_apply] at h
    exact h
  have hle : LinearMap.range (evalQPoly K L (qPolyAdjoint K L P)) ≤
      LinearMap.BilinForm.orthogonal (Algebra.traceForm K L)
        (LinearMap.ker (evalQPoly K L P)) := by
    rintro _ ⟨y, rfl⟩ x hx
    rw [LinearMap.mem_ker] at hx
    rw [← traceForm_evalQPoly_left, hx, map_zero, LinearMap.zero_apply]
  have hker_adj : LinearMap.ker (evalQPoly K L (qPolyAdjoint K L P)) =
      LinearMap.BilinForm.orthogonal (Algebra.traceForm K L)
        (LinearMap.range (evalQPoly K L P)) := by
    ext y
    simp only [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro hy x
      rw [traceForm_evalQPoly_left, hy, map_zero]
    · intro h
      refine hnd.2 (evalQPoly K L (qPolyAdjoint K L P) y) fun x ↦ ?_
      rw [← traceForm_evalQPoly_left]
      exact h x
  have horth_top : LinearMap.BilinForm.orthogonal (Algebra.traceForm K L) ⊤ = ⊥ := by
    ext x
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_top, forall_true_left,
      Submodule.mem_bot]
    exact ⟨fun h ↦ hnd.2 x h, fun hx y ↦ by subst hx; simp⟩
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (evalQPoly K L P)
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (evalQPoly K L (qPolyAdjoint K L P))
  have horth1 := (Algebra.traceForm K L).finrank_add_finrank_orthogonal hrefl
    (LinearMap.ker (evalQPoly K L P))
  have horth2 := (Algebra.traceForm K L).finrank_add_finrank_orthogonal hrefl
    (LinearMap.range (evalQPoly K L P))
  rw [hker_adj] at hrn2
  rw [horth_top, inf_bot_eq, finrank_bot, add_zero] at horth1 horth2
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  omega

/-- Under `evalQPoly`, the skew-polynomial adjoint `qPolyAdjoint K L P` coincides with the
canonical trace adjoint `(evalQPoly K L P).traceAdjoint`. -/
theorem evalQPoly_qPolyAdjoint [Finite L] (P : QPoly K L) :
    evalQPoly K L (qPolyAdjoint K L P) = (evalQPoly K L P).traceAdjoint :=
  LinearMap.eq_traceAdjoint_iff.mpr fun x y ↦
    (traceForm_evalQPoly_left K L P x y).symm

/-- Injectivity of `evalQPoly K L` restricted to `qPolyLT K L k` whenever `k ≤ [L : K]`. -/
theorem evalQPoly_qPolyLT_injective {k : ℕ} (hk : k ≤ Module.finrank K L) :
    Function.Injective (fun P : qPolyLT K L k ↦ evalQPoly K L P.val) := by
  intro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ h
  by_cases hk0 : k = 0
  · subst hk0
    have h1 : P₁ = 0 := by
      have : P₁ ∈ (⊥ : Submodule L (QPoly K L)) := qPolyLT_zero K L ▸ hP₁
      exact (Submodule.mem_bot L).mp this
    have h2 : P₂ = 0 := by
      have : P₂ ∈ (⊥ : Submodule L (QPoly K L)) := qPolyLT_zero K L ▸ hP₂
      exact (Submodule.mem_bot L).mp this
    exact Subtype.ext (h1.trans h2.symm)
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have : FiniteDimensional K L := Module.finite_of_finrank_pos (lt_of_lt_of_le hk_pos hk)
    by_contra hne
    have hsub_mem : P₁ - P₂ ∈ qPolyLT K L k := (qPolyLT K L k).sub_mem hP₁ hP₂
    have hsub_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr fun heq ↦ hne (Subtype.ext heq)
    have hdeg_lt : (P₁ - P₂).natDegree < k :=
      (mem_qPolyLT_iff_natDegree_lt K L hk_pos).mp hsub_mem
    have h0 : evalQPoly K L (P₁ - P₂) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr h
    have hker_top : LinearMap.ker (evalQPoly K L (P₁ - P₂)) = ⊤ := LinearMap.ker_eq_top.mpr h0
    have hker_le := finrank_ker_evalQPoly_le K L hsub_ne
    rw [hker_top, finrank_top] at hker_le
    omega

/-- For a finite extension $L / K$, evaluation gives an $L$-linear isomorphism
$\mathcal{L}_{< [L : K]} \simeq_L \mathrm{End}_K(L)$. -/
@[expose] def evalQPolyEquiv [FiniteDimensional K L] :
    qPolyLT K L (Module.finrank K L) ≃ₗ[L] (L →ₗ[K] L) := by
  let m := Module.finrank K L
  let resL : qPolyLT K L m →ₗ[L] (L →ₗ[K] L) :=
    { toFun := fun P ↦ evalQPoly K L P.val
      map_add' := fun P Q ↦ by simp
      map_smul' := fun c P ↦ by ext x; simp }
  have hinj : Function.Injective resL := evalQPoly_qPolyLT_injective K L le_rfl
  let resK : qPolyLT K L m →ₗ[K] (L →ₗ[K] L) := resL.restrictScalars K
  let eK : (Fin m → L) ≃ₗ[K] qPolyLT K L m :=
    { toFun := (finEquivQPolyLT K L m).toFun
      map_add' := (finEquivQPolyLT K L m).map_add'
      map_smul' := fun c x ↦ by
        have := (finEquivQPolyLT K L m).map_smul' (algebraMap K L c) x
        simp [algebraMap_smul] at this ⊢
      invFun := (finEquivQPolyLT K L m).invFun
      left_inv := (finEquivQPolyLT K L m).left_inv
      right_inv := (finEquivQPolyLT K L m).right_inv }
  have hfin_dom : Module.finrank K (qPolyLT K L m) = m * m := by
    rw [← LinearEquiv.finrank_eq eK, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  let b := Module.finBasis K L
  have hfin_cod : Module.finrank K (L →ₗ[K] L) = m * m := by
    rw [LinearEquiv.finrank_eq (LinearMap.toMatrix b b), Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one]
  have htop : LinearMap.range resK = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofInjective resK hinj).symm, hfin_dom, hfin_cod]
  refine LinearEquiv.ofBijective resL ⟨hinj, fun f ↦ ?_⟩
  rcases LinearMap.range_eq_top.mp htop f with ⟨P, rfl⟩
  exact ⟨P, rfl⟩

/-- Applying `RankMetric.evalQPolyEquiv` returns `evalQPoly K L P.1`. -/
@[simp]
theorem evalQPolyEquiv_apply [FiniteDimensional K L]
    (P : qPolyLT K L (Module.finrank K L)) :
    evalQPolyEquiv K L P = evalQPoly K L P.val := rfl

/-- Surjectivity of linearized polynomial evaluation $\mathcal{L} \to \mathrm{End}_K(L)$
for a finite extension $L/K$. -/
theorem evalQPoly_surjective [Finite L] :
    Function.Surjective (evalQPoly K L) := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  intro f
  obtain ⟨P, hP⟩ := (evalQPolyEquiv K L).surjective f
  exact ⟨P.val, by simpa using hP⟩

/-! ### Bridge to `RankMetric.gabidulinCode` -/

variable {ι : Type*}

/-- Evaluation of `finEquivQPolyLT K L k f` agrees with `RankMetric.qPolyEval K f`. -/
private lemma evalQPoly_finEquivQPolyLT (k : ℕ) (f : Fin k → L) (x : L) :
    evalQPoly K L (finEquivQPolyLT K L k f).val x = qPolyEval K f x := by
  rw [evalQPoly_finEquivQPolyLT_apply, qPolyEval_apply]

/-- Characterization of membership in `RankMetric.gabidulinCode K g k` via skew linearized
polynomials `RankMetric.qPolyLT K L k`. -/
theorem mem_gabidulinCode_iff_qPolyLT {g : ι → L} {k : ℕ} {c : ι → L} :
    c ∈ RankMetric.gabidulinCode K g k ↔ ∃ P ∈ qPolyLT K L k, ∀ i, evalQPoly K L P (g i) = c i := by
  rw [mem_gabidulinCode_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨(finEquivQPolyLT K L k f).val, (finEquivQPolyLT K L k f).property, fun i ↦ ?_⟩
    rw [evalQPoly_finEquivQPolyLT, hf i]
  · rintro ⟨P, hP, hPc⟩
    let Q : qPolyLT K L k := ⟨P, hP⟩
    refine ⟨(finEquivQPolyLT K L k).symm Q, fun i ↦ ?_⟩
    have h1 := evalQPoly_finEquivQPolyLT K L k ((finEquivQPolyLT K L k).symm Q) (g i)
    rw [(finEquivQPolyLT K L k).apply_symm_apply Q] at h1
    exact h1.symm.trans (hPc i)

/-- For full-length evaluation ($|\iota| = [L:K]$), evaluation at $g$ is rank-preserving. -/
theorem rankWeight_evalQPoly_eq_qPolyRank [FiniteDimensional K L] [Fintype ι]
    {g : ι → L} (hg : LinearIndependent K g) (hlen : Fintype.card ι = Module.finrank K L)
    (P : QPoly K L) :
    rankWeight K L (fun i ↦ evalQPoly K L P (g i)) = qPolyRank K L P := by
  have hcol : colSupport K L (fun i ↦ evalQPoly K L P (g i)) =
      (colSupport K L g).map (evalQPoly K L P) := by
    rw [colSupport_def, colSupport_def, Submodule.map_span]
    congr 1
    ext z
    simp [Set.mem_range]
  have htop : colSupport K L g = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hg).trans hlen)
  rw [rankWeight_def, qPolyRank_def, hcol, htop, Submodule.map_top]

/-- **MRD Singleton Bound Equality**: for $1 \le k \le n = |\iota|$ and $K$-linearly independent
$g : \iota \to L$, the Gabidulin code `RankMetric.gabidulinCode K g k` achieves the rank-metric
Singleton bound $d_{\min}(\mathcal{G}_k(g)) = n - k + 1$. -/
theorem rankMinDist_gabidulinCode [FiniteDimensional K L] [Fintype ι]
    {g : ι → L} (hg : LinearIndependent K g) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    rankMinDist K L (RankMetric.gabidulinCode K g k) = Fintype.card ι - k + 1 := by
  classical
  have hinj : Function.Injective (gabidulinEvalMap K g k) := gabidulinEvalMap_injective hg hkn
  have hfin_lt : Module.finrank L (qPolyLT K L k) = k := finrank_qPolyLT K L k
  have : FiniteDimensional L (qPolyLT K L k) :=
    Module.finite_of_finrank_pos (by omega)
  have hex : ∃ c ∈ RankMetric.gabidulinCode K g k, c ≠ 0 := by
    let f₁ : Fin k → L := Pi.single ⟨0, by omega⟩ 1
    have hf₁_ne : f₁ ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, by omega⟩
      simp [f₁] at this
    refine ⟨gabidulinEvalMap K g k f₁, ⟨f₁, rfl⟩,
      fun h0 ↦ hf₁_ne (hinj (h0.trans (map_zero _).symm))⟩
  refine le_antisymm ?_ (le_rankMinDist K L hex ?_)
  · let embIdx : Fin (k - 1) ↪ ι :=
      (Fin.castLEEmb (by omega)).trans (Fintype.equivFin ι).symm.toEmbedding
    let evPrefix : qPolyLT K L k →ₗ[L] (Fin (k - 1) → L) :=
      { toFun := fun P j ↦ evalQPoly K L P.val (g (embIdx j))
        map_add' := fun P Q ↦ by ext j; simp
        map_smul' := fun c P ↦ by ext j; simp }
    have hlt_dim : Module.finrank L (Fin (k - 1) → L) < Module.finrank L (qPolyLT K L k) := by
      rw [Module.finrank_pi, Fintype.card_fin, hfin_lt]
      omega
    have hker_pos : 0 < Module.finrank L (LinearMap.ker evPrefix) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker evPrefix
      have hle_rng := Submodule.finrank_le (LinearMap.range evPrefix)
      have hpi : Module.finrank L (Fin (k - 1) → L) = k - 1 := by
        rw [Module.finrank_pi, Fintype.card_fin]
      omega
    have hker_ne_bot : LinearMap.ker evPrefix ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      omega
    obtain ⟨P₀, hP₀_ker, hP₀_ne⟩ := (Submodule.ne_bot_iff _).mp hker_ne_bot
    rw [LinearMap.mem_ker, funext_iff] at hP₀_ker
    let c₀ : ι → L := fun i ↦ evalQPoly K L P₀.val (g i)
    have hc₀_mem : c₀ ∈ RankMetric.gabidulinCode K g k :=
      (mem_gabidulinCode_iff_qPolyLT K L).mpr ⟨P₀.val, P₀.property, fun _ ↦ rfl⟩
    have hc₀_ne : c₀ ≠ 0 := by
      intro h0
      have hP₀1_ne : P₀.val ≠ 0 := fun hz ↦ hP₀_ne (Subtype.ext hz)
      have hf₀ : (finEquivQPolyLT K L k).symm P₀ ≠ 0 :=
        fun hz ↦ hP₀_ne ((finEquivQPolyLT K L k).symm.injective (hz.trans (map_zero _).symm))
      apply hf₀
      apply hinj
      ext i
      have h1 := evalQPoly_finEquivQPolyLT K L k ((finEquivQPolyLT K L k).symm P₀) (g i)
      rw [(finEquivQPolyLT K L k).apply_symm_apply P₀] at h1
      simpa [c₀] using h1.symm.trans (congrFun h0 i)
    have hw_le : rankWeight K L c₀ ≤ Fintype.card ι - k + 1 := by
      have hcol : colSupport K L c₀ = (colSupport K L g).map (evalQPoly K L P₀.val) := by
        rw [colSupport_def, colSupport_def, Submodule.map_span]
        congr 1
        ext z
        simp [c₀, Set.mem_range]
      let f := (evalQPoly K L P₀.val).domRestrict (colSupport K L g)
      have hrange_f : LinearMap.range f = (colSupport K L g).map (evalQPoly K L P₀.val) := by
        ext z
        simp [f]
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      have hspan_dim : Module.finrank K (colSupport K L g) = Fintype.card ι :=
        finrank_span_eq_card hg
      let v : Fin (k - 1) → colSupport K L g :=
        fun j ↦ ⟨g (embIdx j), Submodule.subset_span ⟨embIdx j, rfl⟩⟩
      have hv_li : LinearIndependent K v :=
        LinearIndependent.of_comp (Submodule.subtype (colSupport K L g))
          (hg.comp embIdx embIdx.injective)
      have hv_le_ker : k - 1 ≤ Module.finrank K (LinearMap.ker f) := by
        have hspan_le : Submodule.span K (Set.range v) ≤ LinearMap.ker f := by
          rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          exact hP₀_ker j
        have hdim_span : Module.finrank K (Submodule.span K (Set.range v)) = k - 1 := by
          rw [finrank_span_eq_card hv_li, Fintype.card_fin]
        have : FiniteDimensional K (colSupport K L g) :=
          FiniteDimensional.span_of_finite K (Set.finite_range g)
        have hle :=
          LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hspan_le)
        omega
      rw [rankWeight_def, hcol, ← hrange_f]
      omega
    exact (rankMinDist_le_rankWeight K L hc₀_mem hc₀_ne).trans hw_le
  · rintro _ ⟨f, rfl⟩ hne
    have hf_ne : f ≠ 0 := fun h0 ↦ hne (by simp [h0])
    rw [rankWeight_eq_vectorRankWeight]
    exact le_vectorRankWeight_gabidulinEvalMap hg hk1 hkn hf_ne

end LinearizedPolynomials

end RankMetric

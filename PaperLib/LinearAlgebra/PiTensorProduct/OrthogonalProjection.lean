module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Positive Semidefinite Bilinear Forms and Orthogonal Subspace Projections

This module develops the linear algebra of symmetric positive semidefinite bilinear forms,
$\{1, 0\}$-orthogonal diagonalization, and $L$-orthogonal subspace projections with prescribed
kernel:
1. Pullback and restriction stability of positive semidefiniteness, coordinate expansions in finite
   $L$-orthogonal bases over commutative semirings, isotropic-radical characterizations and squared
   Cauchy–Schwarz inequalities over linearly ordered commutative rings, and square-root
   Cauchy–Schwarz and quadratic seminorm subadditivity over $\mathbb{R}$
   (`LinearMap.BilinForm.IsPosSemidef.self_eq_zero_iff`,
   `LinearMap.BilinForm.IsPosSemidef.sq_apply_le_mul_self`,
   `LinearMap.BilinForm.IsPosSemidef.sqrt_self_add_le`).
2. $\{1, 0\}$-orthogonal bases (`LinearMap.BilinForm.IsOneZeroOrthoBasis`), their invariance under
   reindexing and linear equivalences, positive semidefiniteness of forms admitting finite
   $\{1, 0\}$-orthogonal bases, and finite-dimensional real diagonalization
   (`LinearMap.BilinForm.IsPosSemidef.oneZeroOrthoBasis`,
   `LinearMap.BilinForm.IsPosSemidef.exists_ortho_basis_indicator`).
3. $L$-orthogonal subspace projections (`LinearMap.BilinForm.IsSubspaceProj`), their $L$-symmetry,
   orthogonal-complement residual property, Pythagorean identity, and contraction bounds, together
   with the canonical finite-dimensional projection `LinearMap.BilinForm.IsPosSemidef.subspaceProj`
   with kernel $W^{\perp_L}$ and existence of idempotent linear retractions onto $W$.
4. Explicit nontrivial positive and negative witnesses on `Fin 2 → ℝ` for both
   `LinearMap.BilinForm.IsOneZeroOrthoBasis` and `LinearMap.BilinForm.IsSubspaceProj`.

## Main declarations

* `LinearMap.BilinForm.IsOneZeroOrthoBasis`,
  `LinearMap.BilinForm.IsPosSemidef.oneZeroOrthoBasis`,
  `LinearMap.BilinForm.IsPosSemidef.exists_ortho_basis_indicator`: $\{1, 0\}$-orthogonal bases and
  finite-dimensional diagonalization of symmetric positive semidefinite real bilinear forms.
* `LinearMap.BilinForm.IsSubspaceProj`, `LinearMap.BilinForm.IsPosSemidef.subspaceProj`,
  `LinearMap.BilinForm.IsPosSemidef.ker_subspaceProj`,
  `LinearMap.BilinForm.IsPosSemidef.exists_isSubspaceProj_ker_ge`,
  `LinearMap.BilinForm.IsPosSemidef.exists_isSubspaceProj_retraction`: $L$-orthogonal subspace
  projections, prescribed-kernel projections, and idempotent linear retractions.
* `LinearMap.BilinForm.IsPosSemidef.self_eq_zero_iff`,
  `LinearMap.BilinForm.IsPosSemidef.mem_ker_iff_self_eq_zero`,
  `LinearMap.BilinForm.IsPosSemidef.sq_apply_le_mul_self`,
  `LinearMap.BilinForm.IsPosSemidef.abs_apply_le_sqrt_mul_sqrt`,
  `LinearMap.BilinForm.IsPosSemidef.sqrt_self_add_le`: isotropic radical, Cauchy–Schwarz
  inequalities, and quadratic seminorm triangle inequality.
-/

@[expose] public section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

section Semiring

variable {R M N ι ι' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Pulling back a symmetric positive semidefinite bilinear form along an $R$-linear map preserves
symmetry and positive semidefiniteness. -/
theorem IsPosSemidef.comp [LE R] {L : BilinForm R N} (hL : L.IsPosSemidef) (f : M →ₗ[R] N) :
    (L.comp f f).IsPosSemidef :=
  ⟨⟨fun x y ↦ hL.isSymm.eq (f x) (f y)⟩, ⟨fun x ↦ hL.isNonneg.nonneg (f x)⟩⟩

/-- Restricting a symmetric positive semidefinite bilinear form to an $R$-submodule preserves
symmetry and positive semidefiniteness. -/
theorem IsPosSemidef.restrict [LE R] {L : BilinForm R M} (hL : L.IsPosSemidef)
    (W : Submodule R M) : (L.restrict W).IsPosSemidef :=
  ⟨hL.isSymm.restrict W, ⟨fun x ↦ hL.isNonneg.nonneg x⟩⟩

/-- Let $L$ be a bilinear form on an $R$-module $M$ over a commutative semiring $R$, and let
$b = (b_i)_{i \in \iota}$ be a finite $L$-orthogonal basis of $M$. Then
$L(x, y) = \sum_{i \in \iota} x_i y_i L(b_i, b_i)$, where $x_i$ and $y_i$ denote the coordinates of
$x$ and $y$ in the basis $b$. -/
theorem apply_eq_sum_repr_of_isOrthoᵢ [Fintype ι] {L : BilinForm R M} {b : Module.Basis ι R M}
    (hb : L.IsOrthoᵢ b) (x y : M) :
    L x y = ∑ i, b.repr x i * b.repr y i * L (b i) (b i) := by
  classical
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp_rw [sum_left, sum_right, smul_left, smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · exact (mul_assoc (b.repr x i) (b.repr y i) (L (b i) (b i))).symm
  · exact fun j _ hji ↦ by rw [hb hji.symm, mul_zero, mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Quadratic coordinate expansion $L(x, x) = \sum_{i \in \iota} x_i^2 L(b_i, b_i)$ in a finite
$L$-orthogonal basis $b$ over a commutative semiring $R$. -/
theorem self_apply_eq_sum_sq_repr_of_isOrthoᵢ [Fintype ι] {L : BilinForm R M}
    {b : Module.Basis ι R M} (hb : L.IsOrthoᵢ b) (x : M) :
    L x x = ∑ i, b.repr x i ^ 2 * L (b i) (b i) := by
  rw [apply_eq_sum_repr_of_isOrthoᵢ hb]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sq]

/-- Let $L$ be a bilinear form on an $R$-module $M$. A basis $b = (b_i)_{i \in \iota}$ of $M$ is a
$\{1, 0\}$-orthogonal basis for $L$ if $L(b_i, b_j) = 0$ for all $i \neq j$ and
$L(b_i, b_i) \in \{1, 0\}$ for every $i \in \iota$. -/
def IsOneZeroOrthoBasis (L : BilinForm R M) (b : Module.Basis ι R M) : Prop :=
  L.IsOrthoᵢ b ∧ ∀ i, L (b i) (b i) = 1 ∨ L (b i) (b i) = 0

/-- Logical characterization of `LinearMap.BilinForm.IsOneZeroOrthoBasis`. -/
@[grind =]
theorem isOneZeroOrthoBasis_iff {L : BilinForm R M} {b : Module.Basis ι R M} :
    L.IsOneZeroOrthoBasis b ↔ L.IsOrthoᵢ b ∧ ∀ i, L (b i) (b i) = 1 ∨ L (b i) (b i) = 0 :=
  Iff.rfl

/-- Every $\{1, 0\}$-orthogonal basis for $L$ is $L$-orthogonal. -/
theorem IsOneZeroOrthoBasis.isOrthoᵢ {L : BilinForm R M} {b : Module.Basis ι R M}
    (hb : L.IsOneZeroOrthoBasis b) : L.IsOrthoᵢ b :=
  hb.1

/-- Every basis vector in a $\{1, 0\}$-orthogonal basis has self-pairing equal to $1$ or $0$. -/
theorem IsOneZeroOrthoBasis.self_eq_one_or_zero {L : BilinForm R M} {b : Module.Basis ι R M}
    (hb : L.IsOneZeroOrthoBasis b) (i : ι) : L (b i) (b i) = 1 ∨ L (b i) (b i) = 0 :=
  hb.2 i

/-- Every basis of $M$ is a $\{1, 0\}$-orthogonal basis for the zero bilinear form. -/
theorem isOneZeroOrthoBasis_zero (b : Module.Basis ι R M) :
    (0 : BilinForm R M).IsOneZeroOrthoBasis b :=
  ⟨fun _ _ _ ↦ rfl, fun _ ↦ Or.inr rfl⟩

/-- Reindexing a $\{1, 0\}$-orthogonal basis along a bijection preserves
`LinearMap.BilinForm.IsOneZeroOrthoBasis`. -/
theorem IsOneZeroOrthoBasis.reindex {L : BilinForm R M} {b : Module.Basis ι R M}
    (hb : L.IsOneZeroOrthoBasis b) (e : ι ≃ ι') : L.IsOneZeroOrthoBasis (b.reindex e) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [Function.onFun, Module.Basis.reindex_apply]
    exact hb.isOrthoᵢ (e.symm.injective.ne hij)
  · simpa only [Module.Basis.reindex_apply] using hb.self_eq_one_or_zero (e.symm i)

/-- Equivalence invariance of `LinearMap.BilinForm.IsOneZeroOrthoBasis` under basis reindexing. -/
theorem isOneZeroOrthoBasis_reindex_iff {L : BilinForm R M} {b : Module.Basis ι R M} (e : ι ≃ ι') :
    L.IsOneZeroOrthoBasis (b.reindex e) ↔ L.IsOneZeroOrthoBasis b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reindex e⟩
  have hb_eq : (b.reindex e).reindex e.symm = b := by
    ext i
    simp
  exact hb_eq ▸ h.reindex e.symm

/-- Transporting a $\{1, 0\}$-orthogonal basis along an $R$-linear equivalence preserves
`LinearMap.BilinForm.IsOneZeroOrthoBasis`. -/
theorem IsOneZeroOrthoBasis.congr {L : BilinForm R M} {b : Module.Basis ι R M}
    (hb : L.IsOneZeroOrthoBasis b) (e : M ≃ₗ[R] N) :
    (BilinForm.congr e L).IsOneZeroOrthoBasis (b.map e) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [Function.onFun, congr_apply, Module.Basis.map_apply, LinearEquiv.symm_apply_apply]
    exact hb.isOrthoᵢ hij
  · simpa only [congr_apply, Module.Basis.map_apply, LinearEquiv.symm_apply_apply] using
      hb.self_eq_one_or_zero i

/-- Equivalence invariance of `LinearMap.BilinForm.IsOneZeroOrthoBasis` under `BilinForm.congr`. -/
theorem isOneZeroOrthoBasis_congr_iff {L : BilinForm R M} {b : Module.Basis ι R M} (e : M ≃ₗ[R] N) :
    (BilinForm.congr e L).IsOneZeroOrthoBasis (b.map e) ↔ L.IsOneZeroOrthoBasis b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.congr e⟩
  have hL_eq : BilinForm.congr e.symm (BilinForm.congr e L) = L := by
    ext x y
    simp
  have hb_eq : (b.map e).map e.symm = b := by
    ext i
    simp
  exact hL_eq ▸ hb_eq ▸ h.congr e.symm

/-- Over a preordered commutative semiring satisfying $0 \le 1$, every vector of a
$\{1, 0\}$-orthogonal basis has nonnegative self-pairing. -/
theorem IsOneZeroOrthoBasis.self_nonneg [Preorder R] [ZeroLEOneClass R] {L : BilinForm R M}
    {b : Module.Basis ι R M} (hb : L.IsOneZeroOrthoBasis b) (i : ι) : 0 ≤ L (b i) (b i) := by
  rcases hb.self_eq_one_or_zero i with h | h <;> simp [h]

/-- Let $L$ be a bilinear form on an $R$-module $M$ and let $W \le M$ be a submodule. An $R$-linear
endomorphism $P : M \to M$ is an $L$-orthogonal projection into $W$ if $\mathrm{im}(P) \subseteq W$
and $L(x, w) = L(P x, w)$ for all $x \in M$ and $w \in W$. -/
def IsSubspaceProj (L : BilinForm R M) (W : Submodule R M) (P : M →ₗ[R] M) : Prop :=
  LinearMap.range P ≤ W ∧ ∀ x : M, ∀ w ∈ W, L x w = L (P x) w

/-- Logical characterization of `LinearMap.BilinForm.IsSubspaceProj`. -/
@[grind =]
theorem isSubspaceProj_iff {L : BilinForm R M} {W : Submodule R M} {P : M →ₗ[R] M} :
    L.IsSubspaceProj W P ↔ LinearMap.range P ≤ W ∧ ∀ x : M, ∀ w ∈ W, L x w = L (P x) w :=
  Iff.rfl

/-- The range of an $L$-orthogonal projection into $W$ is contained in $W$. -/
theorem IsSubspaceProj.range_le {L : BilinForm R M} {W : Submodule R M} {P : M →ₗ[R] M}
    (hP : L.IsSubspaceProj W P) : LinearMap.range P ≤ W :=
  hP.1

/-- Every image vector $P x$ of an $L$-orthogonal projection into $W$ lies in $W$. -/
theorem IsSubspaceProj.apply_mem {L : BilinForm R M} {W : Submodule R M} {P : M →ₗ[R] M}
    (hP : L.IsSubspaceProj W P) (x : M) : P x ∈ W :=
  hP.range_le (LinearMap.mem_range_self P x)

/-- Left projection identity $L(x, w) = L(P x, w)$ for $w \in W$. -/
theorem IsSubspaceProj.apply_eq {L : BilinForm R M} {W : Submodule R M} {P : M →ₗ[R] M}
    (hP : L.IsSubspaceProj W P) (x : M) {w : M} (hw : w ∈ W) : L x w = L (P x) w :=
  hP.2 x w hw

/-- Right projection identity $L(w, x) = L(w, P x)$ for $w \in W$ when $L$ is symmetric. -/
theorem IsSubspaceProj.apply_eq_right {L : BilinForm R M} (hL : L.IsSymm) {W : Submodule R M}
    {P : M →ₗ[R] M} (hP : L.IsSubspaceProj W P) {w : M} (hw : w ∈ W) (x : M) :
    L w x = L w (P x) := by
  rw [hL.eq w x, hP.apply_eq x hw, hL.eq (P x) w]

/-- Symmetry of an $L$-orthogonal projection $P$ under a symmetric bilinear form $L$:
$L(P x, y) = L(x, P y)$ for all $x, y \in M$. -/
theorem IsSubspaceProj.apply_comm {L : BilinForm R M} (hL : L.IsSymm) {W : Submodule R M}
    {P : M →ₗ[R] M} (hP : L.IsSubspaceProj W P) (x y : M) : L (P x) y = L x (P y) := by
  rw [hP.apply_eq_right hL (hP.apply_mem x) y, ← hP.apply_eq x (hP.apply_mem y)]

/-- The zero endomorphism is an $L$-orthogonal projection into the zero submodule $\bot$. -/
theorem isSubspaceProj_bot_zero (L : BilinForm R M) : L.IsSubspaceProj ⊥ 0 := by
  refine ⟨by simp, fun x w hw ↦ ?_⟩
  rw [(Submodule.mem_bot R).mp hw, zero_right, zero_right]

/-- The identity endomorphism is an $L$-orthogonal projection into the full module $\top$. -/
theorem isSubspaceProj_top_id (L : BilinForm R M) : L.IsSubspaceProj ⊤ LinearMap.id :=
  ⟨le_top, fun _ _ _ ↦ rfl⟩

/-- Transporting an $L$-orthogonal projection along an $R$-linear equivalence preserves
`LinearMap.BilinForm.IsSubspaceProj`. -/
theorem IsSubspaceProj.congr {L : BilinForm R M} {W : Submodule R M} {P : M →ₗ[R] M}
    (hP : L.IsSubspaceProj W P) (e : M ≃ₗ[R] N) :
    (BilinForm.congr e L).IsSubspaceProj (W.map e.toLinearMap) (e.conj P) := by
  refine ⟨?_, fun x w hw ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨P (e.symm y), hP.apply_mem (e.symm y), by simp [LinearEquiv.conj_apply]⟩
  · rcases hw with ⟨u, hu, rfl⟩
    simp only [congr_apply, LinearEquiv.conj_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.comp_apply,
      LinearEquiv.symm_apply_apply]
    exact hP.apply_eq (e.symm x) hu

/-- Equivalence invariance of `LinearMap.BilinForm.IsSubspaceProj` under `BilinForm.congr`. -/
theorem isSubspaceProj_congr_iff {L : BilinForm R M} {W : Submodule R M} {P : M →ₗ[R] M}
    (e : M ≃ₗ[R] N) :
    (BilinForm.congr e L).IsSubspaceProj (W.map e.toLinearMap) (e.conj P) ↔
      L.IsSubspaceProj W P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.congr e⟩
  have h' := h.congr e.symm
  have hW : (W.map e.toLinearMap).map e.symm.toLinearMap = W := by
    ext x
    simp
  have hP' : e.symm.conj (e.conj P) = P := by
    ext x
    simp [LinearEquiv.conj_apply]
  simpa only [congr_congr, e.self_trans_symm, congr_refl, LinearEquiv.refl_apply, hW, hP'] using h'

end Semiring

section Ring

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {L : BilinForm R M} {W : Submodule R M} {P : M →ₗ[R] M}

/-- Residual orthogonality $L(x - P x, w) = 0$ against every $w \in W$ for an $L$-orthogonal
projection $P$ into $W$. -/
theorem IsSubspaceProj.sub_apply_eq_zero (hP : L.IsSubspaceProj W P) (x : M) {w : M} (hw : w ∈ W) :
    L (x - P x) w = 0 := by
  rw [sub_left, hP.apply_eq x hw, sub_self]

/-- For a symmetric bilinear form $L$ over a commutative ring $R$ and an $L$-orthogonal projection
$P$ into $W \le M$, every $x \in M$ satisfies $x - P x \in W^{\perp_L}$
(`LinearMap.BilinForm.orthogonal`). -/
theorem IsSubspaceProj.sub_mem_orthogonal (hL : L.IsSymm) (hP : L.IsSubspaceProj W P) (x : M) :
    x - P x ∈ L.orthogonal W := by
  rw [mem_orthogonal_iff]
  intro w hw
  rw [hL.eq]
  exact hP.sub_apply_eq_zero x hw

/-- Pythagorean identity for an $L$-orthogonal projection $P$ into $W$ under a symmetric bilinear
form $L$ over a commutative ring $R$: $L(x, x) = L(P x, P x) + L(x - P x, x - P x)$. -/
theorem IsSubspaceProj.pythagorean (hL : L.IsSymm) (hP : L.IsSubspaceProj W P) (x : M) :
    L x x = L (P x) (P x) + L (x - P x) (x - P x) := by
  have hortho : L (x - P x) (P x) = 0 := hP.sub_apply_eq_zero x (hP.apply_mem x)
  have hdecomp : L x x = L (P x + (x - P x)) (P x + (x - P x)) := by simp
  rw [hdecomp, add_left, add_right, add_right, hL.eq (P x) (x - P x), hortho, add_zero, zero_add]

end Ring

section OrderedRing

variable {R M ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M]

/-- Cauchy–Schwarz inequality in squared form for a symmetric positive semidefinite bilinear form
$L$ over a linearly ordered commutative ring: $(L(x, y))^2 \le L(x, x) L(y, y)$. -/
theorem IsPosSemidef.sq_apply_le_mul_self {L : BilinForm R M} (hL : L.IsPosSemidef) (x y : M) :
    L x y ^ 2 ≤ L x x * L y y :=
  L.apply_sq_le_of_symm hL.nonneg (isSymm_iff.mp hL.isSymm) x y

/-- For a symmetric positive semidefinite bilinear form $L$ over a linearly ordered commutative
ring, $x \in \ker L$ if and only if $L(x, x) = 0$. -/
theorem IsPosSemidef.mem_ker_iff_self_eq_zero {L : BilinForm R M} (hL : L.IsPosSemidef) (x : M) :
    x ∈ LinearMap.ker L ↔ L x x = 0 :=
  (L.apply_apply_same_eq_zero_iff hL.nonneg (isSymm_iff.mp hL.isSymm)).symm

/-- Let $L$ be a symmetric positive semidefinite bilinear form over a linearly ordered commutative
ring. A vector $x \in M$ satisfies $L(x, x) = 0$ if and only if $L(x, y) = 0$ for every $y \in M$.
-/
theorem IsPosSemidef.self_eq_zero_iff {L : BilinForm R M} (hL : L.IsPosSemidef) (x : M) :
    L x x = 0 ↔ ∀ y, L x y = 0 := by
  rw [← hL.mem_ker_iff_self_eq_zero, LinearMap.mem_ker, DFunLike.ext_iff]
  rfl

/-- Let $L$ be a symmetric positive semidefinite bilinear form over a linearly ordered commutative
ring. If $L(x, x) = 0$, then $L(x, y) = 0$ for every $y \in M$. -/
theorem IsPosSemidef.apply_eq_zero_of_self_eq_zero_left {L : BilinForm R M} (hL : L.IsPosSemidef)
    {x : M} (hx : L x x = 0) (y : M) : L x y = 0 :=
  (hL.self_eq_zero_iff x).mp hx y

/-- Let $L$ be a symmetric positive semidefinite bilinear form over a linearly ordered commutative
ring. If $L(y, y) = 0$, then $L(x, y) = 0$ for every $x \in M$. -/
theorem IsPosSemidef.apply_eq_zero_of_self_eq_zero_right {L : BilinForm R M} (hL : L.IsPosSemidef)
    {y : M} (hy : L y y = 0) (x : M) : L x y = 0 := by
  rw [hL.isSymm.eq]
  exact hL.apply_eq_zero_of_self_eq_zero_left hy x

/-- For a symmetric positive semidefinite bilinear form $L$ over a linearly ordered commutative
ring, $x$ belongs to the orthogonal complement $M^{\perp_L}$ (`LinearMap.BilinForm.orthogonal`) if
and only if $L(x, x) = 0$. -/
theorem IsPosSemidef.mem_orthogonal_top_iff_self_eq_zero {L : BilinForm R M} (hL : L.IsPosSemidef)
    (x : M) : x ∈ L.orthogonal ⊤ ↔ L x x = 0 := by
  rw [orthogonal_top_eq_ker hL.isSymm.isRefl, hL.mem_ker_iff_self_eq_zero]

/-- Any bilinear form over a linearly ordered commutative ring admitting a finite
$\{1, 0\}$-orthogonal basis is symmetric and positive semidefinite. -/
theorem IsOneZeroOrthoBasis.isPosSemidef [Finite ι] {L : BilinForm R M} {b : Module.Basis ι R M}
    (hb : L.IsOneZeroOrthoBasis b) : L.IsPosSemidef := by
  cases nonempty_fintype ι
  refine ⟨(isSymm_iff_basis b).mpr fun i j ↦ ?_, ⟨fun x ↦ ?_⟩⟩
  · by_cases hij : i = j
    · subst hij; rfl
    · rw [hb.isOrthoᵢ hij, hb.isOrthoᵢ (Ne.symm hij)]
  · rw [self_apply_eq_sum_sq_repr_of_isOrthoᵢ hb.isOrthoᵢ]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hb.self_nonneg i)

/-- Contraction bound $L(P x, P x) \le L(x, x)$ for an $L$-orthogonal projection $P$ under a
symmetric positive semidefinite bilinear form $L$ over a linearly ordered commutative ring. -/
theorem IsSubspaceProj.self_apply_le {L : BilinForm R M} {W : Submodule R M} {P : M →ₗ[R] M}
    (hL : L.IsPosSemidef) (hP : L.IsSubspaceProj W P) (x : M) : L (P x) (P x) ≤ L x x := by
  rw [hP.pythagorean hL.isSymm x]
  exact le_add_of_nonneg_right (hL.nonneg (x - P x))

/-- Complementary contraction bound $L(x - P x, x - P x) \le L(x, x)$ for an $L$-orthogonal
projection $P$ under a symmetric positive semidefinite bilinear form $L$ over a linearly ordered
commutative ring. -/
theorem IsSubspaceProj.self_sub_apply_le {L : BilinForm R M} {W : Submodule R M} {P : M →ₗ[R] M}
    (hL : L.IsPosSemidef) (hP : L.IsSubspaceProj W P) (x : M) : L (x - P x) (x - P x) ≤ L x x := by
  rw [hP.pythagorean hL.isSymm x]
  exact le_add_of_nonneg_left (hL.nonneg (P x))

end OrderedRing

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Cauchy–Schwarz inequality for a symmetric positive semidefinite real bilinear form $L$:
$|L(x, y)| \le \sqrt{L(x, x)} \sqrt{L(y, y)}$ for all $x, y \in V$. -/
theorem IsPosSemidef.abs_apply_le_sqrt_mul_sqrt {L : BilinForm ℝ V} (hL : L.IsPosSemidef)
    (x y : V) : |L x y| ≤ Real.sqrt (L x x) * Real.sqrt (L y y) := by
  rw [← Real.sqrt_mul (hL.nonneg x)]
  exact Real.abs_le_sqrt (hL.sq_apply_le_mul_self x y)

/-- Absolute-value homogeneity $\sqrt{L(c \cdot x, c \cdot x)} = |c| \sqrt{L(x, x)}$ for any real
bilinear form $L$ (giving positive homogeneity of the quadratic seminorm when $L$ is nonnegative).
-/
theorem sqrt_self_smul (L : BilinForm ℝ V) (c : ℝ) (x : V) :
    Real.sqrt (L (c • x) (c • x)) = |c| * Real.sqrt (L x x) := by
  have heq : L (c • x) (c • x) = c ^ 2 * L x x := by
    simp only [smul_left, smul_right]
    ring
  rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Triangle inequality for the quadratic seminorm $x \mapsto \sqrt{L(x, x)}$ of a symmetric
positive semidefinite real bilinear form $L$. -/
theorem IsPosSemidef.sqrt_self_add_le {L : BilinForm ℝ V} (hL : L.IsPosSemidef) (x y : V) :
    Real.sqrt (L (x + y) (x + y)) ≤ Real.sqrt (L x x) + Real.sqrt (L y y) := by
  have hrhs : 0 ≤ Real.sqrt (L x x) + Real.sqrt (L y y) := by positivity
  rw [← Real.sqrt_sq hrhs]
  refine Real.sqrt_le_sqrt ?_
  have hexp : L (x + y) (x + y) = L x x + 2 * L x y + L y y := by
    simp only [add_left, add_right, hL.isSymm.eq y x]
    ring
  have hcs : L x y ≤ Real.sqrt (L x x) * Real.sqrt (L y y) :=
    (le_abs_self _).trans (hL.abs_apply_le_sqrt_mul_sqrt x y)
  have hsq : (Real.sqrt (L x x) + Real.sqrt (L y y)) ^ 2 =
      L x x + 2 * (Real.sqrt (L x x) * Real.sqrt (L y y)) + L y y := by
    rw [add_sq, Real.sq_sqrt (hL.nonneg x), Real.sq_sqrt (hL.nonneg y)]
    ring
  linarith

/-- Difference triangle inequality $\sqrt{L(x - y, x - y)} \le \sqrt{L(x, x)} + \sqrt{L(y, y)}$ for
a symmetric positive semidefinite real bilinear form $L$. -/
theorem IsPosSemidef.sqrt_self_sub_le {L : BilinForm ℝ V} (hL : L.IsPosSemidef) (x y : V) :
    Real.sqrt (L (x - y) (x - y)) ≤ Real.sqrt (L x x) + Real.sqrt (L y y) := by
  simpa only [sub_eq_add_neg, neg_left, neg_right, neg_neg] using hL.sqrt_self_add_le x (-y)

/-- Square-root contraction bound $\sqrt{L(P x, P x)} \le \sqrt{L(x, x)}$ for an $L$-orthogonal
projection $P$ under a symmetric positive semidefinite real bilinear form $L$. -/
theorem IsSubspaceProj.sqrt_self_apply_le {L : BilinForm ℝ V} {W : Submodule ℝ V} {P : V →ₗ[ℝ] V}
    (hL : L.IsPosSemidef) (hP : L.IsSubspaceProj W P) (x : V) :
    Real.sqrt (L (P x) (P x)) ≤ Real.sqrt (L x x) :=
  Real.sqrt_le_sqrt (hP.self_apply_le hL x)

/-- Complementary square-root contraction bound $\sqrt{L(x - P x, x - P x)} \le \sqrt{L(x, x)}$ for
an $L$-orthogonal projection $P$ under a symmetric positive semidefinite real bilinear form $L$. -/
theorem IsSubspaceProj.sqrt_self_sub_apply_le {L : BilinForm ℝ V} {W : Submodule ℝ V}
    {P : V →ₗ[ℝ] V} (hL : L.IsPosSemidef) (hP : L.IsSubspaceProj W P) (x : V) :
    Real.sqrt (L (x - P x) (x - P x)) ≤ Real.sqrt (L x x) :=
  Real.sqrt_le_sqrt (hP.self_sub_apply_le hL x)

end Real

section FiniteDimensional

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {L : BilinForm ℝ V}

/-- Every symmetric positive semidefinite bilinear form $L$ on a finite-dimensional real vector
space $V$ admits a $\{1, 0\}$-orthogonal basis indexed by `Fin (Module.finrank ℝ V)`. -/
theorem IsPosSemidef.exists_isOneZeroOrthoBasis (hL : L.IsPosSemidef) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V, L.IsOneZeroOrthoBasis b := by
  classical
  obtain ⟨v, hv⟩ := exists_orthogonal_basis (isSymm_iff.mp hL.isSymm)
  let u : Fin (Module.finrank ℝ V) → ℝˣ := fun i ↦
    if h : L (v i) (v i) = 0 then 1
    else Units.mk0 (Real.sqrt (L (v i) (v i)))⁻¹
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hL.nonneg (v i)) (Ne.symm h))))
  refine ⟨v.unitsSMul u, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [Function.onFun, Module.Basis.unitsSMul_apply, Units.smul_def, smul_left, smul_right,
      hv hij, mul_zero]
  · simp only [Module.Basis.unitsSMul_apply, Units.smul_def, smul_left, smul_right]
    by_cases hi : L (v i) (v i) = 0
    · right; simp [u, hi]
    · left
      have hpos : 0 < L (v i) (v i) := lt_of_le_of_ne (hL.nonneg (v i)) (Ne.symm hi)
      simp only [u, hi, ↓reduceDIte, Units.val_mk0]
      calc
        (Real.sqrt (L (v i) (v i)))⁻¹ * ((Real.sqrt (L (v i) (v i)))⁻¹ * L (v i) (v i)) =
            (Real.sqrt (L (v i) (v i)) * Real.sqrt (L (v i) (v i)))⁻¹ * L (v i) (v i) := by ring
        _ = (L (v i) (v i))⁻¹ * L (v i) (v i) := by rw [Real.mul_self_sqrt hpos.le]
        _ = 1 := inv_mul_cancel₀ hi

/-- Chosen $\{1, 0\}$-orthogonal basis for a symmetric positive semidefinite bilinear form $L$ on a
finite-dimensional real vector space $V$. -/
noncomputable def IsPosSemidef.oneZeroOrthoBasis (hL : L.IsPosSemidef) :
    Module.Basis (Fin (Module.finrank ℝ V)) ℝ V :=
  hL.exists_isOneZeroOrthoBasis.choose

/-- The chosen basis `LinearMap.BilinForm.IsPosSemidef.oneZeroOrthoBasis` satisfies
`LinearMap.BilinForm.IsOneZeroOrthoBasis`. -/
theorem IsPosSemidef.isOneZeroOrthoBasis_oneZeroOrthoBasis (hL : L.IsPosSemidef) :
    L.IsOneZeroOrthoBasis hL.oneZeroOrthoBasis :=
  hL.exists_isOneZeroOrthoBasis.choose_spec

/-- The chosen basis `LinearMap.BilinForm.IsPosSemidef.oneZeroOrthoBasis` is $L$-orthogonal. -/
theorem IsPosSemidef.isOrthoᵢ_oneZeroOrthoBasis (hL : L.IsPosSemidef) :
    L.IsOrthoᵢ hL.oneZeroOrthoBasis :=
  hL.isOneZeroOrthoBasis_oneZeroOrthoBasis.isOrthoᵢ

/-- Each basis vector of `LinearMap.BilinForm.IsPosSemidef.oneZeroOrthoBasis` has self-pairing $1$
or $0$. -/
theorem IsPosSemidef.oneZeroOrthoBasis_self_eq_one_or_zero (hL : L.IsPosSemidef)
    (i : Fin (Module.finrank ℝ V)) :
    L (hL.oneZeroOrthoBasis i) (hL.oneZeroOrthoBasis i) = 1 ∨
      L (hL.oneZeroOrthoBasis i) (hL.oneZeroOrthoBasis i) = 0 :=
  hL.isOneZeroOrthoBasis_oneZeroOrthoBasis.self_eq_one_or_zero i

/-- Indicator-subset form of $\{1, 0\}$-orthogonal diagonalization: for any symmetric positive
semidefinite bilinear form $L$ on a finite-dimensional real vector space $V$, there exist a basis
$b$ of $V$ and a subset $A$ of indices such that $L(b_i, b_j) = 1$ if $i = j \in A$ and $0$
otherwise. -/
theorem IsPosSemidef.exists_ortho_basis_indicator (hL : L.IsPosSemidef) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
      (A : Finset (Fin (Module.finrank ℝ V))),
      ∀ i j, L (b i) (b j) = if i = j ∧ i ∈ A then 1 else 0 := by
  have hb := hL.isOneZeroOrthoBasis_oneZeroOrthoBasis
  refine ⟨hL.oneZeroOrthoBasis,
    Finset.univ.filter fun i ↦ L (hL.oneZeroOrthoBasis i) (hL.oneZeroOrthoBasis i) = 1,
    fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    rcases hb.self_eq_one_or_zero i with h1 | h0 <;> simp [*]
  · rw [hb.isOrthoᵢ hij]
    simp [hij]

/-- Canonical $L$-orthogonal subspace projection into $W \le V$ for a symmetric positive
semidefinite bilinear form $L$ on a finite-dimensional real vector space $V$, defined using a
$\{1, 0\}$-orthogonal basis $(b_i)$ of $(W, L|_W)$ by $P_W(x) = \sum_i L(x, b_i) b_i$. Its kernel
equals the $L$-orthogonal complement $W^{\perp_L}$ (`LinearMap.BilinForm.orthogonal`). -/
noncomputable def IsPosSemidef.subspaceProj (hL : L.IsPosSemidef) (W : Submodule ℝ V) : V →ₗ[ℝ] V :=
  ∑ i : Fin (Module.finrank ℝ W),
    LinearMap.smulRight (L.flip ((hL.restrict W).oneZeroOrthoBasis i : V))
      ((hL.restrict W).oneZeroOrthoBasis i : V)

/-- Unfolding definition of `LinearMap.BilinForm.IsPosSemidef.subspaceProj`. -/
theorem IsPosSemidef.subspaceProj_def (hL : L.IsPosSemidef) (W : Submodule ℝ V) :
    hL.subspaceProj W = ∑ i : Fin (Module.finrank ℝ W),
      LinearMap.smulRight (L.flip ((hL.restrict W).oneZeroOrthoBasis i : V))
        ((hL.restrict W).oneZeroOrthoBasis i : V) :=
  rfl

/-- Coordinate formula for `LinearMap.BilinForm.IsPosSemidef.subspaceProj` at $x \in V$. -/
@[simp, grind =]
theorem IsPosSemidef.subspaceProj_apply (hL : L.IsPosSemidef) (W : Submodule ℝ V) (x : V) :
    hL.subspaceProj W x = ∑ i : Fin (Module.finrank ℝ W),
      L x ((hL.restrict W).oneZeroOrthoBasis i : V) •
        ((hL.restrict W).oneZeroOrthoBasis i : V) := by
  simp [IsPosSemidef.subspaceProj]

/-- Every image vector `hL.subspaceProj W x` belongs to $W$. -/
theorem IsPosSemidef.subspaceProj_mem (hL : L.IsPosSemidef) (W : Submodule ℝ V) (x : V) :
    hL.subspaceProj W x ∈ W := by
  rw [hL.subspaceProj_apply]
  exact Submodule.sum_mem W fun i _ ↦
    Submodule.smul_mem W _ ((hL.restrict W).oneZeroOrthoBasis i).property

/-- The range of `LinearMap.BilinForm.IsPosSemidef.subspaceProj` is contained in $W$. -/
theorem IsPosSemidef.range_subspaceProj_le (hL : L.IsPosSemidef) (W : Submodule ℝ V) :
    LinearMap.range (hL.subspaceProj W) ≤ W := by
  rintro _ ⟨x, rfl⟩
  exact hL.subspaceProj_mem W x

/-- The canonical projection `LinearMap.BilinForm.IsPosSemidef.subspaceProj` satisfies
`LinearMap.BilinForm.IsSubspaceProj`. -/
theorem IsPosSemidef.isSubspaceProj_subspaceProj (hL : L.IsPosSemidef) (W : Submodule ℝ V) :
    L.IsSubspaceProj W (hL.subspaceProj W) := by
  refine ⟨hL.range_subspaceProj_le W, fun x w hw ↦ ?_⟩
  have hb := (hL.restrict W).isOneZeroOrthoBasis_oneZeroOrthoBasis
  have hbasis : ∀ j : Fin (Module.finrank ℝ W),
      L x ((hL.restrict W).oneZeroOrthoBasis j : V) =
        L (hL.subspaceProj W x) ((hL.restrict W).oneZeroOrthoBasis j : V) := fun j ↦ by
    rw [hL.subspaceProj_apply, sum_left]
    simp_rw [smul_left]
    rw [Finset.sum_eq_single j]
    · rcases hb.self_eq_one_or_zero j with h1 | h0
      · rw [restrict_apply, LinearMap.domRestrict_apply] at h1
        rw [h1, mul_one]
      · rw [restrict_apply, LinearMap.domRestrict_apply] at h0
        rw [h0, mul_zero, hL.apply_eq_zero_of_self_eq_zero_right h0 x]
    · intro i _ hij
      have hortho := hb.isOrthoᵢ hij
      rw [Function.onFun, restrict_apply, LinearMap.domRestrict_apply] at hortho
      rw [hortho, mul_zero]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have hw_eq : w = ∑ j : Fin (Module.finrank ℝ W),
      (hL.restrict W).oneZeroOrthoBasis.repr ⟨w, hw⟩ j •
        ((hL.restrict W).oneZeroOrthoBasis j : V) := by
    simpa only [map_sum, LinearMap.map_smul, Submodule.coe_subtype] using
      (congr_arg W.subtype ((hL.restrict W).oneZeroOrthoBasis.sum_repr ⟨w, hw⟩)).symm
  rw [hw_eq, sum_right, sum_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_right, smul_right, hbasis j]

/-- The kernel of `LinearMap.BilinForm.IsPosSemidef.subspaceProj` equals the $L$-orthogonal
complement $W^{\perp_L}$ (`LinearMap.BilinForm.orthogonal`). -/
theorem IsPosSemidef.ker_subspaceProj (hL : L.IsPosSemidef) (W : Submodule ℝ V) :
    LinearMap.ker (hL.subspaceProj W) = L.orthogonal W := by
  ext x
  simp only [LinearMap.mem_ker, mem_orthogonal_iff]
  refine ⟨fun hx w hw ↦ ?_, fun hx ↦ ?_⟩
  · rw [hL.isSymm.eq w x, (hL.isSubspaceProj_subspaceProj W).apply_eq x hw, hx, zero_left]
  · rw [hL.subspaceProj_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : L x ((hL.restrict W).oneZeroOrthoBasis i : V) = 0 := by
      rw [hL.isSymm.eq]
      exact hx _ ((hL.restrict W).oneZeroOrthoBasis i).property
    rw [hi, zero_smul]

/-- `LinearMap.BilinForm.IsPosSemidef.subspaceProj` vanishes on $x$ if and only if $L(x, w) = 0$
for all $w \in W$. -/
theorem IsPosSemidef.subspaceProj_eq_zero_iff (hL : L.IsPosSemidef) (W : Submodule ℝ V) (x : V) :
    hL.subspaceProj W x = 0 ↔ ∀ w ∈ W, L x w = 0 := by
  rw [← LinearMap.mem_ker, hL.ker_subspaceProj, mem_orthogonal_iff]
  exact forall₂_congr fun w _ ↦ hL.isSymm.eq_iff.symm

/-- Any submodule $H$ contained in the $L$-orthogonal complement $W^{\perp_L}$
(`LinearMap.BilinForm.orthogonal`) lies in the kernel of
`LinearMap.BilinForm.IsPosSemidef.subspaceProj`. -/
theorem IsPosSemidef.le_ker_subspaceProj_of_le_orthogonal (hL : L.IsPosSemidef)
    {W H : Submodule ℝ V} (hH : H ≤ L.orthogonal W) :
    H ≤ LinearMap.ker (hL.subspaceProj W) := by
  rwa [hL.ker_subspaceProj]

/-- Idempotence $P_W \circ P_W = P_W$ of `LinearMap.BilinForm.IsPosSemidef.subspaceProj`. -/
theorem IsPosSemidef.subspaceProj_idem (hL : L.IsPosSemidef) (W : Submodule ℝ V) :
    hL.subspaceProj W ∘ₗ hL.subspaceProj W = hL.subspaceProj W := by
  ext x
  have hsub : x - hL.subspaceProj W x ∈ LinearMap.ker (hL.subspaceProj W) := by
    rw [hL.ker_subspaceProj]
    exact (hL.isSubspaceProj_subspaceProj W).sub_mem_orthogonal hL.isSymm x
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hsub
  exact hsub.symm

/-- Pointwise idempotence $P_W(P_W x) = P_W x$ of `LinearMap.BilinForm.IsPosSemidef.subspaceProj`.
-/
theorem IsPosSemidef.subspaceProj_subspaceProj (hL : L.IsPosSemidef) (W : Submodule ℝ V) (x : V) :
    hL.subspaceProj W (hL.subspaceProj W x) = hL.subspaceProj W x :=
  DFunLike.congr_fun (hL.subspaceProj_idem W) x

/-- The canonical projection `LinearMap.BilinForm.IsPosSemidef.subspaceProj` into $\bot$ is $0$. -/
@[simp]
theorem IsPosSemidef.subspaceProj_bot (hL : L.IsPosSemidef) : hL.subspaceProj ⊥ = 0 := by
  ext x
  exact (Submodule.mem_bot ℝ).mp (hL.subspaceProj_mem ⊥ x)

/-- For every symmetric positive semidefinite bilinear form $L$ on a finite-dimensional real vector
space $V$, every submodule $W \le V$, and every submodule $H \le V$ satisfying $L(h, w) = 0$ for
all $h \in H$ and $w \in W$, there exists a linear operator $P : V \to V$ with
$\mathrm{im}(P) \subseteq W$, $L(f, g) = L(P f, g)$ for all $f \in V$ and $g \in W$, and
$H \subseteq \ker P$. -/
theorem IsPosSemidef.exists_isSubspaceProj_ker_ge (hL : L.IsPosSemidef) (W : Submodule ℝ V)
    {H : Submodule ℝ V} (hH : ∀ h ∈ H, ∀ w ∈ W, L h w = 0) :
    ∃ P : V →ₗ[ℝ] V, L.IsSubspaceProj W P ∧ H ≤ LinearMap.ker P := by
  refine ⟨hL.subspaceProj W, hL.isSubspaceProj_subspaceProj W,
    hL.le_ker_subspaceProj_of_le_orthogonal fun h hh w hw ↦ ?_⟩
  rw [hL.isSymm.eq]
  exact hH h hh w hw

/-- Existence of an idempotent linear retraction $P : V \to V$ onto $W$ that is an $L$-orthogonal
projection into $W$: $\mathrm{im}(P) = W$, $P w = w$ for all $w \in W$, $P \circ P = P$, and
$L(f, g) = L(P f, g)$ for all $f \in V$ and $g \in W$. -/
theorem IsPosSemidef.exists_isSubspaceProj_retraction (hL : L.IsPosSemidef) (W : Submodule ℝ V) :
    ∃ P : V →ₗ[ℝ] V,
      LinearMap.range P = W ∧ (∀ w ∈ W, P w = w) ∧ P ∘ₗ P = P ∧ L.IsSubspaceProj W P := by
  let P₀ := hL.subspaceProj W
  have hP₀ := hL.isSubspaceProj_subspaceProj W
  let W₀ : Submodule ℝ V := W ⊓ LinearMap.ker L
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W₀
  let q : V →ₗ[ℝ] V := W₀.projection C hC
  let P : V →ₗ[ℝ] V := P₀ + q ∘ₗ (LinearMap.id - P₀)
  have hq_mem : ∀ v : V, q v ∈ W₀ := fun v ↦ Submodule.projection_apply_mem hC v
  have hrange : LinearMap.range P ≤ W := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem W (hP₀.apply_mem x) (hq_mem (x - P₀ x)).1
  have hfix : ∀ w ∈ W, P w = w := fun w hw ↦ by
    have hw_sub : w - P₀ w ∈ W := Submodule.sub_mem W hw (hP₀.apply_mem w)
    have hw_ker : w - P₀ w ∈ LinearMap.ker L :=
      (hL.mem_ker_iff_self_eq_zero _).mpr (hP₀.sub_apply_eq_zero w hw_sub)
    calc
      P w = P₀ w + q (w - P₀ w) := rfl
      _ = P₀ w + (w - P₀ w) := by rw [Submodule.projection_apply_of_mem_left hC ⟨hw_sub, hw_ker⟩]
      _ = w := add_sub_cancel _ _
  have hidem : P ∘ₗ P = P :=
    LinearMap.ext fun x ↦ hfix (P x) (hrange (LinearMap.mem_range_self P x))
  refine ⟨P, le_antisymm hrange fun w hw ↦ ⟨w, hfix w hw⟩, hfix, hidem, hrange, fun x w hw ↦ ?_⟩
  have hzero : L (q (x - P₀ x)) w = 0 := DFunLike.congr_fun (hq_mem (x - P₀ x)).2 w
  calc
    L x w = L (P₀ x) w := hP₀.apply_eq x hw
    _ = L (P₀ x) w + L (q (x - P₀ x)) w := by rw [hzero, add_zero]
    _ = L (P x) w := (add_left (P₀ x) (q (x - P₀ x)) w).symm

end FiniteDimensional

section NonVacuityWitnesses

private def finTwoCoordZeroBilin : BilinForm ℝ (Fin 2 → ℝ) :=
  linMulLin (LinearMap.proj 0) (LinearMap.proj 0)

private lemma isPosSemidef_finTwoCoordZeroBilin : finTwoCoordZeroBilin.IsPosSemidef :=
  ⟨⟨fun x y ↦ mul_comm (x 0) (y 0)⟩, ⟨fun x ↦ mul_self_nonneg (x 0)⟩⟩

private def finTwoDotBilin : BilinForm ℝ (Fin 2 → ℝ) :=
  linMulLin (LinearMap.proj 0) (LinearMap.proj 0) +
    linMulLin (LinearMap.proj 1) (LinearMap.proj 1)

private lemma isPosSemidef_finTwoDotBilin : finTwoDotBilin.IsPosSemidef :=
  ⟨⟨fun x y ↦ by simp [finTwoDotBilin, mul_comm]⟩,
    ⟨fun x ↦ add_nonneg (mul_self_nonneg (x 0)) (mul_self_nonneg (x 1))⟩⟩

/-- Positive non-vacuity witness on `Fin 2 → ℝ` for `LinearMap.BilinForm.IsOneZeroOrthoBasis`,
exhibiting both $1$ and $0$ diagonal values on a nontrivial space. -/
theorem exists_nontrivial_isOneZeroOrthoBasis :
    ∃ (L : BilinForm ℝ (Fin 2 → ℝ)) (b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ)),
      Nontrivial (Fin 2 → ℝ) ∧ L.IsOneZeroOrthoBasis b ∧
        L (b 0) (b 0) = 1 ∧ L (b 1) (b 1) = 0 ∧ L ≠ 0 := by
  let b := Pi.basisFun ℝ (Fin 2)
  refine ⟨finTwoCoordZeroBilin, b, inferInstance, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, Fin.forall_fin_two.mpr ⟨Or.inl (by simp [finTwoCoordZeroBilin, b]),
        Or.inr (by simp [finTwoCoordZeroBilin, b])⟩⟩
    exact Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ absurd rfl h,
        fun _ ↦ by simp [Function.onFun, finTwoCoordZeroBilin, b]⟩,
       Fin.forall_fin_two.mpr ⟨fun _ ↦ by simp [Function.onFun, finTwoCoordZeroBilin, b],
        fun h ↦ absurd rfl h⟩⟩
  · simp [finTwoCoordZeroBilin, b]
  · simp [finTwoCoordZeroBilin, b]
  · intro h0
    have h1 : finTwoCoordZeroBilin (b 0) (b 0) = 0 := by rw [h0]; rfl
    simp [finTwoCoordZeroBilin, b] at h1

/-- Negative non-tautology witness on `Fin 2 → ℝ` for `LinearMap.BilinForm.IsOneZeroOrthoBasis`. -/
theorem exists_nontrivial_not_isOneZeroOrthoBasis :
    ∃ (L : BilinForm ℝ (Fin 2 → ℝ)) (b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ)),
      Nontrivial (Fin 2 → ℝ) ∧ L.IsPosSemidef ∧ ¬ L.IsOneZeroOrthoBasis b := by
  let b := Pi.basisFun ℝ (Fin 2)
  refine ⟨(2 : ℝ) • finTwoCoordZeroBilin, b, inferInstance,
    isPosSemidef_finTwoCoordZeroBilin.smul (by norm_num), ?_⟩
  rw [isOneZeroOrthoBasis_iff]
  rintro ⟨_, hdiag⟩
  have h0 := hdiag 0
  simp [finTwoCoordZeroBilin, b] at h0

/-- Positive non-vacuity witness on `Fin 2 → ℝ` for `LinearMap.BilinForm.IsSubspaceProj`. -/
theorem exists_nontrivial_isSubspaceProj :
    ∃ (L : BilinForm ℝ (Fin 2 → ℝ)) (W : Submodule ℝ (Fin 2 → ℝ))
      (P : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      Nontrivial (Fin 2 → ℝ) ∧ L.IsPosSemidef ∧ L.IsSubspaceProj W P ∧
        W ≠ ⊥ ∧ W ≠ ⊤ ∧ P ≠ 0 ∧ P ≠ LinearMap.id := by
  let b := Pi.basisFun ℝ (Fin 2)
  let W : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (1 : Fin 2))
  let P : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 0 ∘ₗ LinearMap.proj 0
  refine ⟨finTwoDotBilin, W, P, inferInstance, isPosSemidef_finTwoDotBilin, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun x w hw ↦ ?_⟩
    · rintro _ ⟨v, rfl⟩
      simp [W, P]
    · have hw1 : w 1 = 0 := hw
      simp [finTwoDotBilin, P, hw1]
  · intro hbot
    have hmem : b 0 ∈ W := by simp [W, b]
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0
    simp [b] at h0
  · intro htop
    have hmem : b 1 ∈ W := by rw [htop]; trivial
    change b 1 1 = 0 at hmem
    simp [b] at hmem
  · intro h0
    have h1 := congrFun (DFunLike.congr_fun h0 (b 0)) 0
    simp [P, b] at h1
  · intro hid
    have h1 := congrFun (DFunLike.congr_fun hid (b 1)) 1
    simp [P, b] at h1

/-- Negative non-tautology witness on `Fin 2 → ℝ` for `LinearMap.BilinForm.IsSubspaceProj`. -/
theorem exists_nontrivial_not_isSubspaceProj :
    ∃ (L : BilinForm ℝ (Fin 2 → ℝ)) (W : Submodule ℝ (Fin 2 → ℝ))
      (P : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      Nontrivial (Fin 2 → ℝ) ∧ L.IsPosSemidef ∧ ¬ L.IsSubspaceProj W P := by
  let b := Pi.basisFun ℝ (Fin 2)
  let W : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (1 : Fin 2))
  refine ⟨finTwoDotBilin, W, LinearMap.id, inferInstance, isPosSemidef_finTwoDotBilin, ?_⟩
  rw [isSubspaceProj_iff]
  rintro ⟨hrange, _⟩
  have hmem : b 1 ∈ W := hrange ⟨b 1, rfl⟩
  change b 1 1 = 0 at hmem
  simp [b] at hmem

end NonVacuityWitnesses

end LinearMap.BilinForm

module

public import PaperLib.RingTheory.KrullSchmidt.PowerCancellation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Unimodular

import PaperLib.AlgebraicTopology.Sphere.HairyBall
import PaperLib.LinearAlgebra.Projective.StablyFree
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.LinearAlgebra.Unimodular

/-!
# Completable Unimodular Rows, Syzygy Bases, Hermite Rings, and the Sphere Obstruction

Given a row $v : \iota \to R$ over a commutative ring $R$ and a finite index type $\iota$, the
$R$-linear functional $\varphi_v : (\iota \to R) \to R$ sending $u \mapsto u \cdot v$ is surjective
precisely when $v$ is unimodular. In that case the syzygy module $\ker(\varphi_v)$ is finitely
generated and stably free, and $\ker(\varphi_v)$ is free of rank $|\iota| - 1$ precisely when $v$
occurs as a row of an invertible matrix in $\mathrm{GL}_\iota(R)$.

This module develops four themes inside `namespace Matrix` and `namespace Ring`:

1. **Row functionals, matrix completion, and Hermite rings**:
   the dot-product functional `Matrix.rowLinearMap`, the row-completion predicates
   `Matrix.IsCompletableRowAt` and `Matrix.IsCompletableRow`, and Lam's class `Ring.IsHermiteRing`
   of rings over which every finitely generated stably free module is free.
2. **Equivalent characterizations of completable rows**:
   the four-way equivalence `Matrix.isCompletableRowAt_tfae` relating $\mathrm{GL}_\iota$-row
   completion, right $\mathrm{GL}_\iota$-orbit membership of $e_i$, unimodularity with a free
   hyperplane-indexed syzygy basis $\ker(\varphi_v) \simeq_R R^{\{j \ne i\}}$, and dual-basis
   extension, upgraded to the six-way $\mathrm{SL}_\iota$-equivalence
   `Matrix.isCompletableRowAt_tfae_of_nontrivial` whenever $|\iota| \ge 2$.
3. **Functoriality, lengths $1$ and $2$, and Hermite ring permanence**:
   pushforward along ring homomorphisms, coordinate reindexing, right $\mathrm{GL}_\iota$
   invariance, unit rescaling, unconditional completion in lengths $1$ and $2$ (together with the
   length-$1$ $\mathrm{SL}_1(\mathbb{Z})$ obstruction at $-1$), the row-completion criterion
   `Ring.isHermiteRing_iff_forall_isCompletableRow`, isomorphism and binary product invariance, and
   Hermite instances for rings with Bass stable range one, local rings, and Artinian rings.
4. **Algebraic $2$-sphere obstruction**:
   the coordinate ring `Ring.SphereTwoCoordRing` of the real $2$-sphere
   $\mathbb{R}[X, Y, Z] / (X^2 + Y^2 + Z^2 - 1)$ and its tautological unimodular row
   `Ring.sphereTwoRow`, shown via the Brouwer–Poincaré hairy ball theorem to be non-completable in
   $\mathrm{GL}_3$, yielding a nontrivial finitely generated stably free non-free syzygy module and
   witnessing that `Ring.SphereTwoCoordRing` is not an Hermite ring.

## Main declarations

- `Matrix.rowLinearMap`, `Matrix.isUnimodular_iff_exists_dotProduct_eq_one`,
  `Matrix.isUnimodular_iff_surjective_rowLinearMap`.
- `Matrix.IsCompletableRowAt`, `Matrix.IsCompletableRow`, `Ring.IsHermiteRing`,
  `Ring.IsHermiteRing.free_of_isStablyFree`.
- `Matrix.isCompletableRowAt_tfae`, `Matrix.isCompletableRowAt_iff_exists_vecMul_gl`,
  `Matrix.isCompletableRowAt_iff_isUnimodular_and_ker_equiv`,
  `Matrix.isCompletableRowAt_iff_exists_basis_repr`, `Matrix.IsCompletableRowAt.isUnimodular`,
  `Matrix.isCompletableRowAt_tfae_of_nontrivial`, `Matrix.isCompletableRowAt_iff_exists_sl`,
  `Matrix.isCompletableRowAt_iff_exists_vecMul_sl`, `Matrix.isCompletableRow_iff_exists_sl`.
- `Matrix.IsCompletableRowAt.map`, `Matrix.IsCompletableRowAt.reindex`,
  `Matrix.isCompletableRowAt_vecMul_gl_iff`, `Matrix.isCompletableRowAt_units_smul_iff`,
  `Matrix.isCompletableRowAt_prod_iff`, `Matrix.isCompletableRow_fin_one_of_isUnimodular`,
  `Matrix.exists_sl_fin_one_iff`, `Matrix.isCompletableRow_fin_one_neg_one_int`,
  `Matrix.not_exists_sl_fin_one_neg_one_int`, `Matrix.exists_sl_fin_two_of_isUnimodular`,
  `Matrix.isCompletableRow_fin_two_of_isUnimodular`, `Matrix.isCompletableRow_two_three_int`.
- `Ring.isHermiteRing_iff_forall_isCompletableRow`, `Ring.isHermiteRing_congr`,
  `Ring.isHermiteRing_prod_iff`, `Ring.instIsHermiteRingProd`,
  `Ring.IsHermiteRing.of_hasStableRangeOne`, `Ring.IsHermiteRing.of_isLocalRing`,
  `Ring.IsHermiteRing.of_isArtinianRing`, `Ring.isHermiteRing_rat`.
- `Ring.SphereTwoCoordRing`, `Ring.sphereTwoRow`, `Ring.sphereTwoEval`,
  `Ring.instNontrivialSphereTwoCoordRing`, `Ring.sum_sq_sphereTwoRow`,
  `Ring.isUnimodular_sphereTwoRow`, `Ring.not_isCompletableRow_sphereTwoRow`,
  `Ring.nontrivial_ker_sphereTwoRow`, `Ring.finite_ker_sphereTwoRow`,
  `Ring.isStablyFree_ker_sphereTwoRow`, `Ring.not_free_ker_sphereTwoRow`,
  `Ring.not_isHermiteRing_sphereTwoCoordRing`.
-/

public section

universe u v

namespace Matrix

/-! ### Row functionals and completable rows -/

section RowFunctional

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- The $R$-linear functional $\varphi_v : (\iota \to R) \to R$ attached to a row $v : \iota \to R$
over a commutative semiring $R$, sending $u \mapsto u \cdot v = \sum_{j \in \iota} u_j v_j$. -/
def rowLinearMap (v : ι → R) : (ι → R) →ₗ[R] R where
  toFun u := u ⬝ᵥ v
  map_add' x y := add_dotProduct x y v
  map_smul' r x := by simp [smul_dotProduct]

/-- Evaluation formula for `Matrix.rowLinearMap`: `rowLinearMap v u = u ⬝ᵥ v`. -/
@[simp, grind =]
theorem rowLinearMap_apply (v u : ι → R) : rowLinearMap v u = u ⬝ᵥ v := by rfl

/-- Over a commutative semiring $R$ and finite index type $\iota$, a coordinate vector
$v : \iota \to R$ is unimodular if and only if there exists $w : \iota \to R$ with
$v \cdot w = 1$. -/
theorem isUnimodular_iff_exists_dotProduct_eq_one {v : ι → R} :
    Module.IsUnimodular R v ↔ ∃ w : ι → R, v ⬝ᵥ w = 1 := by
  rw [Module.isUnimodular_iff]
  classical
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨fun j ↦ f (Pi.single j 1), ?_⟩,
    fun ⟨w, hw⟩ ↦ ⟨rowLinearMap w, by simpa [rowLinearMap_apply] using hw⟩⟩
  have hv : v = ∑ j : ι, v j • Pi.single j (1 : R) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hf, hv]
  simp [dotProduct, map_sum, map_smul, smul_eq_mul]

/-- Over a commutative semiring $R$ and finite index type $\iota$, a coordinate vector
$v : \iota \to R$ is unimodular if and only if `Matrix.rowLinearMap v` is surjective. -/
theorem isUnimodular_iff_surjective_rowLinearMap {v : ι → R} :
    Module.IsUnimodular R v ↔ Function.Surjective (rowLinearMap v) := by
  rw [isUnimodular_iff_exists_dotProduct_eq_one]
  refine ⟨fun ⟨w, hw⟩ r ↦ ⟨r • w, ?_⟩, fun hsurj ↦ ?_⟩
  · rw [rowLinearMap_apply, smul_dotProduct, dotProduct_comm w v, hw, smul_eq_mul, mul_one]
  · obtain ⟨w, hw⟩ := hsurj 1
    exact ⟨w, by rwa [dotProduct_comm, ← rowLinearMap_apply]⟩

end RowFunctional

section CompletableDefs

/-- A row $v : \iota \to R$ over a commutative ring $R$ is **completable at row index $i$** if
there exists an invertible matrix $g \in \mathrm{GL}_\iota(R)$ whose $i$-th row equals $v$. -/
def IsCompletableRowAt {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (i : ι) (v : ι → R) : Prop :=
  ∃ g : Matrix.GeneralLinearGroup ι R, (g : Matrix ι ι R) i = v

/-- Definitional unfolding of `Matrix.IsCompletableRowAt`. -/
theorem isCompletableRowAt_def {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (i : ι) (v : ι → R) :
    IsCompletableRowAt i v =
      (∃ g : Matrix.GeneralLinearGroup ι R, (g : Matrix ι ι R) i = v) := by rfl

/-- Existential characterization of `Matrix.IsCompletableRowAt`: a row is completable at index $i$
if and only if it equals row $i$ of some matrix in $\mathrm{GL}_\iota(R)$. -/
@[simp, grind =]
theorem isCompletableRowAt_iff {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {i : ι} {v : ι → R} :
    IsCompletableRowAt i v ↔
      ∃ g : Matrix.GeneralLinearGroup ι R, (g : Matrix ι ι R) i = v := by rfl

/-- A row $v : \mathrm{Fin}\,n \to R$ ($n \ge 1$) over a commutative ring $R$ is **completable** if
it occurs as row $0$ of an invertible matrix $g \in \mathrm{GL}_n(R)$. -/
def IsCompletableRow {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (v : Fin n → R) : Prop :=
  IsCompletableRowAt (0 : Fin n) v

/-- Definitional unfolding of `Matrix.IsCompletableRow` as completability at row index $0$. -/
theorem isCompletableRow_def {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (v : Fin n → R) :
    IsCompletableRow v = IsCompletableRowAt (0 : Fin n) v := by rfl

/-- Existential characterization of `Matrix.IsCompletableRow`: a row $v : \mathrm{Fin}\,n \to R$
($n \ge 1$) is completable if and only if it equals row $0$ of some matrix in
$\mathrm{GL}_n(R)$. -/
@[simp, grind =]
theorem isCompletableRow_iff {R : Type*} [CommRing R] {n : ℕ} [NeZero n] {v : Fin n → R} :
    IsCompletableRow v ↔
      ∃ g : Matrix.GeneralLinearGroup (Fin n) R, (g : Matrix (Fin n) (Fin n) R) 0 = v := by rfl

end CompletableDefs

/-! ### Characterizations via orbits, syzygy bases, dual bases, and $\mathrm{SL}_\iota$ -/

section CompletableTFAE

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

private def glMulVecEquiv (g : Matrix.GeneralLinearGroup ι R) : (ι → R) ≃ₗ[R] (ι → R) where
  toLinearMap := Matrix.mulVecLin (g : Matrix ι ι R)
  invFun := Matrix.mulVecLin (↑g⁻¹ : Matrix ι ι R)
  left_inv u := by
    change (↑g⁻¹ : Matrix ι ι R) *ᵥ ((g : Matrix ι ι R) *ᵥ u) = u
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  right_inv u := by
    change (g : Matrix ι ι R) *ᵥ ((↑g⁻¹ : Matrix ι ι R) *ᵥ u) = u
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

/-- Completability at row index $i$ is equivalent to membership of $v$ in the right
$\mathrm{GL}_\iota(R)$-orbit of the $i$-th standard basis vector $e_i$. -/
theorem isCompletableRowAt_iff_exists_vecMul_gl {i : ι} {v : ι → R} :
    IsCompletableRowAt i v ↔
      ∃ g : Matrix.GeneralLinearGroup ι R,
        Matrix.vecMul (Pi.single i (1 : R)) (g : Matrix ι ι R) = v := by
  simp [isCompletableRowAt_iff, Matrix.single_vecMul, Matrix.row_def]

/-- Every row completable at index $i$ in $\mathrm{GL}_\iota(R)$ is unimodular. -/
theorem IsCompletableRowAt.isUnimodular {i : ι} {v : ι → R} (hv : IsCompletableRowAt i v) :
    Module.IsUnimodular R v := by
  obtain ⟨g, rfl⟩ := isCompletableRowAt_iff.mp hv
  exact Matrix.isUnimodular_apply_of_isUnit_det g.det.isUnit i

/-- Every completable row $v : \mathrm{Fin}\,n \to R$ ($n \ge 1$) is unimodular. -/
theorem IsCompletableRow.isUnimodular {n : ℕ} [NeZero n] {v : Fin n → R}
    (hv : IsCompletableRow v) : Module.IsUnimodular R v :=
  IsCompletableRowAt.isUnimodular (isCompletableRow_def v ▸ hv)

/-- Completability at row index $i$ is equivalent to the existence of an $\iota$-indexed $R$-basis
$b$ of $\iota \to R$ whose $i$-th coordinate functional equals `Matrix.rowLinearMap v`. -/
theorem isCompletableRowAt_iff_exists_basis_repr {i : ι} {v : ι → R} :
    IsCompletableRowAt i v ↔
      ∃ b : Module.Basis ι R (ι → R), ∀ u : ι → R, b.repr u i = rowLinearMap v u := by
  rw [isCompletableRowAt_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨Module.Basis.ofRepr
      ((glMulVecEquiv g).trans (Finsupp.linearEquivFunOnFinite R R ι).symm), fun u ↦ ?_⟩
    change (g : Matrix ι ι R) i ⬝ᵥ u = u ⬝ᵥ v
    rw [hg, dotProduct_comm]
  · rintro ⟨b, hb⟩
    let e : (ι → R) ≃ₗ[R] (ι → R) := b.equivFun
    have hAB : LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix'_comp, e.comp_symm, LinearMap.toMatrix'_id]
    have hBA : LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix'_comp, e.symm_comp, LinearMap.toMatrix'_id]
    refine ⟨⟨_, _, hAB, hBA⟩, ?_⟩
    ext j
    change b.repr (Pi.single j 1) i = v j
    rw [hb, rowLinearMap_apply, single_dotProduct, one_mul]

/-- Completability at row index $i$ is equivalent to unimodularity of $v$ together with an
$R$-linear isomorphism $\ker(\varphi_v) \simeq_R R^{\{j \in \iota \mid j \ne i\}}$. -/
theorem isCompletableRowAt_iff_isUnimodular_and_ker_equiv {i : ι} {v : ι → R} :
    IsCompletableRowAt i v ↔
      Module.IsUnimodular R v ∧
        Nonempty (LinearMap.ker (rowLinearMap v) ≃ₗ[R] ({j : ι // j ≠ i} → R)) := by
  rw [isCompletableRowAt_iff_exists_basis_repr]
  constructor
  · rintro ⟨b, hb⟩
    have hsurj : Function.Surjective (rowLinearMap v) := fun r ↦
      ⟨b.equivFun.symm (Pi.single i r), by
        rw [← hb]; change b.equivFun (b.equivFun.symm (Pi.single i r)) i = r
        rw [b.equivFun.apply_symm_apply, Pi.single_eq_same]⟩
    refine ⟨isUnimodular_iff_surjective_rowLinearMap.mpr hsurj, ⟨{
      toFun := fun u j ↦ b.equivFun u.val j.val
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun r x ↦ by ext j; simp
      invFun := fun f ↦ ⟨b.equivFun.symm (fun k ↦ if hk : k = i then 0 else f ⟨k, hk⟩), by
        rw [LinearMap.mem_ker, ← hb]; change b.equivFun (b.equivFun.symm _) i = 0
        rw [b.equivFun.apply_symm_apply]; simp⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        apply Subtype.ext; apply b.equivFun.injective; ext k
        change b.equivFun (b.equivFun.symm _) k = b.equivFun u k
        rw [b.equivFun.apply_symm_apply]
        by_cases hk : k = i
        · subst hk; simp only [↓reduceDIte]
          exact ((hb u).trans (LinearMap.mem_ker.mp hu)).symm
        · simp [hk]
      right_inv := fun f ↦ by
        ext ⟨j, hj⟩; change b.equivFun (b.equivFun.symm _) j = f ⟨j, hj⟩
        rw [b.equivFun.apply_symm_apply]; simp [hj] }⟩⟩
  · rintro ⟨hv, ⟨e⟩⟩
    obtain ⟨w, hw⟩ := (isUnimodular_iff_surjective_rowLinearMap.mp hv) 1
    let π : (ι → R) →ₗ[R] LinearMap.ker (rowLinearMap v) :=
      { toFun := fun u ↦ ⟨u - rowLinearMap v u • w, by
          rw [LinearMap.mem_ker, map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self]⟩
        map_add' := fun x y ↦ Subtype.ext (by simp [map_add, add_smul]; abel)
        map_smul' := fun r x ↦ Subtype.ext (by simp [map_smul, smul_sub, mul_smul]) }
    let G : (ι → R) ≃ₗ[R] (ι → R) :=
      { toFun := fun u k ↦ if hk : k = i then rowLinearMap v u else e (π u) ⟨k, hk⟩
        map_add' := fun x y ↦ by ext k; by_cases hk : k = i <;> simp [hk]
        map_smul' := fun r x ↦ by ext k; by_cases hk : k = i <;> simp [hk]
        invFun := fun c ↦ c i • w + (e.symm fun j ↦ c j.val).val
        left_inv := fun u ↦ by
          have hfn : (fun j : {j : ι // j ≠ i} ↦
              if hk : j.val = i then rowLinearMap v u else e (π u) ⟨j.val, hk⟩) = e (π u) := by
            ext ⟨j, hj⟩; simp [hj]
          dsimp only; simp only [↓reduceDIte, hfn, e.symm_apply_apply]
          exact add_sub_cancel (rowLinearMap v u • w) u
        right_inv := fun c ↦ by
          ext k
          have hz : rowLinearMap v (e.symm fun j : {j : ι // j ≠ i} ↦ c j.val).val = 0 :=
            LinearMap.mem_ker.mp (e.symm _).property
          have hφ :
              rowLinearMap v (c i • w + (e.symm fun j : {j : ι // j ≠ i} ↦ c j.val).val) = c i := by
            rw [map_add, map_smul, hw, hz, smul_eq_mul, mul_one, add_zero]
          by_cases hk : k = i
          · subst hk; simp [hφ]
          · simp only [hk, ↓reduceDIte]
            have hπ : π (c i • w + (e.symm fun j : {j : ι // j ≠ i} ↦ c j.val).val) =
                e.symm fun j : {j : ι // j ≠ i} ↦ c j.val := by
              apply Subtype.ext
              change (c i • w + _) - rowLinearMap v _ • w = _
              rw [hφ, add_sub_cancel_left]
            rw [hπ, e.apply_symm_apply] }
    refine ⟨Module.Basis.ofRepr (G.trans (Finsupp.linearEquivFunOnFinite R R ι).symm), fun u ↦ ?_⟩
    change G u i = rowLinearMap v u
    simp [G]

/-- Four-way equivalence for completable rows over a commutative ring $R$:
(1) row $i$ of some $g \in \mathrm{GL}_\iota(R)$ equals $v$;
(2) $e_i g = v$ for some $g \in \mathrm{GL}_\iota(R)$;
(3) $v$ is unimodular and $\ker(\varphi_v) \simeq_R R^{\{j \in \iota \mid j \ne i\}}$;
(4) some $\iota$-indexed $R$-basis of $R^\iota$ has $i$-th coordinate functional $\varphi_v$. -/
theorem isCompletableRowAt_tfae (i : ι) (v : ι → R) :
    [ IsCompletableRowAt i v,
      ∃ g : Matrix.GeneralLinearGroup ι R,
        Matrix.vecMul (Pi.single i (1 : R)) (g : Matrix ι ι R) = v,
      Module.IsUnimodular R v ∧
        Nonempty (LinearMap.ker (rowLinearMap v) ≃ₗ[R] ({j : ι // j ≠ i} → R)),
      ∃ b : Module.Basis ι R (ι → R), ∀ u : ι → R, b.repr u i = rowLinearMap v u ].TFAE := by
  tfae_have 1 ↔ 2 := isCompletableRowAt_iff_exists_vecMul_gl
  tfae_have 1 ↔ 3 := isCompletableRowAt_iff_isUnimodular_and_ker_equiv
  tfae_have 1 ↔ 4 := isCompletableRowAt_iff_exists_basis_repr
  tfae_finish

/-- When $\iota$ has at least two elements, a row $v : \iota \to R$ is completable at index $i$ in
$\mathrm{GL}_\iota(R)$ if and only if it occurs as row $i$ of a matrix in
$\mathrm{SL}_\iota(R)$. -/
theorem isCompletableRowAt_iff_exists_sl [Nontrivial ι] {i : ι} {v : ι → R} :
    IsCompletableRowAt i v ↔
      ∃ s : Matrix.SpecialLinearGroup ι R, (s : Matrix ι ι R) i = v := by
  rw [isCompletableRowAt_iff]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨k, hk⟩ := exists_ne i
    let u : Rˣ := Matrix.GeneralLinearGroup.det g
    let D : Matrix ι ι R := Matrix.diagonal fun l ↦ if l = k then (↑u⁻¹ : R) else 1
    have hdetD : D.det = ↑u⁻¹ := by simp [D, Matrix.det_diagonal]
    refine ⟨⟨D * (g : Matrix ι ι R), by rw [Matrix.det_mul, hdetD]; exact u.inv_mul⟩, ?_⟩
    ext j; change (D * (g : Matrix ι ι R)) i j = v j
    rw [Matrix.diagonal_mul]; simp [hk.symm, hg]
  · exact fun ⟨s, hs⟩ ↦ ⟨(s : Matrix.GeneralLinearGroup ι R), hs⟩

/-- When $\iota$ has at least two elements, completability at row index $i$ is equivalent to
membership of $v$ in the right $\mathrm{SL}_\iota(R)$-orbit of $e_i$. -/
theorem isCompletableRowAt_iff_exists_vecMul_sl [Nontrivial ι] {i : ι} {v : ι → R} :
    IsCompletableRowAt i v ↔
      ∃ s : Matrix.SpecialLinearGroup ι R,
        Matrix.vecMul (Pi.single i (1 : R)) (s : Matrix ι ι R) = v := by
  rw [isCompletableRowAt_iff_exists_sl]
  simp [Matrix.single_vecMul, Matrix.row_def]

/-- Six-way equivalence for completable rows when $|\iota| \ge 2$, adjoining
$\mathrm{SL}_\iota(R)$-row completion and right $\mathrm{SL}_\iota(R)$-orbit membership to
`Matrix.isCompletableRowAt_tfae`. -/
theorem isCompletableRowAt_tfae_of_nontrivial [Nontrivial ι] (i : ι) (v : ι → R) :
    [ IsCompletableRowAt i v,
      ∃ g : Matrix.GeneralLinearGroup ι R,
        Matrix.vecMul (Pi.single i (1 : R)) (g : Matrix ι ι R) = v,
      Module.IsUnimodular R v ∧
        Nonempty (LinearMap.ker (rowLinearMap v) ≃ₗ[R] ({j : ι // j ≠ i} → R)),
      ∃ b : Module.Basis ι R (ι → R), ∀ u : ι → R, b.repr u i = rowLinearMap v u,
      ∃ s : Matrix.SpecialLinearGroup ι R, (s : Matrix ι ι R) i = v,
      ∃ s : Matrix.SpecialLinearGroup ι R,
        Matrix.vecMul (Pi.single i (1 : R)) (s : Matrix ι ι R) = v ].TFAE := by
  tfae_have 1 ↔ 2 := isCompletableRowAt_iff_exists_vecMul_gl
  tfae_have 1 ↔ 3 := isCompletableRowAt_iff_isUnimodular_and_ker_equiv
  tfae_have 1 ↔ 4 := isCompletableRowAt_iff_exists_basis_repr
  tfae_have 1 ↔ 5 := isCompletableRowAt_iff_exists_sl
  tfae_have 1 ↔ 6 := isCompletableRowAt_iff_exists_vecMul_sl
  tfae_finish

/-- For $n \ge 2$, a row $v : \mathrm{Fin}\,n \to R$ is completable in $\mathrm{GL}_n(R)$ if and
only if it occurs as row $0$ of some $s \in \mathrm{SL}_n(R)$. -/
theorem isCompletableRow_iff_exists_sl {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v : Fin n → R} :
    IsCompletableRow v ↔
      ∃ s : Matrix.SpecialLinearGroup (Fin n) R, (s : Matrix (Fin n) (Fin n) R) 0 = v := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [isCompletableRow_def]
  exact isCompletableRowAt_iff_exists_sl

end CompletableTFAE

/-! ### Functoriality, symmetries, and lengths $1$ and $2$ -/

section PermanenceAndSmallLengths

/-- Pushing a completable row forward along a ring homomorphism $f : R \to S$ between commutative
rings preserves completability at row index $i$. -/
theorem IsCompletableRowAt.map {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]
    [DecidableEq ι] {i : ι} {v : ι → R} (hv : IsCompletableRowAt i v) (f : R →+* S) :
    IsCompletableRowAt i (f ∘ v) := by
  obtain ⟨g, hg⟩ := isCompletableRowAt_iff.mp hv
  refine isCompletableRowAt_iff.mpr ⟨Matrix.GeneralLinearGroup.map f g, ?_⟩
  ext j; change f (g i j) = f (v j); rw [← hg]

/-- Pushing a completable row $v : \mathrm{Fin}\,n \to R$ forward along $f : R \to S$ yields a
completable row over $S$. -/
theorem IsCompletableRow.map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} [NeZero n]
    {v : Fin n → R} (hv : IsCompletableRow v) (f : R →+* S) :
    IsCompletableRow (f ∘ v) := by
  rw [isCompletableRow_def] at hv ⊢
  exact hv.map f

/-- Reindexing a row $v : \iota \to R$ completable at index $i$ along a bijection
$\sigma : \kappa \simeq \iota$ yields a row $v \circ \sigma : \kappa \to R$ completable at index
$\sigma^{-1}(i)$. -/
theorem IsCompletableRowAt.reindex {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {i : ι} {v : ι → R} (hv : IsCompletableRowAt i v) (σ : κ ≃ ι) :
    IsCompletableRowAt (σ.symm i) (v ∘ σ) := by
  obtain ⟨g, hg⟩ := isCompletableRowAt_iff.mp hv
  refine isCompletableRowAt_iff.mpr ⟨Matrix.GeneralLinearGroup.reindex R σ.symm g, ?_⟩
  ext k; change g (σ (σ.symm i)) (σ k) = v (σ k); rw [σ.apply_symm_apply, ← hg]

/-- Right multiplication by any invertible matrix $h \in \mathrm{GL}_\iota(R)$ preserves and
reflects completability at row index $i$. -/
theorem isCompletableRowAt_vecMul_gl_iff {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {i : ι} {v : ι → R} (h : Matrix.GeneralLinearGroup ι R) :
    IsCompletableRowAt i (Matrix.vecMul v (h : Matrix ι ι R)) ↔ IsCompletableRowAt i v := by
  have fwd {w : ι → R} (hw : IsCompletableRowAt i w) (k : Matrix.GeneralLinearGroup ι R) :
      IsCompletableRowAt i (Matrix.vecMul w (k : Matrix ι ι R)) := by
    obtain ⟨g, hg⟩ := isCompletableRowAt_iff.mp hw
    refine isCompletableRowAt_iff.mpr ⟨g * k, ?_⟩
    ext j
    change ((g : Matrix ι ι R) * (k : Matrix ι ι R)) i j = (Matrix.vecMul w (k : Matrix ι ι R)) j
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← hg]
  refine ⟨fun hvh ↦ ?_, fun hv ↦ fwd hv h⟩
  have := fwd hvh h⁻¹
  rwa [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one] at this

/-- Rescaling by a unit $u \in R^\times$ preserves and reflects completability at row index $i$. -/
theorem isCompletableRowAt_units_smul_iff {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {i : ι} {v : ι → R} (u : Rˣ) :
    IsCompletableRowAt i (u • v) ↔ IsCompletableRowAt i v := by
  have fwd {w : ι → R} (hw : IsCompletableRowAt i w) (c : Rˣ) :
      IsCompletableRowAt i (c • w) := by
    obtain ⟨g, hg⟩ := isCompletableRowAt_iff.mp hw
    refine isCompletableRowAt_iff.mpr ⟨Matrix.GeneralLinearGroup.scalar ι c * g, ?_⟩
    ext j; change (Matrix.scalar ι (c : R) * (g : Matrix ι ι R)) i j = (c • w) j
    simp [← hg, Units.smul_def]
  exact ⟨fun huv ↦ by simpa using fwd huv u⁻¹, fun hv ↦ fwd hv u⟩

private def glProdEquiv {R₁ : Type u} {R₂ : Type v} {ι : Type*} [CommRing R₁] [CommRing R₂]
    [Fintype ι] [DecidableEq ι] :
    (Matrix.GeneralLinearGroup ι R₁ × Matrix.GeneralLinearGroup ι R₂) ≃*
      Matrix.GeneralLinearGroup ι (R₁ × R₂) where
  toFun gh :=
    { val := Matrix.of fun i j ↦ (gh.1 i j, gh.2 i j)
      inv := Matrix.of fun i j ↦ ((↑gh.1⁻¹ : Matrix ι ι R₁) i j, (↑gh.2⁻¹ : Matrix ι ι R₂) i j)
      val_inv := by
        ext i j <;>
        · simp only [Matrix.mul_apply, Matrix.of_apply, Prod.mk_mul_mk, Prod.fst_sum,
            Prod.snd_sum, Matrix.one_apply]
          have h1 := congrFun (congrFun gh.1.mul_inv i) j
          have h2 := congrFun (congrFun gh.2.mul_inv i) j
          simp only [Matrix.mul_apply, Matrix.one_apply] at h1 h2
          split_ifs <;> simp_all
      inv_val := by
        ext i j <;>
        · simp only [Matrix.mul_apply, Matrix.of_apply, Prod.mk_mul_mk, Prod.fst_sum,
            Prod.snd_sum, Matrix.one_apply]
          have h1 := congrFun (congrFun gh.1.inv_mul i) j
          have h2 := congrFun (congrFun gh.2.inv_mul i) j
          simp only [Matrix.mul_apply, Matrix.one_apply] at h1 h2
          split_ifs <;> simp_all }
  invFun g := (Matrix.GeneralLinearGroup.map (RingHom.fst R₁ R₂) g,
    Matrix.GeneralLinearGroup.map (RingHom.snd R₁ R₂) g)
  left_inv gh := Prod.ext (Matrix.GeneralLinearGroup.ext fun _ _ ↦ rfl)
    (Matrix.GeneralLinearGroup.ext fun _ _ ↦ rfl)
  right_inv g := Matrix.GeneralLinearGroup.ext fun _ _ ↦ Prod.ext rfl rfl
  map_mul' a b := Matrix.GeneralLinearGroup.ext fun i j ↦ Prod.ext
    (by simp [Matrix.mul_apply, Prod.fst_sum]) (by simp [Matrix.mul_apply, Prod.snd_sum])

/-- Over a binary product of commutative rings $R_1 \times R_2$, a row
$v : \iota \to R_1 \times R_2$ is completable at index $i$ if and only if both coordinate
projections are completable at index $i$. -/
theorem isCompletableRowAt_prod_iff {R₁ : Type u} {R₂ : Type v} {ι : Type*}
    [CommRing R₁] [CommRing R₂] [Fintype ι] [DecidableEq ι] {i : ι} {v : ι → R₁ × R₂} :
    IsCompletableRowAt i v ↔
      IsCompletableRowAt i (Prod.fst ∘ v) ∧ IsCompletableRowAt i (Prod.snd ∘ v) := by
  refine ⟨fun hv ↦ ⟨hv.map (RingHom.fst R₁ R₂), hv.map (RingHom.snd R₁ R₂)⟩, ?_⟩
  rintro ⟨h₁, h₂⟩
  obtain ⟨g₁, hg₁⟩ := isCompletableRowAt_iff.mp h₁
  obtain ⟨g₂, hg₂⟩ := isCompletableRowAt_iff.mp h₂
  refine isCompletableRowAt_iff.mpr ⟨glProdEquiv (g₁, g₂), ?_⟩
  ext j; exacts [congrFun hg₁ j, congrFun hg₂ j]

/-- Every unimodular row of length $1$ over a commutative ring $R$ is completable in
$\mathrm{GL}_1(R)$. -/
theorem isCompletableRow_fin_one_of_isUnimodular {R : Type*} [CommRing R] {v : Fin 1 → R}
    (hv : Module.IsUnimodular R v) : IsCompletableRow v := by
  obtain ⟨w, hw⟩ := isUnimodular_iff_exists_dotProduct_eq_one.mp hv
  rw [dotProduct, Fin.sum_univ_one] at hw
  refine isCompletableRow_iff.mpr
    ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) ⟨v 0, w 0, hw, mul_comm (v 0) (w 0) ▸ hw⟩, ?_⟩
  ext j; fin_cases j; rfl

/-- In length $1$ over a commutative ring $R$, a row $v : \mathrm{Fin}\,1 \to R$ occurs as row $0$
of a matrix in $\mathrm{SL}_1(R)$ if and only if $v_0 = 1$. -/
@[simp]
theorem exists_sl_fin_one_iff {R : Type*} [CommRing R] {v : Fin 1 → R} :
    (∃ s : Matrix.SpecialLinearGroup (Fin 1) R, (s : Matrix (Fin 1) (Fin 1) R) 0 = v) ↔
      v 0 = 1 := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun hv ↦ ⟨1, by ext j; fin_cases j; exact hv.symm⟩⟩
  have hdet := s.prop
  rw [Matrix.det_fin_one] at hdet
  exact (congrFun hs 0).symm.trans hdet

/-- Sharpness witness in length $1$: the row $(-1) \in \mathbb{Z}^1$ is completable in
$\mathrm{GL}_1(\mathbb{Z})$. -/
theorem isCompletableRow_fin_one_neg_one_int : IsCompletableRow ![(-1 : ℤ)] :=
  isCompletableRow_fin_one_of_isUnimodular
    (isUnimodular_iff_exists_dotProduct_eq_one.mpr ⟨![(-1 : ℤ)], by simp [dotProduct]⟩)

/-- Sharpness witness in length $1$: $(-1) \in \mathbb{Z}^1$ is completable in
$\mathrm{GL}_1(\mathbb{Z})$ yet admits no completion in $\mathrm{SL}_1(\mathbb{Z})$. -/
theorem not_exists_sl_fin_one_neg_one_int :
    ¬ ∃ s : Matrix.SpecialLinearGroup (Fin 1) ℤ,
        (s : Matrix (Fin 1) (Fin 1) ℤ) 0 = ![(-1 : ℤ)] := by
  rw [exists_sl_fin_one_iff]; decide

/-- Every unimodular row $v : \mathrm{Fin}\,2 \to R$ over a commutative ring $R$ completes to an
explicit matrix in $\mathrm{SL}_2(R)$. -/
theorem exists_sl_fin_two_of_isUnimodular {R : Type*} [CommRing R] {v : Fin 2 → R}
    (hv : Module.IsUnimodular R v) :
    ∃ s : Matrix.SpecialLinearGroup (Fin 2) R, (s : Matrix (Fin 2) (Fin 2) R) 0 = v := by
  obtain ⟨w, hw⟩ := isUnimodular_iff_exists_dotProduct_eq_one.mp hv
  rw [dotProduct, Fin.sum_univ_two] at hw
  refine ⟨Module.unimodularCompletionSL2 (v 0) (v 1) (w 0) (w 1) hw, ?_⟩
  ext j; fin_cases j <;> simp

/-- Every unimodular row of length $2$ over a commutative ring $R$ is completable in
$\mathrm{GL}_2(R)$. -/
theorem isCompletableRow_fin_two_of_isUnimodular {R : Type*} [CommRing R] {v : Fin 2 → R}
    (hv : Module.IsUnimodular R v) : IsCompletableRow v :=
  (isCompletableRow_iff_exists_sl (le_refl 2)).mpr (exists_sl_fin_two_of_isUnimodular hv)

/-- Positive `[Nontrivial]` witness: $(2, 3) \in \mathbb{Z}^2$ is a completable unimodular row over
$\mathbb{Z}$. -/
theorem isCompletableRow_two_three_int : IsCompletableRow ![(2 : ℤ), 3] :=
  isCompletableRow_fin_two_of_isUnimodular
    (isUnimodular_iff_exists_dotProduct_eq_one.mpr ⟨![(-1 : ℤ), 1], by simp [dotProduct]⟩)

end PermanenceAndSmallLengths

end Matrix

namespace Ring

/-! ### Hermite rings (in the sense of Lam) -/

section HermiteRing

/-- A ring $R$ is an **Hermite ring** (in the sense of Lam) if every finitely generated stably free
left $R$-module is free. -/
class IsHermiteRing (R : Type u) [Ring R] : Prop where
  /-- Every finitely generated stably free $R$-module in universe `u` is free. Use
  `Ring.IsHermiteRing.free_of_isStablyFree` for modules in an arbitrary universe. -/
  free_of_isStablyFree_univ (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.IsStablyFree R M] : Module.Free R M

/-- Characterization of `Ring.IsHermiteRing`: a ring $R$ is an Hermite ring if and only if every
finitely generated stably free $R$-module in the same universe is free. -/
@[simp, grind =]
theorem isHermiteRing_iff {R : Type u} [Ring R] :
    IsHermiteRing R ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M]
        [Module.Finite R M] [Module.IsStablyFree R M], Module.Free R M :=
  ⟨fun h ↦ h.free_of_isStablyFree_univ, fun h ↦ ⟨h⟩⟩

/-- Universe-polymorphic elimination principle for `Ring.IsHermiteRing`: over an Hermite ring $R$,
every finitely generated stably free $R$-module $M$ (in any universe) is free. -/
theorem IsHermiteRing.free_of_isStablyFree {R : Type u} [Ring R] [IsHermiteRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsStablyFree R M] :
    Module.Free R M := by
  have : Small.{u} M := Module.Finite.small.{u} R M
  let e : Shrink.{u} M ≃ₗ[R] M := Shrink.linearEquiv R M
  have : Module.Finite R (Shrink.{u} M) := Module.Finite.equiv e.symm
  have : Module.Free R (Shrink.{u} M) := IsHermiteRing.free_of_isStablyFree_univ (Shrink.{u} M)
  exact Module.Free.of_equiv e

private theorem completableRow_of_free_ker {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    [NeZero n] {v : Fin n → R} (hv : Module.IsUnimodular R v)
    [Module.Free R (LinearMap.ker (Matrix.rowLinearMap v))] :
    Matrix.IsCompletableRow v := by
  classical
  have hsurj : Function.Surjective (Matrix.rowLinearMap v) :=
    Matrix.isUnimodular_iff_surjective_rowLinearMap.mp hv
  obtain ⟨eSplit⟩ := Module.nonempty_ker_prod_self_linearEquiv hsurj
  have : Module.Finite R (LinearMap.ker (Matrix.rowLinearMap v)) :=
    Module.finite_ker_of_surjective hsurj
  let b := Module.Free.chooseBasis R (LinearMap.ker (Matrix.rowLinearMap v))
  let _ : Fintype (Module.Free.ChooseBasisIndex R (LinearMap.ker (Matrix.rowLinearMap v))) :=
    Fintype.ofFinite _
  have hcard : Fintype.card
      (Module.Free.ChooseBasisIndex R (LinearMap.ker (Matrix.rowLinearMap v))) + 1 = n := by
    have h1 := eSplit.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun,
      Module.finrank_eq_card_chooseBasisIndex (R := R)] at h1
    exact h1
  have hcardSub : Fintype.card {j : Fin n // j ≠ (0 : Fin n)} =
      Fintype.card
        (Module.Free.ChooseBasisIndex R (LinearMap.ker (Matrix.rowLinearMap v))) := by
    have hsub1 : Fintype.card {x : Fin n // x = (0 : Fin n)} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, hsub1, Fintype.card_fin]; omega
  let eKer : LinearMap.ker (Matrix.rowLinearMap v) ≃ₗ[R] ({j : Fin n // j ≠ 0} → R) :=
    b.equivFun.trans (LinearEquiv.funCongrLeft R R (Fintype.equivOfCardEq hcardSub.symm).symm)
  rw [Matrix.isCompletableRow_def]
  exact Matrix.isCompletableRowAt_iff_isUnimodular_and_ker_equiv.mpr ⟨hv, ⟨eKer⟩⟩

/-- Row-completion characterization of commutative Hermite rings: a commutative ring $R$ is an
Hermite ring if and only if for every $n \ge 1$, every unimodular row $v : \mathrm{Fin}\,n \to R$ is
completable in $\mathrm{GL}_n(R)$. -/
theorem isHermiteRing_iff_forall_isCompletableRow {R : Type u} [CommRing R] :
    IsHermiteRing R ↔
      ∀ (n : ℕ) [NeZero n] (v : Fin n → R),
        Module.IsUnimodular R v → Matrix.IsCompletableRow v := by
  constructor
  · intro hHerm n hn v hv
    rcases subsingleton_or_nontrivial R with hsub | hnon
    · exact Matrix.isCompletableRow_iff.mpr ⟨1, Subsingleton.elim _ _⟩
    · have hsurj : Function.Surjective (Matrix.rowLinearMap v) :=
        Matrix.isUnimodular_iff_surjective_rowLinearMap.mp hv
      have : Module.Finite R (LinearMap.ker (Matrix.rowLinearMap v)) :=
        Module.finite_ker_of_surjective hsurj
      have : Module.IsStablyFree R (LinearMap.ker (Matrix.rowLinearMap v)) :=
        Module.isStablyFree_ker_of_surjective hsurj
      have : Module.Free R (LinearMap.ker (Matrix.rowLinearMap v)) :=
        IsHermiteRing.free_of_isStablyFree (LinearMap.ker (Matrix.rowLinearMap v))
      exact completableRow_of_free_ker hv
  · intro hcomp
    refine ⟨fun M _ _ _ _ ↦ ?_⟩
    obtain ⟨k, m, ⟨eInit⟩⟩ :=
      (Module.finite_and_isStablyFree_iff R M).mp ⟨inferInstance, inferInstance⟩
    suffices H : ∀ (k m : ℕ), Nonempty ((M × (Fin k → R)) ≃ₗ[R] (Fin m → R)) → Module.Free R M from
      H k m ⟨eInit⟩
    intro k
    induction k with
    | zero => exact fun m ⟨e⟩ ↦ Module.Free.of_equiv (LinearEquiv.prodUnique.symm.trans e).symm
    | succ k ih =>
      intro m ⟨e⟩
      cases m with
      | zero =>
        have : Subsingleton (M × (Fin (k + 1) → R)) := e.toEquiv.subsingleton
        have : Subsingleton M :=
          ⟨fun x y ↦ congrArg Prod.fst (Subsingleton.elim (x, (0 : Fin (k + 1) → R)) (y, 0))⟩
        exact Module.Free.of_subsingleton R M
      | succ m' =>
        let sL : (M × (Fin (k + 1) → R)) ≃ₗ[R] ((M × (Fin k → R)) × R) :=
          ((LinearEquiv.refl R M).prodCongr (LinearEquiv.piFinSnoc R (fun _ ↦ R))).trans
            (LinearEquiv.prodAssoc R M (Fin k → R) R).symm
        let ψ : ((M × (Fin k → R)) × R) ≃ₗ[R] (Fin (m' + 1) → R) := sL.symm.trans e
        let π : (Fin (m' + 1) → R) →ₗ[R] R :=
          LinearMap.snd R (M × (Fin k → R)) R ∘ₗ ψ.symm.toLinearMap
        let v : Fin (m' + 1) → R := fun j ↦ π (Pi.single j 1)
        have hπ_eq : Matrix.rowLinearMap v = π := by
          apply LinearMap.ext; intro u
          have hu : u = ∑ j : Fin (m' + 1), u j • Pi.single j (1 : R) := by
            ext l; simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hu]
          simp [Matrix.rowLinearMap_apply, dotProduct, v, map_sum, map_smul, smul_eq_mul]
        have hsurj : Function.Surjective (Matrix.rowLinearMap v) := by
          rw [hπ_eq]; exact (LinearMap.snd_surjective (R := R)).comp ψ.symm.surjective
        have hv : Module.IsUnimodular R v :=
          Matrix.isUnimodular_iff_surjective_rowLinearMap.mpr hsurj
        have hc : Matrix.IsCompletableRowAt (0 : Fin (m' + 1)) v := by
          rw [← Matrix.isCompletableRow_def]; exact hcomp (m' + 1) v hv
        obtain ⟨_, ⟨eKer⟩⟩ := Matrix.isCompletableRowAt_iff_isUnimodular_and_ker_equiv.mp hc
        let ιL : (M × (Fin k → R)) →ₗ[R] Fin (m' + 1) → R :=
          ψ.toLinearMap ∘ₗ LinearMap.inl R (M × (Fin k → R)) R
        let eKerM : (M × (Fin k → R)) ≃ₗ[R] LinearMap.ker (Matrix.rowLinearMap v) :=
          { toFun := fun x ↦ ⟨ιL x, by rw [LinearMap.mem_ker, hπ_eq]; simp [π, ιL]⟩
            map_add' := fun x y ↦ Subtype.ext (map_add ιL x y)
            map_smul' := fun r x ↦ Subtype.ext (map_smul ιL r x)
            invFun := fun u ↦ (ψ.symm u.val).1
            left_inv := fun x ↦ by simp [ιL]
            right_inv := fun ⟨u, hu⟩ ↦ by
              apply Subtype.ext
              have hsnd : (ψ.symm u).2 = 0 := by
                have h0 := LinearMap.mem_ker.mp hu
                rwa [hπ_eq] at h0
              change ψ ((ψ.symm u).1, 0) = u
              calc ψ ((ψ.symm u).1, 0) = ψ ((ψ.symm u).1, (ψ.symm u).2) := by rw [hsnd]
                _ = u := ψ.apply_symm_apply u }
        let eSubFin : ({j : Fin (m' + 1) // j ≠ 0} → R) ≃ₗ[R] (Fin m' → R) :=
          LinearEquiv.funCongrLeft R R
            { toFun := fun l ↦ ⟨l.succ, Fin.succ_ne_zero l⟩
              invFun := fun j ↦ j.val.pred j.property
              left_inv := fun l ↦ Fin.pred_succ l
              right_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (Fin.succ_pred j hj) }
        exact ih m' ⟨(eKerM.trans eKer).trans eSubFin⟩

private theorem isHermiteRing_of_ringEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [IsHermiteRing R] (e : R ≃+* S) : IsHermiteRing S := by
  rw [isHermiteRing_iff_forall_isCompletableRow]
  intro n hn v hv
  obtain ⟨w, hw⟩ := Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mp hv
  have hu : Module.IsUnimodular R (e.symm ∘ v) := by
    refine Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr ⟨e.symm ∘ w, ?_⟩
    have hmap : e ((e.symm ∘ v) ⬝ᵥ (e.symm ∘ w)) = v ⬝ᵥ w := by simp [dotProduct, map_sum]
    exact e.injective (by rw [hmap, hw, map_one])
  have hc :=
    ((isHermiteRing_iff_forall_isCompletableRow.mp ‹IsHermiteRing R›) n (e.symm ∘ v) hu).map
      e.toRingHom
  have hcomp : (e.toRingHom ∘ (e.symm ∘ v)) = v := by ext j; simp
  rwa [hcomp] at hc

/-- Ring-isomorphic commutative rings simultaneously satisfy or fail `Ring.IsHermiteRing`. -/
theorem isHermiteRing_congr {R : Type u} {S : Type v} [CommRing R] [CommRing S] (e : R ≃+* S) :
    IsHermiteRing R ↔ IsHermiteRing S :=
  ⟨fun _ ↦ isHermiteRing_of_ringEquiv e, fun _ ↦ isHermiteRing_of_ringEquiv e.symm⟩

/-- A binary product $R_1 \times R_2$ of commutative rings is an Hermite ring if and only if both
$R_1$ and $R_2$ are Hermite rings. -/
theorem isHermiteRing_prod_iff {R₁ : Type u} {R₂ : Type v} [CommRing R₁] [CommRing R₂] :
    IsHermiteRing (R₁ × R₂) ↔ IsHermiteRing R₁ ∧ IsHermiteRing R₂ := by
  simp only [isHermiteRing_iff_forall_isCompletableRow, Matrix.isCompletableRow_def]
  refine ⟨fun h ↦ ⟨fun n hn v₁ hv₁ ↦ ?_, fun n hn v₂ hv₂ ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ n hn v hv ↦ ?_⟩
  · obtain ⟨w₁, hw₁⟩ := Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mp hv₁
    let e₀ : Fin n → R₂ := Pi.single (0 : Fin n) (1 : R₂)
    have hv : Module.IsUnimodular (R₁ × R₂) (fun j ↦ (v₁ j, e₀ j)) := by
      refine Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr ⟨fun j ↦ (w₁ j, e₀ j), ?_⟩
      ext
      · simpa [dotProduct, Prod.fst_sum] using hw₁
      · simp [dotProduct, Prod.snd_sum, e₀, Pi.single_apply]
    exact (Matrix.isCompletableRowAt_prod_iff.mp (h n _ hv)).1
  · obtain ⟨w₂, hw₂⟩ := Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mp hv₂
    let e₀ : Fin n → R₁ := Pi.single (0 : Fin n) (1 : R₁)
    have hv : Module.IsUnimodular (R₁ × R₂) (fun j ↦ (e₀ j, v₂ j)) := by
      refine Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr ⟨fun j ↦ (e₀ j, w₂ j), ?_⟩
      ext
      · simp [dotProduct, Prod.fst_sum, e₀, Pi.single_apply]
      · simpa [dotProduct, Prod.snd_sum] using hw₂
    exact (Matrix.isCompletableRowAt_prod_iff.mp (h n _ hv)).2
  · obtain ⟨w, hw⟩ := Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mp hv
    have hv₁ : Module.IsUnimodular R₁ (Prod.fst ∘ v) :=
      Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr ⟨Prod.fst ∘ w,
        by simpa [dotProduct, Prod.fst_sum] using congrArg Prod.fst hw⟩
    have hv₂ : Module.IsUnimodular R₂ (Prod.snd ∘ v) :=
      Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr ⟨Prod.snd ∘ w,
        by simpa [dotProduct, Prod.snd_sum] using congrArg Prod.snd hw⟩
    exact Matrix.isCompletableRowAt_prod_iff.mpr ⟨h₁ n _ hv₁, h₂ n _ hv₂⟩

/-- A binary product of commutative Hermite rings is an Hermite ring. -/
instance instIsHermiteRingProd {R₁ : Type u} {R₂ : Type v} [CommRing R₁] [CommRing R₂]
    [IsHermiteRing R₁] [IsHermiteRing R₂] : IsHermiteRing (R₁ × R₂) :=
  isHermiteRing_prod_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Every ring with Bass stable range one is an Hermite ring by Evans's cancellation theorem. -/
instance IsHermiteRing.of_hasStableRangeOne {R : Type u} [Ring R] [HasStableRangeOne R] :
    IsHermiteRing R where
  free_of_isStablyFree_univ _ _ _ _ _ := Module.free_of_isStablyFree_of_hasStableRangeOne_end

/-- Every (not necessarily commutative) local ring is an Hermite ring. -/
instance IsHermiteRing.of_isLocalRing {R : Type u} [Ring R] [IsLocalRing R] :
    IsHermiteRing R where
  free_of_isStablyFree_univ _ _ _ _ _ := Module.free_of_isStablyFree_of_isLocalRing

/-- Every left Artinian ring is an Hermite ring. -/
instance IsHermiteRing.of_isArtinianRing {R : Type u} [Ring R] [IsArtinianRing R] :
    IsHermiteRing R where
  free_of_isStablyFree_univ _ _ _ _ _ := Module.free_of_isStablyFree_of_isArtinianRing

/-- Concrete `[Nontrivial]` positive witness: the field $\mathbb{Q}$ is an Hermite ring. -/
theorem isHermiteRing_rat : IsHermiteRing ℚ := inferInstance

end HermiteRing

/-! ### Algebraic $2$-sphere obstruction to length-$3$ completion -/

section SphereObstruction

/-- The coordinate ring $\mathbb{R}[X, Y, Z] / (X^2 + Y^2 + Z^2 - 1)$ of the real $2$-sphere. -/
abbrev SphereTwoCoordRing : Type :=
  MvPolynomial (Fin 3) ℝ ⧸
    Ideal.span {∑ j : Fin 3, (MvPolynomial.X j : MvPolynomial (Fin 3) ℝ) ^ 2 - 1}

/-- The tautological length-$3$ coordinate row $(\bar{X}, \bar{Y}, \bar{Z})$ over
`Ring.SphereTwoCoordRing`. -/
noncomputable def sphereTwoRow : Fin 3 → SphereTwoCoordRing :=
  fun j ↦ Ideal.Quotient.mk _ (MvPolynomial.X j)

/-- Definitional unfolding of `Ring.sphereTwoRow` as the quotient classes of `MvPolynomial.X`. -/
theorem sphereTwoRow_def (j : Fin 3) :
    sphereTwoRow j =
      Ideal.Quotient.mk
        (Ideal.span {∑ k : Fin 3, (MvPolynomial.X k : MvPolynomial (Fin 3) ℝ) ^ 2 - 1})
        (MvPolynomial.X j) := by rfl

private lemma eval_eq_zero_of_mem_sphereTwoIdeal
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ Ideal.span {∑ j : Fin 3, (MvPolynomial.X j : MvPolynomial (Fin 3) ℝ) ^ 2 - 1}) :
    MvPolynomial.eval (fun j : Fin 3 ↦ (x : EuclideanSpace ℝ (Fin 3)) j) p = 0 := by
  rw [Ideal.mem_span_singleton] at hp
  obtain ⟨q, rfl⟩ := hp
  have hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hsq : ∑ j : Fin 3, ((x : EuclideanSpace ℝ (Fin 3)) j) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 3))
    rw [hx, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  simp [map_sub, map_sum, hsq]

/-- Evaluation homomorphism `Ring.SphereTwoCoordRing →+* ℝ` at a point $x$ on the unit sphere
$S^2 = \{x \in \mathbb{R}^3 \mid \|x\|_2 = 1\}$ of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def sphereTwoEval (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    SphereTwoCoordRing →+* ℝ :=
  Ideal.Quotient.lift
    (Ideal.span {∑ j : Fin 3, (MvPolynomial.X j : MvPolynomial (Fin 3) ℝ) ^ 2 - 1})
    (MvPolynomial.eval (fun j : Fin 3 ↦ (x : EuclideanSpace ℝ (Fin 3)) j))
    fun _ hp ↦ eval_eq_zero_of_mem_sphereTwoIdeal x hp

/-- Evaluation of `Ring.sphereTwoEval x` on a quotient class `Ideal.Quotient.mk _ p` equals
polynomial evaluation of `p` at the coordinates of `x`. -/
@[simp, grind =]
theorem sphereTwoEval_mk (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (p : MvPolynomial (Fin 3) ℝ) :
    sphereTwoEval x
      (Ideal.Quotient.mk
        (Ideal.span {∑ k : Fin 3, (MvPolynomial.X k : MvPolynomial (Fin 3) ℝ) ^ 2 - 1}) p) =
      MvPolynomial.eval (fun j : Fin 3 ↦ (x : EuclideanSpace ℝ (Fin 3)) j) p := by rfl

/-- Evaluating `Ring.sphereTwoEval x` on the $j$-th entry of `Ring.sphereTwoRow` yields the $j$-th
coordinate of $x \in S^2$. -/
@[simp, grind =]
theorem sphereTwoEval_sphereTwoRow (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (j : Fin 3) :
    sphereTwoEval x (sphereTwoRow j) = (x : EuclideanSpace ℝ (Fin 3)) j := by
  simp [sphereTwoRow_def]

/-- The real $2$-sphere coordinate ring `Ring.SphereTwoCoordRing` is nontrivial ($1 \ne 0$). -/
instance instNontrivialSphereTwoCoordRing : Nontrivial SphereTwoCoordRing :=
  (sphereTwoEval ⟨EuclideanSpace.single 0 1, by simp⟩).domain_nontrivial

/-- Defining sphere relation $\bar{X}^2 + \bar{Y}^2 + \bar{Z}^2 = 1$ in
`Ring.SphereTwoCoordRing`. -/
theorem sum_sq_sphereTwoRow : ∑ j : Fin 3, sphereTwoRow j ^ 2 = 1 := by
  let I : Ideal (MvPolynomial (Fin 3) ℝ) :=
    Ideal.span {∑ j : Fin 3, (MvPolynomial.X j : MvPolynomial (Fin 3) ℝ) ^ 2 - 1}
  have hmem : ∑ j : Fin 3, (MvPolynomial.X j : MvPolynomial (Fin 3) ℝ) ^ 2 - 1 ∈ I :=
    Ideal.subset_span rfl
  have hzero : Ideal.Quotient.mk I (∑ j : Fin 3, MvPolynomial.X j ^ 2 - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_sum, map_one, sub_eq_zero] at hzero
  simpa [I, sphereTwoRow_def] using hzero

/-- The tautological coordinate row `Ring.sphereTwoRow` is unimodular over
`Ring.SphereTwoCoordRing`. -/
theorem isUnimodular_sphereTwoRow : Module.IsUnimodular SphereTwoCoordRing sphereTwoRow :=
  Module.isUnimodular_of_apply_eq_one (f := Matrix.rowLinearMap sphereTwoRow)
    (by simpa [Matrix.rowLinearMap_apply, dotProduct, sq] using sum_sq_sphereTwoRow)

/-- **Algebraic $2$-sphere obstruction**: the unimodular row $(\bar{X}, \bar{Y}, \bar{Z})$ over
`Ring.SphereTwoCoordRing` is not completable in $\mathrm{GL}_3$, because column $1$ of an inverse
completion matrix would evaluate to a nowhere-vanishing continuous tangent vector field on $S^2$,
contradicting the Brouwer–Poincaré hairy ball theorem. -/
theorem not_isCompletableRow_sphereTwoRow : ¬ Matrix.IsCompletableRow sphereTwoRow := by
  rw [Matrix.isCompletableRow_iff]
  rintro ⟨g, hg⟩
  let h : Matrix (Fin 3) (Fin 3) SphereTwoCoordRing := ↑g⁻¹
  have hgh : (g : Matrix (Fin 3) (Fin 3) SphereTwoCoordRing) * h = 1 := g.mul_inv
  have h01 : ∑ j : Fin 3, sphereTwoRow j * h j 1 = 0 := by
    simpa [Matrix.mul_apply, hg] using congrFun (congrFun hgh 0) 1
  have h11 : ∑ j : Fin 3, (g : Matrix (Fin 3) (Fin 3) SphereTwoCoordRing) 1 j * h j 1 = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hgh 1) 1
  choose P hP using fun j : Fin 3 ↦ Ideal.Quotient.mk_surjective (h j 1)
  let V : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := fun x ↦
    WithLp.toLp 2 fun j ↦ MvPolynomial.eval (fun k ↦ (x : EuclideanSpace ℝ (Fin 3)) k) (P j)
  have htan : TauCeti.IsSphereTangentField V := TauCeti.isSphereTangentField_iff.mpr
    ⟨(PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
        (MvPolynomial.continuous_eval (P j)).comp
          (continuous_pi fun k ↦ (PiLp.continuous_apply 2 _ k).comp continuous_subtypeVal)),
      fun x ↦ by
        rw [PiLp.inner_apply]
        have heval := congrArg (sphereTwoEval x) h01
        simp only [map_sum, map_mul, sphereTwoEval_sphereTwoRow, ← hP, sphereTwoEval_mk,
          map_zero] at heval
        simpa [V, mul_comm] using heval⟩
  obtain ⟨x, hx0⟩ := TauCeti.exists_eq_zero_of_isSphereTangentField_fin_three htan
  have hPx (j : Fin 3) : sphereTwoEval x (h j 1) = 0 := by
    rw [← hP j, sphereTwoEval_mk]
    simpa [V] using congrFun (congrArg WithLp.ofLp hx0) j
  have heval1 := congrArg (sphereTwoEval x) h11
  simp only [map_sum, map_mul, hPx, mul_zero, Finset.sum_const_zero, map_one] at heval1
  exact zero_ne_one heval1

/-- The algebraic tangent module $\ker(\varphi_{v_{S^2}})$ over `Ring.SphereTwoCoordRing` is
nontrivial, witnessed by the rotational vector $(-\bar{Y}, \bar{X}, 0)$. -/
theorem nontrivial_ker_sphereTwoRow :
    Nontrivial (LinearMap.ker (Matrix.rowLinearMap sphereTwoRow)) := by
  let u : Fin 3 → SphereTwoCoordRing := ![-sphereTwoRow 1, sphereTwoRow 0, 0]
  have hu : u ∈ LinearMap.ker (Matrix.rowLinearMap sphereTwoRow) := by
    have hsum : ∑ j : Fin 3, u j * sphereTwoRow j = 0 := by
      rw [Fin.sum_univ_three]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h2 : (![-sphereTwoRow 1, sphereTwoRow 0, 0] : Fin 3 → SphereTwoCoordRing) 2 = 0 := rfl
      rw [h2]; ring
    exact LinearMap.mem_ker.mpr hsum
  have hne : (⟨u, hu⟩ : LinearMap.ker (Matrix.rowLinearMap sphereTwoRow)) ≠ 0 := by
    intro h0
    let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    have h1 := congrArg (sphereTwoEval x₀) (congrFun (congrArg Subtype.val h0) 1)
    simp [u, x₀] at h1
  exact ⟨⟨⟨u, hu⟩, 0, hne⟩⟩

/-- The algebraic tangent module $\ker(\varphi_{v_{S^2}})$ is finitely generated over
`Ring.SphereTwoCoordRing`. -/
theorem finite_ker_sphereTwoRow :
    Module.Finite SphereTwoCoordRing (LinearMap.ker (Matrix.rowLinearMap sphereTwoRow)) :=
  Module.finite_ker_of_surjective
    (Matrix.isUnimodular_iff_surjective_rowLinearMap.mp isUnimodular_sphereTwoRow)

/-- The algebraic tangent module $\ker(\varphi_{v_{S^2}})$ is stably free over
`Ring.SphereTwoCoordRing`. -/
theorem isStablyFree_ker_sphereTwoRow :
    Module.IsStablyFree SphereTwoCoordRing (LinearMap.ker (Matrix.rowLinearMap sphereTwoRow)) :=
  Module.isStablyFree_ker_of_surjective
    (Matrix.isUnimodular_iff_surjective_rowLinearMap.mp isUnimodular_sphereTwoRow)

/-- The stably free algebraic tangent module $\ker(\varphi_{v_{S^2}})$ is **not** free over
`Ring.SphereTwoCoordRing`. -/
theorem not_free_ker_sphereTwoRow :
    ¬ Module.Free SphereTwoCoordRing (LinearMap.ker (Matrix.rowLinearMap sphereTwoRow)) :=
  fun _ ↦ not_isCompletableRow_sphereTwoRow (completableRow_of_free_ker isUnimodular_sphereTwoRow)

/-- The real $2$-sphere coordinate ring `Ring.SphereTwoCoordRing` is **not** an Hermite ring. -/
theorem not_isHermiteRing_sphereTwoCoordRing : ¬ IsHermiteRing SphereTwoCoordRing := fun hHerm ↦
  not_isCompletableRow_sphereTwoRow
    ((isHermiteRing_iff_forall_isCompletableRow.mp hHerm) 3 sphereTwoRow isUnimodular_sphereTwoRow)

end SphereObstruction

end Ring

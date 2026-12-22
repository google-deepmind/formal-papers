module

public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.Algebra.Algebra.Frobenius.Matrix
public import TauCeti.Algebra.DualNumber.Basic

import TauCeti.LinearAlgebra.PerfectPairing.BaseChange

/-!
# Symmetrizing Traces, Dual Bases, Radon–Nikodym Central Units, and the Higman Ideal

Characteristic-free ring-theoretic foundations of symmetric algebras $(A, \tau)$ over an arbitrary
commutative ring $R$:

1. **Symmetrizing traces, associative bilinear forms, and Gram determinants**:
   `LinearMap.IsSymmetrizingTrace τ` packages traciality $\tau(a b) = \tau(b a)$ together with
   perfectness (`LinearMap.IsPerfPair`) of the multiplication pairing $(a, b) \mapsto \tau(a b)$;
   one-to-one correspondence with symmetric associative bilinear forms via $f(x, y) = f(x y, 1)$,
   the Gram-determinant criterion `LinearMap.isSymmetrizingTrace_iff_isUnit_det`, and collapse to
   `LinearMap.IsSymmetricFrobeniusFunctional` over fields.
2. **Dual bases, coordinate expansions, structure constants, and Radon–Nikodym central units**:
   `LinearMap.IsSymmetrizingTrace.dualBasis` constructs $(b_i^\vee)_{i \in \iota}$ without
   `[DecidableEq ι]`, proves left/right biorthogonality, uniqueness, bidual involutivity, primal
   and dual coordinate expansions, structure-constant multiplication formulas, and the finiteness-
   free central-unit Radon–Nikodym theorem
   `LinearMap.IsSymmetrizingTrace.existsUnique_mem_center_isUnit_of_isSymmetrizingTrace`.
3. **Scalar extension (`Module.Dual.baseChange`)**: `LinearMap.IsSymmetrizingTrace.baseChange` and
   `LinearMap.IsSymmetrizingTrace.baseChange_dualBasis` along any commutative $R$-algebra $S$.
4. **Casimir intertwining identities and the Higman ideal**: tensor Casimir identities in
   $A \otimes_R A$, the $Z_R(A)$-linear Higman transfer map `higmanMap`, and complete basis and
   trace invariance of the Higman ideal `higmanIdeal` (`higmanIdeal_eq_of_basis_of_trace`).
5. **Nontrivial witnesses**: `Matrix.traceLinearMap (Fin 2) ℚ ℚ` (`higmanIdeal = ⊤`) and
   `DualNumber R` with `TrivSqZeroExt.sndHom R R` (`higmanIdeal ≠ ⊤` on `DualNumber ℚ`).

## Main declarations

* `LinearMap.IsSymmetrizingTrace`, `LinearMap.isSymmetrizingTrace_def`,
  `LinearMap.isSymmetrizingTrace_iff`, `LinearMap.BilinForm.eq_mul_compr₂_flip_one`,
  `LinearMap.BilinForm.isSymm_iff_flip_one_mul_comm`,
  `LinearMap.isUnit_det_toMatrix_mul_compr₂_iff_isPerfPair`,
  `LinearMap.isSymmetrizingTrace_iff_isUnit_det`,
  `LinearMap.isSymmetrizingTrace_iff_isSymmetricFrobeniusFunctional`.
* `LinearMap.IsSymmetrizingTrace.dualBasis`, `LinearMap.IsSymmetrizingTrace.dualBasis_dualBasis`,
  `LinearMap.IsSymmetrizingTrace.eq_dualBasis_of_apply_mul`,
  `LinearMap.IsSymmetrizingTrace.sum_apply_mul_dualBasis`,
  `LinearMap.IsSymmetrizingTrace.self_mul_dualBasis_eq_sum`,
  `LinearMap.IsSymmetrizingTrace.dualBasis_mul_self_eq_sum`,
  `LinearMap.IsSymmetrizingTrace.twistCenterUnit`,
  `LinearMap.IsSymmetrizingTrace.existsUnique_mem_center_isUnit_of_isSymmetrizingTrace`,
  `LinearMap.IsSymmetrizingTrace.dualBasis_eq_inv_twistCenterUnit_mul`.
* `LinearMap.IsSymmetrizingTrace.baseChange`,
  `LinearMap.IsSymmetrizingTrace.baseChange_dualBasis`.
* `LinearMap.IsSymmetrizingTrace.sum_mul_tmul_dualBasis_eq`,
  `LinearMap.IsSymmetrizingTrace.higmanLinearMap`, `LinearMap.IsSymmetrizingTrace.higmanMap`,
  `LinearMap.IsSymmetrizingTrace.higmanIdeal`,
  `LinearMap.IsSymmetrizingTrace.higmanIdeal_eq_of_basis_of_trace`.
* `Matrix.isSymmetrizingTrace_traceLinearMap_fin_two_rat`, `Matrix.higmanIdeal_fin_two_rat`,
  `DualNumber.isSymmetrizingTrace_sndHom`, `DualNumber.dualBasis_dualNumberBasis`,
  `DualNumber.higmanIdeal_ne_top_rat`.

## References

* Yanbo Li, *Centers of symmetric cellular algebras*, arXiv:0911.4576 (2009) (source licensed
  under CC BY 3.0).
-/

public section

open scoped TensorProduct

universe u v w u' w'

namespace LinearMap

section SymmetrizingTrace

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- A linear functional $\tau : A \to_R R$ on an $R$-algebra $A$ over a commutative ring $R$ is a
**symmetrizing trace** when $\tau(a b) = \tau(b a)$ for all $a, b \in A$ and the induced bilinear
pairing $(a, b) \mapsto \tau(a b)$ is a perfect pairing (`LinearMap.IsPerfPair`). -/
def IsSymmetrizingTrace (τ : A →ₗ[R] R) : Prop :=
  (∀ a b : A, τ (a * b) = τ (b * a)) ∧ ((LinearMap.mul R A).compr₂ τ).IsPerfPair

/-- Definitional characterization of `LinearMap.IsSymmetrizingTrace`. -/
theorem isSymmetrizingTrace_def (τ : A →ₗ[R] R) :
    τ.IsSymmetrizingTrace =
      ((∀ a b : A, τ (a * b) = τ (b * a)) ∧ ((LinearMap.mul R A).compr₂ τ).IsPerfPair) := (rfl)

@[simp, grind =]
theorem isSymmetrizingTrace_iff {τ : A →ₗ[R] R} :
    τ.IsSymmetrizingTrace ↔
      (∀ a b : A, τ (a * b) = τ (b * a)) ∧ ((LinearMap.mul R A).compr₂ τ).IsPerfPair := (Iff.rfl)

namespace IsSymmetrizingTrace

variable {τ : A →ₗ[R] R}

/-- Cyclic traciality $\tau(a b) = \tau(b a)$ of a symmetrizing trace $\tau$. -/
theorem apply_mul_comm (hτ : τ.IsSymmetrizingTrace) (a b : A) :
    τ (a * b) = τ (b * a) := hτ.1 a b

/-- The multiplication pairing $(a, b) \mapsto \tau(a b)$ of a symmetrizing trace is perfect. -/
theorem isPerfPair (hτ : τ.IsSymmetrizingTrace) :
    ((LinearMap.mul R A).compr₂ τ).IsPerfPair := hτ.2

/-- Every symmetrizing trace is a symmetric Frobenius functional. -/
theorem isSymmetricFrobeniusFunctional (hτ : τ.IsSymmetrizingTrace) :
    τ.IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := isFrobeniusFunctional_iff.mpr
    ⟨fun a ha ↦ hτ.isPerfPair.separatingLeft a fun b ↦ ha b,
     fun b hb ↦ hτ.isPerfPair.separatingRight b fun a ↦ hb a⟩
  apply_mul_comm := hτ.apply_mul_comm

/-- Left separation for a symmetrizing trace: if $\tau(x b) = \tau(y b)$ for all $b \in A$, then
$x = y$. -/
theorem eq_of_forall_apply_mul_eq_left (hτ : τ.IsSymmetrizingTrace) {x y : A}
    (h : ∀ b : A, τ (x * b) = τ (y * b)) : x = y :=
  hτ.isPerfPair.bijective_left.injective (LinearMap.ext fun b ↦ h b)

/-- Right separation for a symmetrizing trace: if $\tau(a x) = \tau(a y)$ for all $a \in A$, then
$x = y$. -/
theorem eq_of_forall_apply_mul_eq_right (hτ : τ.IsSymmetrizingTrace) {x y : A}
    (h : ∀ a : A, τ (a * x) = τ (a * y)) : x = y :=
  hτ.isSymmetricFrobeniusFunctional.isFrobeniusFunctional.eq_of_forall_apply_mul_eq h

end IsSymmetrizingTrace

/-- Any associative bilinear form $f : A \times A \to R$ satisfies $f(x, y) = f(x y, 1)$. -/
theorem BilinForm.apply_eq_apply_mul_one {f : LinearMap.BilinForm R A}
    (hassoc : ∀ a b c : A, f (a * b) c = f a (b * c)) (x y : A) :
    f x y = f (x * y) 1 := by
  rw [hassoc, mul_one]

/-- Any associative bilinear form $f : A \times A \to R$ is recovered from the linear functional
$a \mapsto f(a, 1)$ via `LinearMap.mul` and `LinearMap.compr₂`. -/
theorem BilinForm.eq_mul_compr₂_flip_one {f : LinearMap.BilinForm R A}
    (hassoc : ∀ a b c : A, f (a * b) c = f a (b * c)) :
    f = (LinearMap.mul R A).compr₂ (f.flip 1) := by
  ext x y
  exact f.apply_eq_apply_mul_one hassoc x y

/-- An associative bilinear form $f$ is symmetric if and only if $a \mapsto f(a, 1)$ is tracial. -/
theorem BilinForm.isSymm_iff_flip_one_mul_comm {f : LinearMap.BilinForm R A}
    (hassoc : ∀ a b c : A, f (a * b) c = f a (b * c)) :
    f.IsSymm ↔ ∀ a b : A, f.flip 1 (a * b) = f.flip 1 (b * a) := by
  rw [LinearMap.BilinForm.isSymm_def]
  refine ⟨fun h a b ↦ ?_, fun h x y ↦ ?_⟩
  · change f (a * b) 1 = f (b * a) 1
    rw [← f.apply_eq_apply_mul_one hassoc a b, ← f.apply_eq_apply_mul_one hassoc b a, h]
  · rw [f.apply_eq_apply_mul_one hassoc x y, f.apply_eq_apply_mul_one hassoc y x]
    exact h x y

/-- Given a finite $R$-basis $b$ of $A$, the multiplication pairing $(x, y) \mapsto \tau(x y)$ is a
perfect pairing if and only if the determinant of its Gram matrix in $b$ is a unit in $R$. -/
theorem isUnit_det_toMatrix_mul_compr₂_iff_isPerfPair {ι : Type w} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (τ : A →ₗ[R] R) :
    IsUnit (LinearMap.BilinForm.toMatrix b ((LinearMap.mul R A).compr₂ τ)).det ↔
      ((LinearMap.mul R A).compr₂ τ).IsPerfPair := by
  let p : LinearMap.BilinForm R A := (LinearMap.mul R A).compr₂ τ
  have hmatL : LinearMap.toMatrix b b.dualBasis p =
      Matrix.transpose (LinearMap.BilinForm.toMatrix b p) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Module.Basis.dualBasis_repr, Matrix.transpose_apply,
      LinearMap.BilinForm.toMatrix_apply]
  have hmatR : LinearMap.toMatrix b b.dualBasis p.flip = LinearMap.BilinForm.toMatrix b p := by
    ext i j
    rw [LinearMap.toMatrix_apply, Module.Basis.dualBasis_repr, LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hbij_iff : ∀ (q : A →ₗ[R] Module.Dual R A),
      Function.Bijective q ↔ IsUnit (LinearMap.toMatrix b b.dualBasis q) := by
    intro q
    let f : A →ₗ[R] A := b.toDualEquiv.symm.toLinearMap ∘ₗ q
    have hmat_f : LinearMap.toMatrix b b f = LinearMap.toMatrix b b.dualBasis q :=
      (q.toMatrix_map_right b b b.toDualEquiv).symm
    rw [← hmat_f, LinearMap.isUnit_toMatrix_iff, Module.End.isUnit_iff]
    exact ⟨fun hq ↦ b.toDualEquiv.symm.bijective.comp hq, fun hf ↦ by
      have heq : q = b.toDualEquiv.toLinearMap ∘ₗ f := by ext x y; simp [f]
      rw [heq]; exact b.toDualEquiv.bijective.comp hf⟩
  rw [← Matrix.isUnit_iff_isUnit_det]
  refine ⟨fun hu ↦ ⟨(hbij_iff p).mpr ?_, (hbij_iff p.flip).mpr ?_⟩, fun hp ↦ ?_⟩
  · rw [hmatL, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu
  · rwa [hmatR]
  · rw [← hmatR]
    exact (hbij_iff p.flip).mp hp.bijective_right

/-- Given a finite $R$-basis $b$ of $A$, $\tau : A \to_R R$ is a symmetrizing trace if and only if
$\tau$ is tracial and the Gram matrix of $(x, y) \mapsto \tau(x y)$ in $b$ has invertible
determinant in $R$. -/
theorem isSymmetrizingTrace_iff_isUnit_det {ι : Type w} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (τ : A →ₗ[R] R) :
    τ.IsSymmetrizingTrace ↔
      (∀ x y : A, τ (x * y) = τ (y * x)) ∧
        IsUnit (LinearMap.BilinForm.toMatrix b ((LinearMap.mul R A).compr₂ τ)).det := by
  rw [isSymmetrizingTrace_iff, isUnit_det_toMatrix_mul_compr₂_iff_isPerfPair]

end SymmetrizingTrace

section FieldSymmetrizing

variable {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]

/-- Over a field $K$ on a finite-dimensional $K$-algebra $A$, symmetrizing traces coincide with
symmetric Frobenius functionals (`LinearMap.IsSymmetricFrobeniusFunctional`). -/
theorem isSymmetrizingTrace_iff_isSymmetricFrobeniusFunctional {τ : A →ₗ[K] K} :
    τ.IsSymmetrizingTrace ↔ τ.IsSymmetricFrobeniusFunctional :=
  ⟨fun h ↦ h.isSymmetricFrobeniusFunctional,
    fun h ↦ ⟨h.apply_mul_comm, h.isFrobeniusFunctional.isPerfPair⟩⟩

end FieldSymmetrizing

/-! ### 2. Dual bases, coordinate expansions, and Radon–Nikodym central units -/

namespace IsSymmetrizingTrace

section DualBasis

variable {R : Type u} {A : Type v} {ι : Type w} [CommRing R] [Ring A] [Algebra R A] [Fintype ι]
  {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)

/-- The **dual basis** $(b_i^\vee)_{i \in \iota}$ of $A$ attached to a finite $R$-basis $b$ and a
symmetrizing trace $\tau$, defined by transporting `b.coord` along the inverse of the perfect
multiplication pairing. -/
noncomputable def dualBasis (b : Module.Basis ι R A) : Module.Basis ι R A :=
  let _ := hτ.isPerfPair
  let c : Module.Basis ι R (Module.Dual R A) :=
    Module.Basis.ofRepr
      { toFun := fun f ↦ Finsupp.equivFunOnFinite.symm fun i ↦ f (b i)
        invFun := fun g ↦ ∑ i : ι, g i • b.coord i
        left_inv := fun f ↦ b.sum_dual_apply_smul_coord f
        right_inv := fun g ↦ by
          classical
          ext i
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, LinearMap.sum_apply,
            LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_apply, smul_eq_mul, mul_boole, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
        map_add' := fun _ _ ↦ by ext i; rfl
        map_smul' := fun _ _ ↦ by ext i; rfl }
  c.map ((LinearMap.mul R A).compr₂ τ).toPerfPair.symm

/-- Explicit compatibility with `b.dualBasis.map` when `[DecidableEq ι]` is available. -/
theorem dualBasis_eq_dualBasis_map [DecidableEq ι] (b : Module.Basis ι R A) :
    let _ := hτ.isPerfPair
    hτ.dualBasis b = b.dualBasis.map ((LinearMap.mul R A).compr₂ τ).toPerfPair.symm := by
  let _ := hτ.isPerfPair
  ext j
  change ((LinearMap.mul R A).compr₂ τ).toPerfPair.symm
      (∑ i : ι, (Finsupp.single j (1 : R) : ι →₀ R) i • b.coord i) =
    ((LinearMap.mul R A).compr₂ τ).toPerfPair.symm (b.dualBasis j)
  congr 1; ext x
  rw [Module.Basis.coe_dualBasis]
  simp only [Finsupp.single_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.Basis.coord_apply, smul_eq_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Evaluating $\tau(b_j^\vee \cdot x)$ recovers the $j$-th coordinate of $x$ in the basis $b$. -/
@[simp, grind =]
theorem apply_dualBasis_mul (b : Module.Basis ι R A) (j : ι) (x : A) :
    τ (hτ.dualBasis b j * x) = b.repr x j := by
  classical
  let _ := hτ.isPerfPair
  rw [hτ.dualBasis_eq_dualBasis_map b, Module.Basis.map_apply]
  have h := LinearMap.congr_fun
    (((LinearMap.mul R A).compr₂ τ).apply_symm_toPerfPair_self (b.dualBasis j)) x
  simpa only [LinearMap.compr₂_apply, LinearMap.mul_apply', Module.Basis.dualBasis_apply] using h

/-- Evaluating $\tau(x \cdot b_j^\vee)$ recovers the $j$-th coordinate of $x$ in the basis $b$. -/
@[simp, grind =]
theorem apply_mul_dualBasis (b : Module.Basis ι R A) (x : A) (j : ι) :
    τ (x * hτ.dualBasis b j) = b.repr x j := by
  rw [hτ.apply_mul_comm, hτ.apply_dualBasis_mul]

/-- Right biorthogonality $\tau(b_j^\vee b_i) = \delta_{i, j}$. -/
@[grind =]
theorem apply_dualBasis_mul_self [DecidableEq ι] (b : Module.Basis ι R A) (j i : ι) :
    τ (hτ.dualBasis b j * b i) = if i = j then 1 else 0 := by
  rw [hτ.apply_dualBasis_mul, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Left biorthogonality $\tau(b_i b_j^\vee) = \delta_{i, j}$. -/
@[grind =]
theorem apply_self_mul_dualBasis [DecidableEq ι] (b : Module.Basis ι R A) (i j : ι) :
    τ (b i * hτ.dualBasis b j) = if i = j then 1 else 0 := by
  rw [hτ.apply_mul_comm, hτ.apply_dualBasis_mul_self]

/-- Coordinates in `hτ.dualBasis b` are given by pairing on the right with `b`:
`(hτ.dualBasis b).repr x i = τ (x * b i)`. -/
@[simp, grind =]
theorem dualBasis_repr (b : Module.Basis ι R A) (x : A) (i : ι) :
    (hτ.dualBasis b).repr x i = τ (x * b i) := by
  classical
  let _ := hτ.isPerfPair
  rw [hτ.dualBasis_eq_dualBasis_map b, Module.Basis.map_repr, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, Module.Basis.dualBasis_repr, LinearMap.toPerfPair_apply,
    LinearMap.compr₂_apply, LinearMap.mul_apply']

/-- Coordinates in `hτ.dualBasis b` are also given by `τ (b i * x)`. -/
theorem dualBasis_repr_eq_apply_mul (b : Module.Basis ι R A) (x : A) (i : ι) :
    (hτ.dualBasis b).repr x i = τ (b i * x) := by
  rw [hτ.dualBasis_repr, hτ.apply_mul_comm]

/-- **Uniqueness of the dual basis** (right pairing form): any family $D : \iota \to A$ satisfying
$\tau(D_j b_i) = \delta_{i, j}$ coincides with `hτ.dualBasis b`. -/
theorem eq_dualBasis_of_apply_mul [DecidableEq ι] (b : Module.Basis ι R A) {D : ι → A}
    (hD : ∀ i j : ι, τ (D j * b i) = if i = j then 1 else 0) :
    D = ⇑(hτ.dualBasis b) := by
  funext j
  refine hτ.isPerfPair.bijective_left.injective (b.ext fun i ↦ ?_)
  change τ (D j * b i) = τ (hτ.dualBasis b j * b i)
  rw [hD i j, hτ.apply_dualBasis_mul_self]

/-- **Uniqueness of the dual basis** (left pairing form): any family $D : \iota \to A$ satisfying
$\tau(b_i D_j) = \delta_{i, j}$ coincides with `hτ.dualBasis b`. -/
theorem eq_dualBasis_of_apply_self_mul [DecidableEq ι] (b : Module.Basis ι R A) {D : ι → A}
    (hD : ∀ i j : ι, τ (b i * D j) = if i = j then 1 else 0) :
    D = ⇑(hτ.dualBasis b) :=
  hτ.eq_dualBasis_of_apply_mul b fun i j ↦ (hτ.apply_mul_comm (D j) (b i)).trans (hD i j)

/-- Bidual involutivity of `dualBasis`: the dual basis of `hτ.dualBasis b` is `b`. -/
@[simp, grind =]
theorem dualBasis_dualBasis (b : Module.Basis ι R A) :
    hτ.dualBasis (hτ.dualBasis b) = b := by
  classical
  ext i
  exact (congrFun (hτ.eq_dualBasis_of_apply_mul (hτ.dualBasis b) (D := ⇑b) fun k j ↦ by
    rw [hτ.apply_self_mul_dualBasis b j k]; simp only [eq_comm]) i).symm

/-- Dual coordinate expansion $x = \sum_i \tau(x b_i) b_i^\vee$. -/
theorem sum_apply_mul_dualBasis (b : Module.Basis ι R A) (x : A) :
    ∑ i : ι, τ (x * b i) • hτ.dualBasis b i = x := by
  simpa only [hτ.dualBasis_repr] using (hτ.dualBasis b).sum_repr x

/-- Dual coordinate expansion $x = \sum_i \tau(b_i x) b_i^\vee$. -/
theorem sum_apply_self_mul_dualBasis (b : Module.Basis ι R A) (x : A) :
    ∑ i : ι, τ (b i * x) • hτ.dualBasis b i = x := by
  simp_rw [hτ.apply_mul_comm (b _) x]
  exact hτ.sum_apply_mul_dualBasis b x

/-- Primal coordinate expansion $x = \sum_i \tau(x b_i^\vee) b_i$. -/
theorem sum_apply_dualBasis_mul (b : Module.Basis ι R A) (x : A) :
    ∑ i : ι, τ (x * hτ.dualBasis b i) • b i = x := by
  simpa only [hτ.apply_mul_dualBasis] using b.sum_repr x

/-- Primal coordinate expansion $x = \sum_i \tau(b_i^\vee x) b_i$. -/
theorem sum_apply_dualBasis_mul' (b : Module.Basis ι R A) (x : A) :
    ∑ i : ι, τ (hτ.dualBasis b i * x) • b i = x := by
  simpa only [hτ.apply_dualBasis_mul] using b.sum_repr x

/-- **Change of symmetrizing trace on dual bases**: for two symmetrizing traces $\tau$ and $\tau'$,
$b_i^{\vee, \tau'} = \sum_j \tau(b_j b_i^{\vee, \tau'}) b_j^{\vee, \tau}$. -/
theorem dualBasis_eq_sum_apply_mul {τ' : A →ₗ[R] R} (hτ' : τ'.IsSymmetrizingTrace)
    (b : Module.Basis ι R A) (i : ι) :
    hτ'.dualBasis b i = ∑ j : ι, τ (b j * hτ'.dualBasis b i) • hτ.dualBasis b j :=
  (hτ.sum_apply_self_mul_dualBasis b (hτ'.dualBasis b i)).symm

/-- **Dual-basis structure-constant multiplication formula (left)**:
$b_i b_j^\vee = \sum_k b.\mathrm{repr}(b_k b_i)(j)\, b_k^\vee$. -/
theorem self_mul_dualBasis_eq_sum (b : Module.Basis ι R A) (i j : ι) :
    b i * hτ.dualBasis b j = ∑ k : ι, b.repr (b k * b i) j • hτ.dualBasis b k := by
  conv_lhs => rw [← hτ.sum_apply_self_mul_dualBasis b (b i * hτ.dualBasis b j)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, hτ.apply_mul_dualBasis]

/-- **Dual-basis structure-constant multiplication formula (right)**:
$b_i^\vee b_j = \sum_k b.\mathrm{repr}(b_j b_k)(i)\, b_k^\vee$. -/
theorem dualBasis_mul_self_eq_sum (b : Module.Basis ι R A) (i j : ι) :
    hτ.dualBasis b i * b j = ∑ k : ι, b.repr (b j * b k) i • hτ.dualBasis b k := by
  conv_lhs => rw [← hτ.sum_apply_mul_dualBasis b (hτ.dualBasis b i * b j)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, hτ.apply_dualBasis_mul]

end DualBasis

section RadonNikodym

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)

private theorem mem_center_toPerfPair_symm (hτ' : ∀ a b : A, τ' (a * b) = τ' (b * a)) :
    let _ := hτ.isPerfPair
    ((LinearMap.mul R A).compr₂ τ).toPerfPair.symm τ' ∈ Subalgebra.center R A := by
  let _ := hτ.isPerfPair
  set c : A := ((LinearMap.mul R A).compr₂ τ).toPerfPair.symm τ'
  have hc : ∀ x : A, τ (c * x) = τ' x := fun x ↦
    LinearMap.congr_fun (((LinearMap.mul R A).compr₂ τ).apply_symm_toPerfPair_self τ') x
  rw [Subalgebra.mem_center_iff]
  intro a
  refine hτ.eq_of_forall_apply_mul_eq_left fun x ↦ ?_
  calc
    τ ((a * c) * x) = τ (a * (c * x)) := by rw [mul_assoc]
    _ = τ ((c * x) * a) := hτ.apply_mul_comm a (c * x)
    _ = τ (c * (x * a)) := by rw [mul_assoc]
    _ = τ' (x * a) := hc (x * a)
    _ = τ' (a * x) := hτ' x a
    _ = τ (c * (a * x)) := (hc (a * x)).symm
    _ = τ ((c * a) * x) := by rw [← mul_assoc]

/-- The **central Radon–Nikodym unit** $u \in Z_R(A)^\times$ relating two symmetrizing traces $\tau$
and $\tau'$ via $\tau'(x) = \tau(u x)$ for all $x \in A$. -/
noncomputable def twistCenterUnit (hτ' : τ'.IsSymmetrizingTrace) : (Subalgebra.center R A)ˣ := by
  let _ := hτ.isPerfPair
  let _ := hτ'.isPerfPair
  let c : A := ((LinearMap.mul R A).compr₂ τ).toPerfPair.symm τ'
  let d : A := ((LinearMap.mul R A).compr₂ τ').toPerfPair.symm τ
  have hc : ∀ x : A, τ (c * x) = τ' x := fun x ↦
    LinearMap.congr_fun (((LinearMap.mul R A).compr₂ τ).apply_symm_toPerfPair_self τ') x
  have hd : ∀ x : A, τ' (d * x) = τ x := fun x ↦
    LinearMap.congr_fun (((LinearMap.mul R A).compr₂ τ').apply_symm_toPerfPair_self τ) x
  have hc_mem : c ∈ Subalgebra.center R A := hτ.mem_center_toPerfPair_symm hτ'.apply_mul_comm
  have hd_mem : d ∈ Subalgebra.center R A := hτ'.mem_center_toPerfPair_symm hτ.apply_mul_comm
  have hcd : c * d = 1 := hτ.eq_of_forall_apply_mul_eq_left fun x ↦ by
    rw [mul_assoc, hc, hd, one_mul]
  have hdc : d * c = 1 := (Subalgebra.mem_center_iff.mp hc_mem d).trans hcd
  exact ⟨⟨c, hc_mem⟩, ⟨d, hd_mem⟩, Subtype.ext hcd, Subtype.ext hdc⟩

theorem coe_twistCenterUnit_def (hτ' : τ'.IsSymmetrizingTrace) :
    let _ := hτ.isPerfPair
    ((hτ.twistCenterUnit hτ' : Subalgebra.center R A) : A) =
      ((LinearMap.mul R A).compr₂ τ).toPerfPair.symm τ' := (rfl)

@[simp, grind =]
theorem apply_twistCenterUnit_mul (hτ' : τ'.IsSymmetrizingTrace) (x : A) :
    τ (((hτ.twistCenterUnit hτ' : Subalgebra.center R A) : A) * x) = τ' x := by
  let _ := hτ.isPerfPair
  exact LinearMap.congr_fun (((LinearMap.mul R A).compr₂ τ).apply_symm_toPerfPair_self τ') x

/-- Uniqueness of `hτ.twistCenterUnit hτ'`. -/
theorem eq_twistCenterUnit (hτ' : τ'.IsSymmetrizingTrace) {u : (Subalgebra.center R A)ˣ}
    (hu : ∀ x : A, τ' x = τ (((u : Subalgebra.center R A) : A) * x)) :
    u = hτ.twistCenterUnit hτ' := by
  apply Units.ext; apply Subtype.ext
  refine hτ.eq_of_forall_apply_mul_eq_left fun x ↦ ?_
  rw [← hu x, hτ.apply_twistCenterUnit_mul]

/-- **Central-unit Radon–Nikodym theorem for symmetrizing traces**: for any two symmetrizing traces
$\tau, \tau' : A \to_R R$ (with no finiteness assumption on $A$), there exists a unique central unit
$u \in Z_R(A)^\times$ such that $\tau'(x) = \tau(u x)$ for all $x \in A$. -/
theorem existsUnique_mem_center_isUnit_of_isSymmetrizingTrace
    (hτ : τ.IsSymmetrizingTrace) (hτ' : τ'.IsSymmetrizingTrace) :
    ∃! u : (Subalgebra.center R A)ˣ,
      ∀ x : A, τ' x = τ (((u : Subalgebra.center R A) : A) * x) :=
  ⟨hτ.twistCenterUnit hτ', fun x ↦ (hτ.apply_twistCenterUnit_mul hτ' x).symm,
    fun _ hu ↦ hτ.eq_twistCenterUnit hτ' hu⟩

/-- **Dual basis transformation under the central Radon–Nikodym unit**: for any finite $R$-basis $b$
of $A$, $b_i^{\vee, \tau'} = u^{-1} b_i^{\vee, \tau}$ where
$u = \text{`hτ.twistCenterUnit hτ'`}$. -/
theorem dualBasis_eq_inv_twistCenterUnit_mul {ι : Type w} [Fintype ι]
    (hτ' : τ'.IsSymmetrizingTrace) (b : Module.Basis ι R A) (i : ι) :
    hτ'.dualBasis b i =
      (((hτ.twistCenterUnit hτ')⁻¹ : (Subalgebra.center R A)ˣ) : A) * hτ.dualBasis b i := by
  classical
  refine (congrFun (hτ'.eq_dualBasis_of_apply_mul b
    (D := fun j ↦ (((hτ.twistCenterUnit hτ')⁻¹ : (Subalgebra.center R A)ˣ) : A) *
      hτ.dualBasis b j) fun k j ↦ ?_) i).symm
  set u := hτ.twistCenterUnit hτ'
  have hmul : ((u : Subalgebra.center R A) : A) * (((u⁻¹ : (Subalgebra.center R A)ˣ) : A) *
      hτ.dualBasis b j * b k) = hτ.dualBasis b j * b k := by
    calc
      ((u : Subalgebra.center R A) : A) *
          ((((u⁻¹ : (Subalgebra.center R A)ˣ) : A) * hτ.dualBasis b j) * b k)
        = (((u : Subalgebra.center R A) : A) * ((u⁻¹ : (Subalgebra.center R A)ˣ) : A)) *
            (hτ.dualBasis b j * b k) := by simp only [mul_assoc]
      _ = 1 * (hτ.dualBasis b j * b k) := by
          have h1 : (u : Subalgebra.center R A) * (u⁻¹ : (Subalgebra.center R A)ˣ) = 1 :=
            Units.mul_inv u
          rw [show ((u : Subalgebra.center R A) : A) * ((u⁻¹ : (Subalgebra.center R A)ˣ) : A) =
            (((u : Subalgebra.center R A) * (u⁻¹ : (Subalgebra.center R A)ˣ) :
              Subalgebra.center R A) : A) from rfl, h1, OneMemClass.coe_one]
      _ = hτ.dualBasis b j * b k := one_mul _
  rw [← hτ.apply_twistCenterUnit_mul hτ', hmul, hτ.apply_dualBasis_mul_self]

end RadonNikodym

/-! ### 3. Scalar extension (`Module.Dual.baseChange`) of a symmetrizing trace -/

section BaseChange

variable {R : Type u} {A : Type v} {ι : Type w} [CommRing R] [Ring A] [Algebra R A]
  {τ : A →ₗ[R] R}

/-- Scalar extension preserves symmetrizing traces when $A$ admits a finite $R$-basis $b$: the
extended functional `Module.Dual.baseChange S τ : S ⊗[R] A →ₗ[S] S` is a symmetrizing trace on
`S ⊗[R] A`. -/
theorem baseChange [Finite ι] (hτ : τ.IsSymmetrizingTrace) (S : Type u') [CommRing S]
    [Algebra R S] (b : Module.Basis ι R A) :
    (Module.Dual.baseChange S τ).IsSymmetrizingTrace := by
  have : Module.Free R A := Module.Free.of_basis b
  have : Module.Finite R A := Module.Finite.of_basis b
  let _ := hτ.isPerfPair
  refine ⟨fun x y ↦ ?_, ?_⟩
  · induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ => rw [add_mul, mul_add, map_add, map_add, hx₁, hx₂]
    | tmul s₁ a₁ =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ => rw [mul_add, add_mul, map_add, map_add, hy₁, hy₂]
      | tmul s₂ a₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, Module.Dual.baseChange_apply_tmul,
          hτ.apply_mul_comm a₁ a₂, mul_comm s₁ s₂]
  · have heq : (LinearMap.mul S (S ⊗[R] A)).compr₂ (Module.Dual.baseChange S τ) =
        ((LinearMap.mul R A).compr₂ τ).baseChangePairing S := by
      refine TensorProduct.AlgebraTensorModule.ext fun s₁ a₁ ↦ ?_
      refine TensorProduct.AlgebraTensorModule.ext fun s₂ a₂ ↦ ?_
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply',
        Algebra.TensorProduct.tmul_mul_tmul, Module.Dual.baseChange_apply_tmul,
        LinearMap.baseChangePairing_tmul_tmul, LinearMap.compr₂_apply, Algebra.smul_def, mul_comm]
    rw [heq]
    infer_instance

/-- The dual basis of `b.baseChange S` with respect to `Module.Dual.baseChange S τ` is given by
`i ↦ 1 ⊗ₜ[R] hτ.dualBasis b i`. -/
@[grind =]
theorem baseChange_dualBasis [Fintype ι] (hτ : τ.IsSymmetrizingTrace) (S : Type u') [CommRing S]
    [Algebra R S] (b : Module.Basis ι R A) (i : ι) :
    (hτ.baseChange S b).dualBasis (b.baseChange S) i = 1 ⊗ₜ[R] hτ.dualBasis b i := by
  classical
  refine (congrFun ((hτ.baseChange S b).eq_dualBasis_of_apply_mul (b.baseChange S)
    (D := fun j ↦ (1 : S) ⊗ₜ[R] hτ.dualBasis b j) fun k j ↦ ?_) i).symm
  rw [Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    Module.Dual.baseChange_apply_tmul, hτ.apply_dualBasis_mul_self]
  split_ifs <;> simp

end BaseChange

/-! ### 4. Casimir intertwining, Higman transfer map, and invariance of the Higman ideal -/

section Higman

variable {R : Type u} {A : Type v} {ι : Type w} [CommRing R] [Ring A] [Algebra R A] [Fintype ι]
  {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)

/-- Casimir intertwining identity on tensor products (left-right form):
$\sum_i (b_i a) \otimes b_i^\vee = \sum_i b_i \otimes (a b_i^\vee)$ in $A \otimes_R A$. -/
theorem sum_mul_tmul_dualBasis_eq (b : Module.Basis ι R A) (a : A) :
    (∑ i : ι, (b i * a) ⊗ₜ[R] hτ.dualBasis b i) = ∑ i : ι, b i ⊗ₜ[R] (a * hτ.dualBasis b i) := by
  classical
  have hL : ∀ i : ι, b i * a = ∑ k : ι, b.repr (b i * a) k • b k := fun i ↦ (b.sum_repr _).symm
  have hR : ∀ k : ι, a * hτ.dualBasis b k = ∑ i : ι, b.repr (b i * a) k • hτ.dualBasis b i :=
    fun k ↦ by
      conv_lhs => rw [← hτ.sum_apply_self_mul_dualBasis b (a * hτ.dualBasis b k)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, hτ.apply_mul_dualBasis]
  calc
    (∑ i : ι, (b i * a) ⊗ₜ[R] hτ.dualBasis b i)
      = ∑ i : ι, ∑ k : ι, b.repr (b i * a) k • (b k ⊗ₜ[R] hτ.dualBasis b i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => rw [hL i]
        rw [TensorProduct.sum_tmul]
        exact Finset.sum_congr rfl fun k _ ↦ TensorProduct.smul_tmul' _ _ _
    _ = ∑ k : ι, ∑ i : ι, b k ⊗ₜ[R] (b.repr (b i * a) k • hτ.dualBasis b i) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          (TensorProduct.tmul_smul (b.repr (b i * a) k) (b k) (hτ.dualBasis b i)).symm
    _ = ∑ k : ι, b k ⊗ₜ[R] (a * hτ.dualBasis b k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← TensorProduct.tmul_sum, ← hR k]

/-- Casimir intertwining identity on tensor products (dual-left form):
$\sum_i (a b_i^\vee) \otimes b_i = \sum_i b_i^\vee \otimes (b_i a)$ in $A \otimes_R A$. -/
theorem sum_mul_dualBasis_tmul_eq (b : Module.Basis ι R A) (a : A) :
    (∑ i : ι, (a * hτ.dualBasis b i) ⊗ₜ[R] b i) = ∑ i : ι, hτ.dualBasis b i ⊗ₜ[R] (b i * a) := by
  have h := (TensorProduct.comm R A A).congr_arg (hτ.sum_mul_tmul_dualBasis_eq b a)
  simpa only [map_sum, TensorProduct.comm_tmul] using h.symm

/-- Casimir intertwining identity on tensor products (inner form):
$\sum_i (b_i^\vee a) \otimes b_i = \sum_i b_i^\vee \otimes (a b_i)$ in $A \otimes_R A$. -/
theorem sum_dualBasis_mul_tmul_eq (b : Module.Basis ι R A) (a : A) :
    (∑ i : ι, (hτ.dualBasis b i * a) ⊗ₜ[R] b i) = ∑ i : ι, hτ.dualBasis b i ⊗ₜ[R] (a * b i) := by
  simpa only [hτ.dualBasis_dualBasis b] using hτ.sum_mul_tmul_dualBasis_eq (hτ.dualBasis b) a

/-- The **Higman linear map** $A \to_R A$ sending $a \mapsto \sum_{i \in \iota} b_i^\vee a b_i$. -/
noncomputable def higmanLinearMap (b : Module.Basis ι R A) : A →ₗ[R] A where
  toFun a := ∑ i : ι, hτ.dualBasis b i * a * b i
  map_add' a₁ a₂ := by simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, RingHom.id_apply, Finset.smul_sum]

theorem higmanLinearMap_def (b : Module.Basis ι R A) (a : A) :
    hτ.higmanLinearMap b a = ∑ i : ι, hτ.dualBasis b i * a * b i := (rfl)

@[simp, grind =]
theorem higmanLinearMap_apply (b : Module.Basis ι R A) (a : A) :
    hτ.higmanLinearMap b a = ∑ i : ι, hτ.dualBasis b i * a * b i := (rfl)

/-- Basis invariance of `higmanLinearMap`: for any two finite $R$-bases $b$ and $b'$ of $A$,
`hτ.higmanLinearMap b = hτ.higmanLinearMap b'`. -/
theorem higmanLinearMap_eq_of_basis {κ : Type w'} [Fintype κ]
    (b : Module.Basis ι R A) (b' : Module.Basis κ R A) (a : A) :
    hτ.higmanLinearMap b a = hτ.higmanLinearMap b' a := by
  calc
    hτ.higmanLinearMap b a
      = ∑ i : ι, (∑ j : κ, τ (hτ.dualBasis b i * b' j) • hτ.dualBasis b' j) * a * b i := by
        rw [higmanLinearMap_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hτ.sum_apply_mul_dualBasis b' (hτ.dualBasis b i)]
    _ = ∑ i : ι, ∑ j : κ, τ (hτ.dualBasis b i * b' j) • (hτ.dualBasis b' j * a * b i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
    _ = ∑ j : κ, hτ.dualBasis b' j * a * (∑ i : ι, τ (hτ.dualBasis b i * b' j) • b i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (Algebra.mul_smul_comm _ _ _).symm
    _ = hτ.higmanLinearMap b' a := by
        rw [higmanLinearMap_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hτ.sum_apply_dualBasis_mul' b (b' j)]

/-- Symmetry of the Higman sum under swapping $b$ and $b^\vee$:
$\sum_i b_i^\vee a b_i = \sum_i b_i a b_i^\vee$. -/
theorem higmanLinearMap_eq_sum_swap (b : Module.Basis ι R A) (a : A) :
    hτ.higmanLinearMap b a = ∑ i : ι, b i * a * hτ.dualBasis b i := by
  rw [hτ.higmanLinearMap_eq_of_basis b (hτ.dualBasis b) a, hτ.higmanLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hτ.dualBasis_dualBasis b]

/-- Every value of `higmanLinearMap` belongs to the center `Subalgebra.center R A`. -/
theorem higmanLinearMap_mem_center (b : Module.Basis ι R A) (a : A) :
    hτ.higmanLinearMap b a ∈ Subalgebra.center R A := by
  rw [Subalgebra.mem_center_iff]
  intro x
  let f : A ⊗[R] A →ₗ[R] A := TensorProduct.lift
    { toFun := fun u ↦ LinearMap.mulLeft R (u * a)
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        change (u₁ + u₂) * a * v = u₁ * a * v + u₂ * a * v
        rw [add_mul, add_mul]
      map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by
        change (r • u) * a * v = r • (u * a * v)
        rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc] }
  have hf : ∀ u v : A, f (u ⊗ₜ[R] v) = u * a * v := fun u v ↦ by
    change (u * a) * v = u * a * v; rfl
  have h := congrArg f (hτ.sum_mul_dualBasis_tmul_eq b x)
  simp only [map_sum, hf, ← mul_assoc] at h
  simpa only [higmanLinearMap_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc] using h

/-- Centrality linearity of `higmanLinearMap` on the left: for $z \in Z_R(A)$ and $a \in A$,
$z \cdot \mathrm{higmanLinearMap}(a) = \mathrm{higmanLinearMap}(z a)$. -/
theorem higmanLinearMap_mul_center (b : Module.Basis ι R A) {z : A}
    (hz : z ∈ Subalgebra.center R A) (a : A) :
    z * hτ.higmanLinearMap b a = hτ.higmanLinearMap b (z * a) := by
  rw [higmanLinearMap_apply, higmanLinearMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    z * (hτ.dualBasis b i * a * b i)
      = (z * hτ.dualBasis b i) * a * b i := by simp only [mul_assoc]
    _ = (hτ.dualBasis b i * z) * a * b i := by
        rw [Subalgebra.mem_center_iff.mp hz (hτ.dualBasis b i)]
    _ = hτ.dualBasis b i * (z * a) * b i := by simp only [mul_assoc]

/-- The **Higman transfer map** $A \to_{Z_R(A)} Z_R(A)$ sending
$a \mapsto \sum_{i \in \iota} b_i^\vee a b_i$, bundled as a $Z_R(A)$-linear map into the center. -/
noncomputable def higmanMap (b : Module.Basis ι R A) :
    A →ₗ[Subalgebra.center R A] Subalgebra.center R A where
  toFun a := ⟨hτ.higmanLinearMap b a, hτ.higmanLinearMap_mem_center b a⟩
  map_add' a₁ a₂ := Subtype.ext (map_add (hτ.higmanLinearMap b) a₁ a₂)
  map_smul' z a := Subtype.ext <|
    (hτ.higmanLinearMap_mul_center b z.property a).symm

theorem higmanMap_def (b : Module.Basis ι R A) (a : A) :
    (hτ.higmanMap b a : A) = hτ.higmanLinearMap b a := (rfl)

@[simp, grind =]
theorem coe_higmanMap_apply (b : Module.Basis ι R A) (a : A) :
    (hτ.higmanMap b a : A) = ∑ i : ι, hτ.dualBasis b i * a * b i := (rfl)

/-- Basis invariance of `higmanMap`. -/
theorem higmanMap_eq_of_basis {κ : Type w'} [Fintype κ]
    (b : Module.Basis ι R A) (b' : Module.Basis κ R A) :
    hτ.higmanMap b = hτ.higmanMap b' := by
  ext a
  exact hτ.higmanLinearMap_eq_of_basis b b' a

/-- The **Higman ideal** $H(A) \subseteq Z_R(A)$, defined as the range of the $Z_R(A)$-linear
Higman transfer map $a \mapsto \sum_i b_i^\vee a b_i$. -/
noncomputable def higmanIdeal (b : Module.Basis ι R A) : Ideal (Subalgebra.center R A) :=
  LinearMap.range (hτ.higmanMap b)

theorem higmanIdeal_def (b : Module.Basis ι R A) :
    hτ.higmanIdeal b = LinearMap.range (hτ.higmanMap b) := (rfl)

@[simp, grind =]
theorem mem_higmanIdeal_iff (b : Module.Basis ι R A) {z : Subalgebra.center R A} :
    z ∈ hτ.higmanIdeal b ↔ ∃ a : A, ∑ i : ι, hτ.dualBasis b i * a * b i = (z : A) := by
  rw [higmanIdeal_def, LinearMap.mem_range]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, congrArg Subtype.val ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩

/-- **Complete basis and trace invariance of the Higman ideal**: for any two finite $R$-bases
$b, b'$ of $A$ and any two symmetrizing traces $\tau, \tau' : A \to_R R$,
`hτ.higmanIdeal b = hτ'.higmanIdeal b'`. -/
theorem higmanIdeal_eq_of_basis_of_trace {κ : Type w'} [Fintype κ]
    {τ' : A →ₗ[R] R} (hτ' : τ'.IsSymmetrizingTrace)
    (b : Module.Basis ι R A) (b' : Module.Basis κ R A) :
    hτ.higmanIdeal b = hτ'.higmanIdeal b' := by
  have hb : hτ'.higmanIdeal b = hτ'.higmanIdeal b' := by
    rw [higmanIdeal_def, higmanIdeal_def, hτ'.higmanMap_eq_of_basis b b']
  rw [← hb]
  set u := hτ.twistCenterUnit hτ'
  ext z
  rw [mem_higmanIdeal_iff, mem_higmanIdeal_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨((u : Subalgebra.center R A) : A) * a, ?_⟩,
    fun ⟨a, ha⟩ ↦ ⟨(((u⁻¹ : (Subalgebra.center R A)ˣ) : A) * a), ?_⟩⟩
  · calc
      ∑ i : ι, hτ'.dualBasis b i * (((u : Subalgebra.center R A) : A) * a) * b i
        = ∑ i : ι, (((u⁻¹ : (Subalgebra.center R A)ˣ) : A) *
            ((u : Subalgebra.center R A) : A)) * (hτ.dualBasis b i * a * b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hτ.dualBasis_eq_inv_twistCenterUnit_mul hτ' b i]
          have hcomm : hτ.dualBasis b i * ((u : Subalgebra.center R A) : A) =
              ((u : Subalgebra.center R A) : A) * hτ.dualBasis b i :=
            Subalgebra.mem_center_iff.mp (u : Subalgebra.center R A).property (hτ.dualBasis b i)
          calc
            (((u⁻¹ : (Subalgebra.center R A)ˣ) : A) * hτ.dualBasis b i) *
                (((u : Subalgebra.center R A) : A) * a) * b i
              = ((u⁻¹ : (Subalgebra.center R A)ˣ) : A) *
                  (hτ.dualBasis b i * ((u : Subalgebra.center R A) : A)) * a * b i := by
                simp only [mul_assoc]
            _ = (((u⁻¹ : (Subalgebra.center R A)ˣ) : A) * ((u : Subalgebra.center R A) : A)) *
                  (hτ.dualBasis b i * a * b i) := by
                rw [hcomm]; simp only [mul_assoc]
      _ = ∑ i : ι, hτ.dualBasis b i * a * b i := by
          have h1 : ((u⁻¹ : (Subalgebra.center R A)ˣ) : Subalgebra.center R A) *
              (u : Subalgebra.center R A) = 1 := Units.inv_mul u
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show ((u⁻¹ : (Subalgebra.center R A)ˣ) : A) * ((u : Subalgebra.center R A) : A) =
            ((((u⁻¹ : (Subalgebra.center R A)ˣ) : Subalgebra.center R A) *
              (u : Subalgebra.center R A) : Subalgebra.center R A) : A) from rfl,
            h1, OneMemClass.coe_one, one_mul]
      _ = (z : A) := ha
  · calc
      ∑ i : ι, hτ.dualBasis b i * (((u⁻¹ : (Subalgebra.center R A)ˣ) : A) * a) * b i
        = ∑ i : ι, hτ'.dualBasis b i * a * b i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hτ.dualBasis_eq_inv_twistCenterUnit_mul hτ' b i]
          have hcomm : hτ.dualBasis b i * ((u⁻¹ : (Subalgebra.center R A)ˣ) : A) =
              ((u⁻¹ : (Subalgebra.center R A)ˣ) : A) * hτ.dualBasis b i :=
            Subalgebra.mem_center_iff.mp
              ((u⁻¹ : (Subalgebra.center R A)ˣ) : Subalgebra.center R A).property (hτ.dualBasis b i)
          calc
            hτ.dualBasis b i * (((u⁻¹ : (Subalgebra.center R A)ˣ) : A) * a) * b i
              = (hτ.dualBasis b i * ((u⁻¹ : (Subalgebra.center R A)ˣ) : A)) * a * b i := by
                simp only [mul_assoc]
            _ = (((u⁻¹ : (Subalgebra.center R A)ˣ) : A) * hτ.dualBasis b i) * a * b i := by
                rw [hcomm]
      _ = (z : A) := ha

end Higman

end IsSymmetrizingTrace

end LinearMap

/-! ### 5. Nontrivial witnesses (`Matrix (Fin 2) (Fin 2) ℚ` and `DualNumber R`) -/

namespace Matrix

/-- Over $\mathbb{Q}$, `Matrix.traceLinearMap (Fin 2) ℚ ℚ` is a symmetrizing trace on
$M_2(\mathbb{Q})$. -/
theorem isSymmetrizingTrace_traceLinearMap_fin_two_rat :
    (Matrix.traceLinearMap (Fin 2) ℚ ℚ).IsSymmetrizingTrace :=
  LinearMap.isSymmetrizingTrace_iff_isSymmetricFrobeniusFunctional.mpr
    (Matrix.isSymmetricFrobeniusFunctional_traceLinearMap (Fin 2))

/-- In $M_2(\mathbb{Q})$ under `Matrix.traceLinearMap`, the dual basis of `Matrix.stdBasis`
transposes indices: $(E_{i, j})^\vee = E_{j, i}$. -/
theorem dualBasis_stdBasis_fin_two_rat (ij : Fin 2 × Fin 2) :
    isSymmetrizingTrace_traceLinearMap_fin_two_rat.dualBasis
        (Matrix.stdBasis ℚ (Fin 2) (Fin 2)) ij =
      Matrix.stdBasis ℚ (Fin 2) (Fin 2) (ij.2, ij.1) := by
  refine (congrFun (isSymmetrizingTrace_traceLinearMap_fin_two_rat.eq_dualBasis_of_apply_mul
    (Matrix.stdBasis ℚ (Fin 2) (Fin 2))
    (D := fun pq : Fin 2 × Fin 2 ↦ Matrix.stdBasis ℚ (Fin 2) (Fin 2) (pq.2, pq.1))
    fun kl pq ↦ ?_) ij).symm
  rw [Matrix.stdBasis_eq_single, Matrix.stdBasis_eq_single, Matrix.traceLinearMap_apply]
  rcases kl with ⟨k, l⟩; rcases pq with ⟨p, q⟩
  fin_cases k <;> fin_cases l <;> fin_cases p <;> fin_cases q <;> simp [Matrix.trace]

/-- On $M_2(\mathbb{Q})$, the Higman ideal is the full center `⊤`. -/
theorem higmanIdeal_fin_two_rat :
    isSymmetrizingTrace_traceLinearMap_fin_two_rat.higmanIdeal
      (Matrix.stdBasis ℚ (Fin 2) (Fin 2)) = ⊤ := by
  let hτ := isSymmetrizingTrace_traceLinearMap_fin_two_rat
  let b := Matrix.stdBasis ℚ (Fin 2) (Fin 2)
  rw [Ideal.eq_top_iff_one, hτ.mem_higmanIdeal_iff]
  refine ⟨Matrix.single 0 0 1, ?_⟩
  calc
    ∑ ij : Fin 2 × Fin 2, hτ.dualBasis b ij * Matrix.single 0 0 1 * b ij
      = ∑ ij : Fin 2 × Fin 2,
          Matrix.single ij.2 ij.1 (1 : ℚ) * Matrix.single 0 0 1 *
            Matrix.single ij.1 ij.2 1 := by
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        rw [dualBasis_stdBasis_fin_two_rat, Matrix.stdBasis_eq_single]
        change _ * Matrix.stdBasis ℚ (Fin 2) (Fin 2) ij = _
        rw [Matrix.stdBasis_eq_single]
    _ = (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
        ext r s
        rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
        fin_cases r <;> fin_cases s <;> simp [Matrix.add_apply]

end Matrix

namespace DualNumber

/-- Over any commutative ring $R$, the $\varepsilon$-coefficient map `TrivSqZeroExt.sndHom R R` is
a symmetrizing trace on `DualNumber R`. -/
theorem isSymmetrizingTrace_sndHom (R : Type u) [CommRing R] :
    (TrivSqZeroExt.sndHom R R : DualNumber R →ₗ[R] R).IsSymmetrizingTrace := by
  let τ : DualNumber R →ₗ[R] R := TrivSqZeroExt.sndHom R R
  let e : DualNumber R ≃ₗ[R] Module.Dual R (DualNumber R) :=
    { toFun := (LinearMap.mul R (DualNumber R)).compr₂ τ
      invFun := fun f ↦ TrivSqZeroExt.inl (f DualNumber.eps) + f 1 • DualNumber.eps
      left_inv := fun x ↦ by ext <;> simp [τ]
      right_inv := fun f ↦ LinearMap.ext fun y ↦ by
        have hy : y = y.fst • (1 : DualNumber R) + y.snd • DualNumber.eps := by ext <;> simp
        calc
          τ ((TrivSqZeroExt.inl (f DualNumber.eps) + f 1 • DualNumber.eps) * y)
            = f DualNumber.eps * y.snd + f 1 * y.fst := by
              simp [τ, add_mul, smul_eq_mul]
          _ = y.fst * f 1 + y.snd * f DualNumber.eps := by ring
          _ = f (y.fst • (1 : DualNumber R) + y.snd • DualNumber.eps) := by
              simp [smul_eq_mul]
          _ = f y := by rw [← hy]
      map_add' := map_add _
      map_smul' := map_smul _ }
  have hcomm : ∀ a b : DualNumber R, τ (a * b) = τ (b * a) := fun a b ↦ by rw [mul_comm]
  have hflip : ((LinearMap.mul R (DualNumber R)).compr₂ τ).flip = e.toLinearMap := by
    ext a b; exact hcomm b a
  exact ⟨hcomm, ⟨e.bijective, hflip ▸ e.bijective⟩⟩

/-- Under `TrivSqZeroExt.sndHom`, the dual basis of `TauCeti.dualNumberBasis R` (`(1, ε)`) is
`(ε, 1)`. -/
@[simp, grind =]
theorem dualBasis_dualNumberBasis (R : Type u) [CommRing R] (j : Fin 2) :
    (isSymmetrizingTrace_sndHom R).dualBasis (TauCeti.dualNumberBasis R) j =
      if j = 0 then DualNumber.eps else 1 := by
  refine (congrFun ((isSymmetrizingTrace_sndHom R).eq_dualBasis_of_apply_mul
    (TauCeti.dualNumberBasis R)
    (D := fun k : Fin 2 ↦ if k = 0 then DualNumber.eps else 1) fun i k ↦ ?_) j).symm
  fin_cases i <;> fin_cases k <;> simp

/-- Over $\mathbb{Q}$, `DualNumber ℚ` is nontrivial and the Higman ideal for
`TrivSqZeroExt.sndHom ℚ ℚ` is a proper ideal (`≠ ⊤`, since every element in the Higman ideal has
zero constant term). -/
theorem higmanIdeal_ne_top_rat :
    Nontrivial (DualNumber ℚ) ∧
      (isSymmetrizingTrace_sndHom ℚ).higmanIdeal (TauCeti.dualNumberBasis ℚ) ≠ ⊤ := by
  refine ⟨inferInstance, fun htop ↦ ?_⟩
  have hmem : (1 : Subalgebra.center ℚ (DualNumber ℚ)) ∈
      (isSymmetrizingTrace_sndHom ℚ).higmanIdeal (TauCeti.dualNumberBasis ℚ) := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨a, ha⟩ :=
    (isSymmetrizingTrace_sndHom ℚ).mem_higmanIdeal_iff (TauCeti.dualNumberBasis ℚ) |>.mp hmem
  rw [Fin.sum_univ_two, dualBasis_dualNumberBasis, dualBasis_dualNumberBasis,
    TauCeti.dualNumberBasis_zero, TauCeti.dualNumberBasis_one] at ha
  have hfst := congrArg TrivSqZeroExt.fst ha
  simp at hfst

end DualNumber

end

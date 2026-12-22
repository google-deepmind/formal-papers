module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.InformationTheory.Coding.RankMetric
public import PaperLib.LinearAlgebra.Projectivization.Spread
public import PaperLib.LinearAlgebra.SesquilinearForm.SigmaHermitian

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Symplectic and Hermitian Polar Spaces, Generators, Scalar Extension, and Symplectic Spreads

This module develops the linear-algebraic and geometric theory of canonical symplectic polar spaces
$W(2n - 1, F)$ and Hermitian polar spaces $H(2n - 1, E, \sigma)$ on $F^n \times F^n$ and
$E^n \times E^n$ (building on `Projectivization.Spread`, `Matrix.IsSigmaHermitian`, and
`FiniteField.IsQuadraticInvolution`):

1. **Canonical symplectic and Hermitian polar forms**:
   - `symplecticPolarForm`: the nondegenerate alternating bilinear form
     $\omega((u_1, w_1), (u_2, w_2)) = u_1 \cdot w_2 - w_1 \cdot u_2$ on $F^n \times F^n$
     (matrix $\begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix}$).
   - `hermitianPolarForm σ`: the nondegenerate skew-Hermitian form
     $B_\sigma((u_1, w_1), (u_2, w_2)) = \sigma(u_1) \cdot w_2 - \sigma(w_1) \cdot u_2$ on
     $E^n \times E^n$ (scaled by any $a \in E^\times$ with $\sigma(a) = -a$, this is the
     Hermitian form $\begin{pmatrix} 0 & a I_n \\ -a I_n & 0 \end{pmatrix}$ defining
     $H(2n - 1, E, \sigma)$, with identical totally isotropic subspaces!).
   - Totally isotropic subspaces (`IsSymplecticIsotropic`, `IsHermitianPolarIsotropic`) and
     maximal totally isotropic subspaces / generators (`IsSymplecticGenerator`,
     `IsHermitianPolarGenerator`, dimension $n$).
   - Upper bound on totally isotropic dimension (`finrank_le_of_isSymplecticIsotropic`,
     `finrank_le_of_isHermitianPolarIsotropic`).
2. **Graph-subspace characterizations**:
   - $S_\infty$ is a generator of both $W(2n - 1, F)$ and $H(2n - 1, E, \sigma)$.
   - $S_A$ is a generator of $W(2n - 1, F)$ iff $A$ is symmetric (`A.IsSymm`).
   - $S_A$ is a generator of $H(2n - 1, E, \sigma)$ iff $A$ is $\sigma$-Hermitian
     (`A.IsSigmaHermitian σ`, for $\sigma$ involutive with $\sigma \ne \mathrm{id}$).
3. **Unitary/symplectic transitivity on disjoint generator pairs and Lemma 1 / Lemma 2**:
   - `exists_hermitianPolar_isometry_of_disjoint_generators`: given any two disjoint generators
     $W_0, W_\infty$ of $H(2n - 1, E, \sigma)$, there exists a $B_\sigma$-preserving linear
     equivalence $\varphi : (E^n \times E^n) \simeq_E (E^n \times E^n)$ carrying $W_0 \mapsto S_0$
     and $W_\infty \mapsto S_\infty$.
   - `exists_partialSpreadSet_hermitian_iff_exists_partialSpread_hermitianPolar`:
     there exists a partial spread set in $H_n(E, \sigma)$ of size $N$ iff there exists a partial
     spread in $H(2n - 1, E, \sigma)$ of size $N + 1$ (valid for all $N \ge 0$ and $n \ge 1$).
   - `exists_constantDim_constantDist_hermitianPolar_of_constantRankDistSet`:
     a constant rank-distance $k$ set in $H_n(E, \sigma)$ of size $N$ produces a constant-dimension
     $n$, constant-distance $2k$ subspace code of generators in $H(2n - 1, E, \sigma)$ of size $N$.
4. **Scalar extension from $W(2n - 1, F)$ to $H(2n - 1, E, \sigma)$, symplectic semifield spreads,
   and the Aguglia–Cossidente–Ebert theorem**:
   - Entrywise extension `B.map (algebraMap F E)` embeds $S_n(F)$ into $H_n(E, \sigma)$ preserving
     rank, partial spread sets, and corresponding extended graph subspaces.
   - `exists_symplectic_semifield_spreadSet`: over every finite field $\mathbb{F}_q$ and every
     $n \ge 1$, there exists an $\mathbb{F}_q$-linear symmetric spread set $U \le S_n(\mathbb{F}_q)$
     of size $q^n$ (constructed via the trace symmetric bilinear form on a degree-$n$ field
     extension $L / \mathbb{F}_q$ and multiplication operators $x \mapsto \alpha x$, giving a
     symplectic Desarguesian/semifield spread of $W(2n - 1, q)$ of size $q^n + 1$).
   - **Aguglia–Cossidente–Ebert theorem**
     (`exists_det_sub_map_eq_zero_of_symm_spreadSet_two`,
     `not_isConstantRankDistDiffSet_insert_hermitian_two_of_symm_spreadSet`,
     `isMaximalPartialSpreadWithin_hermitianPolar_two_of_symm_spreadSet`):
     any extension of a spread in $W(3, q)$ (i.e. any symmetric spread set $U \subseteq S_2(F)$ of
     size $q^2$) to a partial spread in $H(3, q^2)$ is maximal!

## Main declarations

* `Projectivization.symplecticPolarForm`, `Projectivization.IsSymplecticIsotropic`,
  `Projectivization.IsSymplecticGenerator`,
  `Projectivization.isSymplecticGenerator_graphSubspace_iff`:
  canonical symplectic polar space $W(2n - 1, F)$ and symmetric-matrix graph characterization.
* `Projectivization.hermitianPolarForm`, `Projectivization.IsHermitianPolarIsotropic`,
  `Projectivization.IsHermitianPolarGenerator`,
  `Projectivization.isHermitianPolarGenerator_graphSubspace_iff`:
  canonical Hermitian polar space $H(2n - 1, E, \sigma)$ and Hermitian-matrix graph
  characterization.
* `Projectivization.exists_hermitianPolar_isometry_of_disjoint_generators`,
  `Projectivization.exists_partialSpreadSet_hermitian_iff_exists_partialSpread_hermitianPolar`,
  `Projectivization.exists_constantDim_constantDist_hermitianPolar_of_constantRankDistSet`:
  disjoint-generator transitivity and the partial-spread / subspace-code correspondences.
* `Projectivization.exists_symplectic_semifield_spreadSet`,
  `Projectivization.exists_det_sub_map_eq_zero_of_symm_spreadSet_two`,
  `Projectivization.isMaximalPartialSpreadWithin_hermitianPolar_two_of_symm_spreadSet`:
  unconditional symplectic semifield spreads and the Aguglia–Cossidente–Ebert maximality theorem.
-/

@[expose] public section

open scoped Matrix

namespace Projectivization

section PolarForms

variable {F E : Type*} [Field F] [Field E] {n : Type*} [Fintype n]

/-- The canonical symplectic bilinear form on $F^n \times F^n$:
$\omega((u_1, w_1), (u_2, w_2)) = u_1 \cdot w_2 - w_1 \cdot u_2$. -/
def symplecticPolarForm (v₁ v₂ : (n → F) × (n → F)) : F :=
  dotProduct v₁.1 v₂.2 - dotProduct v₁.2 v₂.1

/-- Definitional unfolding of `Projectivization.symplecticPolarForm`. -/
@[simp, grind =] lemma symplecticPolarForm_apply (v₁ v₂ : (n → F) × (n → F)) :
    symplecticPolarForm v₁ v₂ = dotProduct v₁.1 v₂.2 - dotProduct v₁.2 v₂.1 := rfl

/-- `symplecticPolarForm` is alternating: $\omega(v, v) = 0$. -/
lemma symplecticPolarForm_self (v : (n → F) × (n → F)) :
    symplecticPolarForm v v = 0 := by
  simp [symplecticPolarForm, dotProduct_comm]

/-- `symplecticPolarForm` is skew-symmetric: $\omega(v_2, v_1) = -\omega(v_1, v_2)$. -/
lemma symplecticPolarForm_swap (v₁ v₂ : (n → F) × (n → F)) :
    symplecticPolarForm v₂ v₁ = -symplecticPolarForm v₁ v₂ := by
  simp only [symplecticPolarForm, dotProduct_comm v₂.1 v₁.2, dotProduct_comm v₂.2 v₁.1]
  ring

/-- A subspace $U \le F^n \times F^n$ is totally isotropic for `symplecticPolarForm` if
$\omega(v_1, v_2) = 0$ for all $v_1, v_2 \in U$. -/
def IsSymplecticIsotropic (U : Submodule F ((n → F) × (n → F))) : Prop :=
  ∀ v₁ ∈ U, ∀ v₂ ∈ U, symplecticPolarForm v₁ v₂ = 0

/-- Unfolding characterization of `Projectivization.IsSymplecticIsotropic`. -/
@[simp, grind =] lemma isSymplecticIsotropic_iff {U : Submodule F ((n → F) × (n → F))} :
    IsSymplecticIsotropic U ↔ ∀ v₁ ∈ U, ∀ v₂ ∈ U, symplecticPolarForm v₁ v₂ = 0 := Iff.rfl

/-- A generator of the canonical symplectic polar space $W(2n - 1, F)$ is a totally isotropic
subspace of maximal vectorial dimension $|n|$. -/
def IsSymplecticGenerator (U : Submodule F ((n → F) × (n → F))) : Prop :=
  IsSymplecticIsotropic U ∧ Module.finrank F U = Fintype.card n

/-- Unfolding characterization of `Projectivization.IsSymplecticGenerator`. -/
@[simp, grind =] lemma isSymplecticGenerator_iff {U : Submodule F ((n → F) × (n → F))} :
    IsSymplecticGenerator U ↔ IsSymplecticIsotropic U ∧ Module.finrank F U = Fintype.card n :=
  Iff.rfl

/-- The canonical skew-Hermitian polar form on $E^n \times E^n$ associated with
$\sigma : E \to+* E$:
$B_\sigma((u_1, w_1), (u_2, w_2)) = \sigma(u_1) \cdot w_2 - \sigma(w_1) \cdot u_2$.
Multiplying by any nonzero $a \in E^\times$ with $\sigma(a) = -a$ yields the standard Hermitian
form $\begin{pmatrix} 0 & a I_n \\ -a I_n & 0 \end{pmatrix}$ with the exact same totally isotropic
subspaces. -/
def hermitianPolarForm (σ : E →+* E) (v₁ v₂ : (n → E) × (n → E)) : E :=
  dotProduct (σ ∘ v₁.1) v₂.2 - dotProduct (σ ∘ v₁.2) v₂.1

/-- Definitional unfolding of `Projectivization.hermitianPolarForm`. -/
@[simp, grind =] lemma hermitianPolarForm_apply (σ : E →+* E) (v₁ v₂ : (n → E) × (n → E)) :
    hermitianPolarForm σ v₁ v₂ =
      dotProduct (σ ∘ v₁.1) v₂.2 - dotProduct (σ ∘ v₁.2) v₂.1 := rfl

/-- Skew-Hermitian symmetry: $\sigma(B_\sigma(v_1, v_2)) = -B_\sigma(v_2, v_1)$ when $\sigma$ is
involutive. -/
lemma map_hermitianPolarForm {σ : E →+* E} (hσ : Function.Involutive σ)
    (v₁ v₂ : (n → E) × (n → E)) :
    σ (hermitianPolarForm σ v₁ v₂) = -hermitianPolarForm σ v₂ v₁ := by
  simp only [hermitianPolarForm, dotProduct, map_sub, map_sum, map_mul, Function.comp_apply,
    hσ _]
  rw [neg_sub]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

/-- Scaling $B_\sigma$ by $a \in E$ with $\sigma(a) = -a$ gives a $\sigma$-Hermitian form:
$\sigma(a B_\sigma(v_1, v_2)) = a B_\sigma(v_2, v_1)$. -/
lemma map_mul_hermitianPolarForm {σ : E →+* E} (hσ : Function.Involutive σ)
    {a : E} (ha : σ a = -a) (v₁ v₂ : (n → E) × (n → E)) :
    σ (a * hermitianPolarForm σ v₁ v₂) = a * hermitianPolarForm σ v₂ v₁ := by
  rw [map_mul, ha, map_hermitianPolarForm hσ, neg_mul_neg]

/-- Right-linearity in the second argument for `hermitianPolarForm`. -/
lemma hermitianPolarForm_add_right (σ : E →+* E) (v₁ v₂ v₃ : (n → E) × (n → E)) :
    hermitianPolarForm σ v₁ (v₂ + v₃) =
      hermitianPolarForm σ v₁ v₂ + hermitianPolarForm σ v₁ v₃ := by
  simp only [hermitianPolarForm, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

/-- Right-homogeneity in the second argument for `hermitianPolarForm`. -/
lemma hermitianPolarForm_smul_right (σ : E →+* E) (c : E) (v₁ v₂ : (n → E) × (n → E)) :
    hermitianPolarForm σ v₁ (c • v₂) = c * hermitianPolarForm σ v₁ v₂ := by
  simp only [hermitianPolarForm, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

/-- Left-additivity in the first argument for `hermitianPolarForm`. -/
lemma hermitianPolarForm_add_left (σ : E →+* E) (v₁ v₂ v₃ : (n → E) × (n → E)) :
    hermitianPolarForm σ (v₁ + v₂) v₃ =
      hermitianPolarForm σ v₁ v₃ + hermitianPolarForm σ v₂ v₃ := by
  simp only [hermitianPolarForm, dotProduct, Prod.fst_add, Prod.snd_add, Function.comp_apply,
    Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  ring

/-- Left-$\sigma$-semilinearity in the first argument for `hermitianPolarForm`. -/
lemma hermitianPolarForm_smul_left (σ : E →+* E) (c : E) (v₁ v₂ : (n → E) × (n → E)) :
    hermitianPolarForm σ (c • v₁) v₂ = σ c * hermitianPolarForm σ v₁ v₂ := by
  simp only [hermitianPolarForm, dotProduct, Prod.smul_fst, Prod.smul_snd, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, mul_sub]

/-- A subspace $U \le E^n \times E^n$ is totally isotropic for $H(2n - 1, E, \sigma)$ if
$B_\sigma(v_1, v_2) = 0$ for all $v_1, v_2 \in U$. -/
def IsHermitianPolarIsotropic (σ : E →+* E) (U : Submodule E ((n → E) × (n → E))) : Prop :=
  ∀ v₁ ∈ U, ∀ v₂ ∈ U, hermitianPolarForm σ v₁ v₂ = 0

/-- Unfolding characterization of `Projectivization.IsHermitianPolarIsotropic`. -/
@[simp, grind =] lemma isHermitianPolarIsotropic_iff {σ : E →+* E}
    {U : Submodule E ((n → E) × (n → E))} :
    IsHermitianPolarIsotropic σ U ↔
      ∀ v₁ ∈ U, ∀ v₂ ∈ U, hermitianPolarForm σ v₁ v₂ = 0 := Iff.rfl

/-- A generator of the canonical Hermitian polar space $H(2n - 1, E, \sigma)$ is a totally
isotropic subspace of maximal vectorial dimension $|n|$. -/
def IsHermitianPolarGenerator (σ : E →+* E) (U : Submodule E ((n → E) × (n → E))) : Prop :=
  IsHermitianPolarIsotropic σ U ∧ Module.finrank E U = Fintype.card n

/-- Unfolding characterization of `Projectivization.IsHermitianPolarGenerator`. -/
@[simp, grind =] lemma isHermitianPolarGenerator_iff {σ : E →+* E}
    {U : Submodule E ((n → E) × (n → E))} :
    IsHermitianPolarGenerator σ U ↔
      IsHermitianPolarIsotropic σ U ∧ Module.finrank E U = Fintype.card n := Iff.rfl

/-- Every totally isotropic subspace of $H(2n - 1, E, \sigma)$ has dimension at most $|n|$. -/
theorem finrank_le_of_isHermitianPolarIsotropic {σ : E →+* E}
    {U : Submodule E ((n → E) × (n → E))} (hU : IsHermitianPolarIsotropic σ U) :
    Module.finrank E U ≤ Fintype.card n := by
  -- The linear map `v ↦ (u ↦ B_σ(u, v))` from `E^n × E^n` to `Dual E U` has `U ≤ ker` and
  -- image dimension `≤ dim U`, while the polar map `Φ : (E^n × E^n) →ₗ[E] Dual`? Simpler:
  -- Choose a basis `(b_i)` of `U` and define `T : (E^n × E^n) →ₗ[E] (Fin d → E)` by
  -- `(T v) i = B_σ(b_i, v)`. By isotropy `U ≤ ker T`, while rank preservation under `σ` gives
  -- `rank T = d`.
  classical
  set d := Module.finrank E U
  let b : Module.Basis (Fin d) E U :=
    (Module.finBasis E U).reindex (Fintype.equivFinOfCardEq (by simp [d]))
  let T : ((n → E) × (n → E)) →ₗ[E] (Fin d → E) :=
    { toFun := fun v i ↦ hermitianPolarForm σ (b i).val v
      map_add' := fun v w ↦ by ext i; exact hermitianPolarForm_add_right σ _ v w
      map_smul' := fun c v ↦ by ext i; exact hermitianPolarForm_smul_right σ c _ v }
  have hU_le : U ≤ LinearMap.ker T := by
    intro v hv
    rw [LinearMap.mem_ker]
    ext i
    exact hU (b i).val (b i).property v hv
  let M : Matrix (n ⊕ n) (Fin d) E :=
    Matrix.of fun x i ↦ Sum.elim (b i).val.1 (b i).val.2 x
  have hM_li : LinearIndependent E M.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : (∑ j : Fin d, g j • (b j).val) = 0 := by
      refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
      · have h1 := congr_fun hg (Sum.inl k)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M, Matrix.col,
          Pi.zero_apply] at h1
        rw [Prod.fst_sum, Finset.sum_apply]
        simpa [Pi.smul_apply, smul_eq_mul] using h1
      · have h2 := congr_fun hg (Sum.inr k)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M, Matrix.col,
          Pi.zero_apply] at h2
        rw [Prod.snd_sum, Finset.sum_apply]
        simpa [Pi.smul_apply, smul_eq_mul] using h2
    have hsumU : (∑ j : Fin d, g j • b j) = 0 := by
      apply Subtype.ext
      simpa using hsum
    exact Fintype.linearIndependent_iff.mp b.linearIndependent g hsumU i
  have hM_rank : M.rank = d := by
    rw [← Matrix.finrank_span_range_col, finrank_span_eq_card hM_li, Fintype.card_fin]
  have hMσ_rank : (M.map σ).rank = d := (Matrix.rank_map M σ).trans hM_rank
  -- Express `T` via `(M.map σ)ᵀ` composed with the symplectic twist `(u, w) ↦ (w, -u)`.
  let twist : ((n → E) × (n → E)) ≃ₗ[E] (n ⊕ n → E) :=
    { toFun := fun v ↦ Sum.elim v.2 (-v.1)
      invFun := fun f ↦ (-fun k ↦ f (Sum.inr k), fun k ↦ f (Sum.inl k))
      map_add' := fun u v ↦ by
        ext x; cases x with
        | inl k => simp
        | inr k => simp [add_comm]
      map_smul' := fun c v ↦ by ext x; cases x <;> simp
      left_inv := fun ⟨u, w⟩ ↦ by ext k <;> simp
      right_inv := fun f ↦ by ext x; cases x <;> simp }
  have hT_eq : T = ((M.map σ)ᵀ.mulVecLin).comp twist.toLinearMap := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.transpose_apply, Matrix.map_apply, M, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      twist, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hermitianPolarForm]
    ring
  have hrange : Module.finrank E (LinearMap.range T) = d := by
    rw [hT_eq, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range twist),
      Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, hMσ_rank]
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [hrange] at hrn
  have hdom : Module.finrank E ((n → E) × (n → E)) = 2 * Fintype.card n := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one, two_mul]
  rw [hdom] at hrn
  have hU_ker : d ≤ Module.finrank E (LinearMap.ker T) := Submodule.finrank_mono hU_le
  omega

/-- Every totally isotropic subspace of $W(2n - 1, F)$ has dimension at most $|n|$. -/
theorem finrank_le_of_isSymplecticIsotropic {U : Submodule F ((n → F) × (n → F))}
    (hU : IsSymplecticIsotropic U) : Module.finrank F U ≤ Fintype.card n :=
  finrank_le_of_isHermitianPolarIsotropic (σ := RingHom.id F) hU

end PolarForms

section GraphCharacterizations

variable {F E : Type*} [Field F] [Field E] {n : Type*} [Fintype n]

/-- Evaluating `symplecticPolarForm` on graph vectors $(u, A u)$ and $(v, A v)$. -/
lemma symplecticPolarForm_graphLinearMap (A : Matrix n n F) (u v : n → F) :
    symplecticPolarForm (graphLinearMap A u) (graphLinearMap A v) =
      dotProduct u ((A - Aᵀ).mulVec v) := by
  simp only [symplecticPolarForm, graphLinearMap_apply, Matrix.sub_mulVec, dotProduct_sub,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- $S_\infty$ is a generator of the symplectic polar space $W(2n - 1, F)$. -/
lemma isSymplecticGenerator_inftySubspace :
    IsSymplecticGenerator (inftySubspace F n) := by
  refine ⟨?_, finrank_inftySubspace⟩
  intro v₁ hv₁ v₂ hv₂
  rw [mem_inftySubspace_iff] at hv₁ hv₂
  simp [symplecticPolarForm, hv₁, hv₂]

/-- $S_\infty$ is a generator of the Hermitian polar space $H(2n - 1, E, \sigma)$. -/
lemma isHermitianPolarGenerator_inftySubspace (σ : E →+* E) :
    IsHermitianPolarGenerator σ (inftySubspace E n) := by
  refine ⟨?_, finrank_inftySubspace⟩
  intro v₁ hv₁ v₂ hv₂
  rw [mem_inftySubspace_iff] at hv₁ hv₂
  simp [hermitianPolarForm, hv₁, hv₂]

/-- Evaluating `hermitianPolarForm σ` on graph vectors $(u, A u)$ and $(v, A v)$. -/
lemma hermitianPolarForm_graphLinearMap (σ : E →+* E) (A : Matrix n n E) (u v : n → E) :
    hermitianPolarForm σ (graphLinearMap A u) (graphLinearMap A v) =
      dotProduct (σ ∘ u) ((A - A.sigmaConjTranspose σ).mulVec v) := by
  simp only [hermitianPolarForm, graphLinearMap_apply, Matrix.sub_mulVec, dotProduct_sub]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Function.comp_apply, Matrix.sigmaConjTranspose_apply,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A graph subspace $S_A$ is a generator of $W(2n - 1, F)$ if and only if $A$ is symmetric. -/
theorem isSymplecticGenerator_graphSubspace_iff (A : Matrix n n F) :
    IsSymplecticGenerator (graphSubspace A) ↔ A.IsSymm := by
  classical
  rw [isSymplecticGenerator_iff, and_iff_left (finrank_graphSubspace A)]
  constructor
  · intro hiso
    ext i j
    have h1 := hiso (graphLinearMap A (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩
      (graphLinearMap A (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
    rw [symplecticPolarForm_graphLinearMap, Matrix.mulVec_single_one, single_dotProduct,
      one_mul, Matrix.col_apply, Matrix.sub_apply, Matrix.transpose_apply, sub_eq_zero] at h1
    exact h1.symm
  · intro hsymm v₁ hv₁ v₂ hv₂
    rcases hv₁ with ⟨u₁, rfl⟩
    rcases hv₂ with ⟨u₂, rfl⟩
    rw [symplecticPolarForm_graphLinearMap, hsymm.eq, sub_self, Matrix.zero_mulVec,
      dotProduct_zero]

/-- A graph subspace $S_A$ is a generator of $H(2n - 1, E, \sigma)$ if and only if $A$ is
$\sigma$-Hermitian. -/
theorem isHermitianPolarGenerator_graphSubspace_iff (σ : E →+* E) (A : Matrix n n E) :
    IsHermitianPolarGenerator σ (graphSubspace A) ↔ A.IsSigmaHermitian σ := by
  classical
  rw [isHermitianPolarGenerator_iff, and_iff_left (finrank_graphSubspace A)]
  constructor
  · intro hiso
    ext i j
    have h1 := hiso (graphLinearMap A (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩
      (graphLinearMap A (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
    rw [hermitianPolarForm_graphLinearMap] at h1
    have hcomp : σ ∘ (Pi.single i (1 : E) : n → E) = Pi.single i (1 : E) := by
      ext k; by_cases hk : k = i <;> simp [hk]
    rw [hcomp, Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply,
      Matrix.sub_apply, sub_eq_zero] at h1
    exact h1.symm
  · intro hherm v₁ hv₁ v₂ hv₂
    rcases hv₁ with ⟨u₁, rfl⟩
    rcases hv₂ with ⟨u₂, rfl⟩
    rw [hermitianPolarForm_graphLinearMap, hherm.eq, sub_self, Matrix.zero_mulVec,
      dotProduct_zero]

end GraphCharacterizations

section WittTransitivityAndCorrespondences

variable {E : Type*} [Field E] {n : Type*} [Fintype n]

/-- **Unitary Witt transitivity on disjoint generator pairs**: given any two disjoint generators
$W_0, W_\infty$ of $H(2n - 1, E, \sigma)$ (with $\sigma$ involutive), there exists a
$B_\sigma$-isometry $\varphi : (E^n \times E^n) \simeq_E (E^n \times E^n)$ carrying
$W_0 \mapsto S_0$ and $W_\infty \mapsto S_\infty$. -/
theorem exists_hermitianPolar_isometry_of_disjoint_generators {σ : E →+* E}
    (hσ : Function.Involutive σ) {W₀ Winf : Submodule E ((n → E) × (n → E))}
    (hW₀ : IsHermitianPolarGenerator σ W₀) (hWinf : IsHermitianPolarGenerator σ Winf)
    (hdisj : Disjoint W₀ Winf) :
    ∃ φ : ((n → E) × (n → E)) ≃ₗ[E] ((n → E) × (n → E)),
      (∀ v₁ v₂, hermitianPolarForm σ (φ v₁) (φ v₂) = hermitianPolarForm σ v₁ v₂) ∧
        W₀.map φ.toLinearMap = graphSubspace (0 : Matrix n n E) ∧
        Winf.map φ.toLinearMap = inftySubspace E n := by
  classical
  -- Choose bases `e₀ : n → W₀` and `e₁ : n → Winf`.
  let b₀ : Module.Basis n E W₀ :=
    (Module.finBasis E W₀).reindex (Fintype.equivOfCardEq (by simp [hW₀.2]))
  let b₁ : Module.Basis n E Winf :=
    (Module.finBasis E Winf).reindex (Fintype.equivOfCardEq (by simp [hWinf.2]))
  -- The pairing matrix `G i j := B_σ(b₀ i, b₁ j)` is invertible!
  let G : Matrix n n E := Matrix.of fun i j ↦ hermitianPolarForm σ (b₀ i).val (b₁ j).val
  have hG_inj : Function.Injective G.mulVec := by
    change Function.Injective G.mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    -- Let `w := ∑ j, c j • (b₁ j).1 ∈ Winf`. Then `B_σ(u, w) = 0` for all `u ∈ W₀ ⊔ Winf`.
    let w : (n → E) × (n → E) := ∑ j : n, c j • (b₁ j).val
    have hw_inf : w ∈ Winf :=
        Submodule.sum_mem Winf fun j _ ↦ Submodule.smul_mem Winf _ (b₁ j).property
    have hWsup : W₀ ⊔ Winf = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W₀ Winf
      rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hW₀.2, hWinf.2] at hgrass
      rw [hgrass, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    have hw_ortho : ∀ v : (n → E) × (n → E), hermitianPolarForm σ v w = 0 := by
      intro v
      have hv_sup : v ∈ W₀ ⊔ Winf := hWsup.symm ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hv_sup with ⟨u₀, hu₀, u₁, hu₁, rfl⟩
      rw [hermitianPolarForm_add_left, hWinf.1 u₁ hu₁ w hw_inf, add_zero]
      -- Expand `u₀ = ∑ i, a_i • (b₀ i).1`.
      have hu₀_rep : u₀ = ∑ i : n, b₀.repr ⟨u₀, hu₀⟩ i • (b₀ i).val := by
        have h := congrArg Subtype.val (b₀.sum_repr ⟨u₀, hu₀⟩).symm
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h
      rw [hu₀_rep]
      have hsumL : ∀ (s : Finset n) (f : n → (n → E) × (n → E)),
          hermitianPolarForm σ (∑ i ∈ s, f i) w = ∑ i ∈ s, hermitianPolarForm σ (f i) w := by
        intro s f
        refine Finset.induction_on s (by simp [hermitianPolarForm]) ?_
        intro a s ha ih
        rw [Finset.sum_insert ha, hermitianPolarForm_add_left, ih, Finset.sum_insert ha]
      rw [hsumL]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hermitianPolarForm_smul_left]
      have hsumR : ∀ (s : Finset n) (f : n → (n → E) × (n → E)),
          hermitianPolarForm σ (b₀ i).val (∑ j ∈ s, f j) =
            ∑ j ∈ s, hermitianPolarForm σ (b₀ i).val (f j) := by
        intro s f
        refine Finset.induction_on s (by simp [hermitianPolarForm]) ?_
        intro a s ha ih
        rw [Finset.sum_insert ha, hermitianPolarForm_add_right, ih, Finset.sum_insert ha]
      have hBiw : hermitianPolarForm σ (b₀ i).val w = 0 := by
        dsimp only [w]
        rw [hsumR]
        have hci := congr_fun hc i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, G, Matrix.of_apply,
          Pi.zero_apply] at hci
        convert hci using 2 with j
        rw [hermitianPolarForm_smul_right, mul_comm]
      rw [hBiw, mul_zero]
    -- Nondegeneracy of `hermitianPolarForm σ` forces `w = 0`.
    have hw0 : w = 0 := by
      refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
      · have h := hw_ortho (0, Pi.single k 1)
        have hcomp : σ ∘ (Pi.single k (1 : E) : n → E) = Pi.single k (1 : E) := by
          ext j; by_cases hj : j = k <;> simp [hj]
        have hcomp0 : σ ∘ (0 : n → E) = 0 := by ext j; simp
        simp only [hermitianPolarForm, hcomp, hcomp0, zero_dotProduct, zero_sub, neg_eq_zero,
          single_dotProduct, one_mul] at h
        exact h
      · have h := hw_ortho (Pi.single k 1, 0)
        have hcomp : σ ∘ (Pi.single k (1 : E) : n → E) = Pi.single k (1 : E) := by
          ext j; by_cases hj : j = k <;> simp [hj]
        have hcomp0 : σ ∘ (0 : n → E) = 0 := by ext j; simp
        simp only [hermitianPolarForm, hcomp, hcomp0, zero_dotProduct, sub_zero,
          single_dotProduct, one_mul] at h
        exact h
    -- Linear independence of `b₁` forces `c = 0`.
    have hsum1 : (∑ j : n, c j • b₁ j) = 0 := Subtype.ext (by simpa [w] using hw0)
    ext j
    exact Fintype.linearIndependent_iff.mp b₁.linearIndependent c hsum1 j
  have hG_unit : IsUnit G := Matrix.mulVec_injective_iff_isUnit.mp hG_inj
  -- Adjust the basis of `Winf` by `G⁻¹` so that `B_σ(b₀ i, b₁' j) = δ_{ij}`.
  let Ginv : Matrix n n E := G⁻¹
  have hGGinv : G * Ginv = 1 :=
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG_unit)
  let e₁ : n → (n → E) × (n → E) := fun j ↦ ∑ k : n, Ginv k j • (b₁ k).val
  have he₁_mem : ∀ j : n, e₁ j ∈ Winf := fun j ↦
    Submodule.sum_mem Winf fun k _ ↦ Submodule.smul_mem Winf _ (b₁ k).property
  have hpair : ∀ i j : n, hermitianPolarForm σ (b₀ i).val (e₁ j) = if i = j then 1 else 0 := by
    intro i j
    have hsumR : ∀ (s : Finset n) (f : n → (n → E) × (n → E)),
        hermitianPolarForm σ (b₀ i).val (∑ k ∈ s, f k) =
          ∑ k ∈ s, hermitianPolarForm σ (b₀ i).val (f k) := by
      intro s f
      refine Finset.induction_on s (by simp [hermitianPolarForm]) ?_
      intro a s ha ih
      rw [Finset.sum_insert ha, hermitianPolarForm_add_right, ih, Finset.sum_insert ha]
    dsimp only [e₁]
    rw [hsumR]
    have hmul : (G * Ginv) i j = if i = j then 1 else 0 := by
      rw [hGGinv, Matrix.one_apply]
    rw [← hmul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hermitianPolarForm_smul_right, mul_comm]
    rfl
  -- Define `ψ : ((n → E) × (n → E)) →ₗ[E] ((n → E) × (n → E))` sending
  -- `(u, w) ↦ ∑ i, u i • (b₀ i).1 + ∑ j, w j • e₁ j`, then set `φ = ψ⁻¹`.
  let ψ : ((n → E) × (n → E)) →ₗ[E] ((n → E) × (n → E)) :=
    { toFun := fun v ↦ (∑ i : n, v.1 i • (b₀ i).val) + (∑ j : n, v.2 j • e₁ j)
      map_add' := fun u v ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          smul_add, Finset.smul_sum, mul_smul] }
  have hψ_pres : ∀ v₁ v₂, hermitianPolarForm σ (ψ v₁) (ψ v₂) = hermitianPolarForm σ v₁ v₂ := by
    intro v₁ v₂
    have hsumL : ∀ (s : Finset n) (f : n → (n → E) × (n → E)) (y : (n → E) × (n → E)),
        hermitianPolarForm σ (∑ i ∈ s, f i) y = ∑ i ∈ s, hermitianPolarForm σ (f i) y := by
      intro s f y
      refine Finset.induction_on s (by simp [hermitianPolarForm]) ?_
      intro a s ha ih
      rw [Finset.sum_insert ha, hermitianPolarForm_add_left, ih, Finset.sum_insert ha]
    have hsumR : ∀ (s : Finset n) (x : (n → E) × (n → E)) (f : n → (n → E) × (n → E)),
        hermitianPolarForm σ x (∑ j ∈ s, f j) = ∑ j ∈ s, hermitianPolarForm σ x (f j) := by
      intro s x f
      refine Finset.induction_on s (by simp [hermitianPolarForm]) ?_
      intro a s ha ih
      rw [Finset.sum_insert ha, hermitianPolarForm_add_right, ih, Finset.sum_insert ha]
    dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hermitianPolarForm_add_left, hermitianPolarForm_add_right, hermitianPolarForm_add_right]
    have h00 : hermitianPolarForm σ (∑ i : n, v₁.1 i • (b₀ i).val) (∑ j : n, v₂.1 j • (b₀ j).val) =
        0 := hW₀.1 _ (Submodule.sum_mem W₀ fun i _ ↦ Submodule.smul_mem W₀ _ (b₀ i).property)
      _ (Submodule.sum_mem W₀ fun j _ ↦ Submodule.smul_mem W₀ _ (b₀ j).property)
    have h11 : hermitianPolarForm σ (∑ i : n, v₁.2 i • e₁ i) (∑ j : n, v₂.2 j • e₁ j) = 0 :=
      hWinf.1 _ (Submodule.sum_mem Winf fun i _ ↦ Submodule.smul_mem Winf _ (he₁_mem i))
        _ (Submodule.sum_mem Winf fun j _ ↦ Submodule.smul_mem Winf _ (he₁_mem j))
    have h01 : hermitianPolarForm σ (∑ i : n, v₁.1 i • (b₀ i).val) (∑ j : n, v₂.2 j • e₁ j) =
        dotProduct (σ ∘ v₁.1) v₂.2 := by
      rw [hsumL]
      simp only [dotProduct, Function.comp_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hermitianPolarForm_smul_left, hsumR]
      simp only [hermitianPolarForm_smul_right, hpair, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h10 : hermitianPolarForm σ (∑ i : n, v₁.2 i • e₁ i) (∑ j : n, v₂.1 j • (b₀ j).val) =
        -dotProduct (σ ∘ v₁.2) v₂.1 := by
      rw [hsumL]
      simp only [dotProduct, Function.comp_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hermitianPolarForm_smul_left, hsumR]
      have hpair_rev : ∀ j : n, hermitianPolarForm σ (e₁ i) (b₀ j).val =
          if j = i then -1 else 0 := fun j ↦ by
        have h1 := map_hermitianPolarForm hσ (b₀ j).val (e₁ i)
        rw [hpair j i] at h1
        have h2 : hermitianPolarForm σ (e₁ i) (b₀ j).val = -σ (if j = i then 1 else 0) := by
          have := congrArg Neg.neg h1; simpa using this.symm
        rw [h2]; split_ifs <;> simp
      simp only [hermitianPolarForm_smul_right, hpair_rev, mul_ite, mul_neg, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_neg]
    rw [h00, h11, h01, h10, hermitianPolarForm]
    ring
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hortho : ∀ w, hermitianPolarForm σ w v = 0 := fun w ↦ by
      rw [← hψ_pres w v, hv, hermitianPolarForm]
      simp
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
    · have h := hortho (0, Pi.single k 1)
      have hcomp : σ ∘ (Pi.single k (1 : E) : n → E) = Pi.single k (1 : E) := by
        ext j; by_cases hj : j = k <;> simp [hj]
      have hcomp0 : σ ∘ (0 : n → E) = 0 := by ext j; simp
      simp only [hermitianPolarForm, hcomp, hcomp0, zero_dotProduct, zero_sub, neg_eq_zero,
        single_dotProduct, one_mul] at h
      exact h
    · have h := hortho (Pi.single k 1, 0)
      have hcomp : σ ∘ (Pi.single k (1 : E) : n → E) = Pi.single k (1 : E) := by
        ext j; by_cases hj : j = k <;> simp [hj]
      have hcomp0 : σ ∘ (0 : n → E) = 0 := by ext j; simp
      simp only [hermitianPolarForm, hcomp, hcomp0, zero_dotProduct, sub_zero,
        single_dotProduct, one_mul] at h
      exact h
  have hψ_bij : Function.Bijective ψ := ⟨hψ_inj, LinearMap.injective_iff_surjective.mp hψ_inj⟩
  let eψ : ((n → E) × (n → E)) ≃ₗ[E] ((n → E) × (n → E)) := LinearEquiv.ofBijective ψ hψ_bij
  refine ⟨eψ.symm, fun v₁ v₂ ↦ ?_, ?_, ?_⟩
  · have h := hψ_pres (eψ.symm v₁) (eψ.symm v₂)
    simpa [eψ] using h.symm
  · -- `W₀.map eψ.symm = graphSubspace 0`, equivalently `(graphSubspace 0).map eψ = W₀`.
    have hS0 : (graphSubspace (0 : Matrix n n E)).map eψ.toLinearMap = W₀ := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        rw [SetLike.mem_coe, mem_graphSubspace_iff, Matrix.zero_mulVec] at hv
        change (∑ i : n, v.1 i • (b₀ i).val) + (∑ j : n, v.2 j • e₁ j) ∈ W₀
        rw [hv]
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
        exact Submodule.sum_mem W₀ fun i _ ↦ Submodule.smul_mem W₀ _ (b₀ i).property
      · rw [LinearEquiv.finrank_map_eq, finrank_graphSubspace, hW₀.2]
    rw [← hS0]
    ext x; simp
  · have hSinf : (inftySubspace E n).map eψ.toLinearMap = Winf := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        rw [SetLike.mem_coe, mem_inftySubspace_iff] at hv
        change (∑ i : n, v.1 i • (b₀ i).val) + (∑ j : n, v.2 j • e₁ j) ∈ Winf
        rw [hv]
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
        exact Submodule.sum_mem Winf fun j _ ↦ Submodule.smul_mem Winf _ (he₁_mem j)
      · rw [LinearEquiv.finrank_map_eq, finrank_inftySubspace, hWinf.2]
    rw [← hSinf]
    ext x; simp

/-- **Lemma 1 (partial spread correspondence)**: for any field $E$, involutive $\sigma : E \to+* E$,
nonempty finite index set $n$, and $N \in \mathbb{N}$, there exists a finite partial spread set
$U \subseteq H_n(E, \sigma)$ of size $N$ if and only if there exists a finite partial spread of
generators in $H(2n - 1, E, \sigma)$ of size $N + 1$.
When $E$ is finite, finiteness of $U$ and $D$ is automatic. -/
theorem exists_partialSpreadSet_hermitian_iff_exists_partialSpread_hermitianPolar
    [Nonempty n] {σ : E →+* E} (hσ : Function.Involutive σ) (N : ℕ) :
    (∃ U : Set (Matrix n n E), U.Finite ∧
        (∀ A ∈ U, A.IsSigmaHermitian σ) ∧ RankMetric.IsPartialSpreadSet U ∧ U.ncard = N) ↔
      (∃ D : Set (Submodule E ((n → E) × (n → E))), D.Finite ∧
        (∀ W ∈ D, IsHermitianPolarGenerator σ W) ∧
          IsPartialSpread (Fintype.card n) D ∧ D.ncard = N + 1) := by
  classical
  constructor
  · rintro ⟨U, hUfin, hUherm, hUps, hUcard⟩
    refine ⟨augmentedGraphSpread U, (hUfin.image _).insert _, ?_,
      isPartialSpread_augmentedGraphSpread_iff.mpr hUps.1,
      (ncard_augmentedGraphSpread hUfin).trans (by rw [hUcard])⟩
    rintro W (rfl | ⟨A, hA, rfl⟩)
    · exact isHermitianPolarGenerator_inftySubspace σ
    · exact (isHermitianPolarGenerator_graphSubspace_iff σ A).mpr (hUherm A hA)
  · rintro ⟨D, hDfin, hDgen, hDps, hDcard⟩
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · exact ⟨∅, Set.finite_empty, fun _ h ↦ h.elim, RankMetric.isConstantRankDistSet_empty _,
        Set.ncard_empty _⟩
    · -- `D.ncard = N + 1 ≥ 2`, so `D` contains two distinct (hence disjoint) generators `W₀, Winf`.
      have hD_two : 1 < D.ncard := by omega
      have : Finite D := hDfin.to_subtype
      have hD_nontriv : D.Nontrivial := Set.one_lt_ncard_iff_nontrivial.mp hD_two
      obtain ⟨W₀, hW₀D, Winf, hWinfD, hWne⟩ := hD_nontriv
      have hdisj : Disjoint W₀ Winf := hDps.2 hW₀D hWinfD hWne
      obtain ⟨φ, hφ_pres, hφ0, hφinf⟩ :=
        exists_hermitianPolar_isometry_of_disjoint_generators hσ (hDgen W₀ hW₀D)
          (hDgen Winf hWinfD) hdisj
      let D' : Set (Submodule E ((n → E) × (n → E))) := (Submodule.map φ.toLinearMap) '' D
      have hD'fin : D'.Finite := hDfin.image _
      have hD'ps : IsPartialSpread (Fintype.card n) D' := hDps.map φ
      have hD'card : D'.ncard = N + 1 := (ncard_image_map_linearEquiv φ D).trans hDcard
      have hD'gen : ∀ W ∈ D', IsHermitianPolarGenerator σ W := by
        rintro _ ⟨M, hMD, rfl⟩
        refine ⟨fun v₁ hv₁ v₂ hv₂ ↦ ?_, by rw [LinearEquiv.finrank_map_eq]; exact (hDgen M hMD).2⟩
        rcases hv₁ with ⟨u₁, hu₁, rfl⟩
        rcases hv₂ with ⟨u₂, hu₂, rfl⟩
        change hermitianPolarForm σ (φ u₁) (φ u₂) = 0
        rw [hφ_pres]
        exact (hDgen M hMD).1 u₁ hu₁ u₂ hu₂
      have hSinfD' : inftySubspace E n ∈ D' := hφinf ▸ ⟨Winf, hWinfD, rfl⟩
      have hS0D' : graphSubspace (0 : Matrix n n E) ∈ D' := hφ0 ▸ ⟨W₀, hW₀D, rfl⟩
      let U : Set (Matrix n n E) := {A | graphSubspace A ∈ D'}
      have hD'_eq : D' = augmentedGraphSpread U := by
        ext W
        rw [mem_augmentedGraphSpread_iff]
        constructor
        · intro hWD'
          by_cases hW : W = inftySubspace E n
          · exact Or.inl hW
          · have hdisjInf : Disjoint W (inftySubspace E n) := hD'ps.2 hWD' hSinfD' hW
            obtain ⟨A, rfl⟩ := (eq_graphSubspace_iff_disjoint_inftySubspace W).mp
              ⟨hD'ps.1 W hWD', hdisjInf⟩
            exact Or.inr ⟨A, hWD', rfl⟩
        · rintro (rfl | ⟨A, hA, rfl⟩)
          · exact hSinfD'
          · exact hA
      have hUfin : U.Finite := by
        have hsub : graphSubspace '' U ⊆ D' := by rintro _ ⟨A, hA, rfl⟩; exact hA
        exact (hD'fin.subset hsub).of_finite_image (graphSubspace_injective.injOn)
      have hUdiff : RankMetric.IsConstantRankDistDiffSet (Fintype.card n) U :=
        isPartialSpread_augmentedGraphSpread_iff.mp (hD'_eq ▸ hD'ps)
      have h0U : (0 : Matrix n n E) ∈ U := hS0D'
      have hUps : RankMetric.IsPartialSpreadSet U :=
        (RankMetric.isConstantRankDistSet_iff_diffSet_of_zero_mem h0U).mpr hUdiff
      have hUherm : ∀ A ∈ U, A.IsSigmaHermitian σ := fun A hA ↦
        (isHermitianPolarGenerator_graphSubspace_iff σ A).mp (hD'gen _ hA)
      have hUcard : U.ncard = N := by
        have h1 := ncard_augmentedGraphSpread hUfin
        rw [← hD'_eq, hD'card] at h1
        omega
      exact ⟨U, hUfin, hUherm, hUps, hUcard⟩

/-- **Lemma 2 (subspace-code correspondence)**: if there exists a constant rank-distance $k$ set
$U \subseteq H_n(E, \sigma)$ of size $N$, then there exists a constant-dimension $|n|$,
constant-distance $2k$ subspace code of generators in $H(2n - 1, E, \sigma)$ of size $N$. -/
theorem exists_constantDim_constantDist_hermitianPolar_of_constantRankDistSet
    {σ : E →+* E} {k N : ℕ}
    (h : ∃ U : Set (Matrix n n E),
      (∀ A ∈ U, A.IsSigmaHermitian σ) ∧ RankMetric.IsConstantRankDistSet k U ∧ U.ncard = N) :
    ∃ C : Set (Submodule E ((n → E) × (n → E))),
      (∀ W ∈ C, IsHermitianPolarGenerator σ W) ∧
        SubspaceCode.IsConstantDimCode (Fintype.card n) C ∧
        SubspaceCode.IsConstantDistCode (2 * k) C ∧ C.ncard = N := by
  obtain ⟨U, hUherm, hUcrd, hUcard⟩ := h
  refine ⟨graphCode U, ?_, isConstantDimCode_graphCode U,
    isConstantDistCode_graphCode_of_isConstantRankDistDiffSet hUcrd.1,
    (ncard_graphCode U).trans hUcard⟩
  rintro _ ⟨A, hA, rfl⟩
  exact (isHermitianPolarGenerator_graphSubspace_iff σ A).mpr (hUherm A hA)

end WittTransitivityAndCorrespondences

section SymplecticExtensionAndACE

/-- Entrywise scalar extension along `algebraMap F E` sends symmetric matrices over $F$ to
$\sigma$-Hermitian matrices over $E$ whenever $\sigma$ fixes `algebraMap F E`. -/
lemma isSigmaHermitian_map_of_isSymm {F E n : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E →+* E} (hσfix : ∀ x : F, σ (algebraMap F E x) = algebraMap F E x)
    {B : Matrix n n F} (hB : B.IsSymm) :
    (B.map (algebraMap F E)).IsSigmaHermitian σ := by
  ext i j
  simp only [Matrix.sigmaConjTranspose_apply, Matrix.map_apply, hσfix]
  exact congrArg (algebraMap F E) (congr_fun (congr_fun hB.eq i) j)

/-- **Unconditional existence of symplectic semifield spreads**: over any finite field $F$ and any
$n \ge 1$, there exists an $F$-linear symmetric spread set $U \le M_n(F)$ (i.e. every $A \in U$ is
symmetric, every nonzero $A \in U$ is invertible, and $|U| = |F|^n$).
Constructed via a degree-$n$ field extension $L / F$, the nondegenerate symmetric trace bilinear
form $(x, y) \mapsto \mathrm{Tr}_{L/F}(x y)$, and the multiplication operators $x \mapsto \alpha x$
(which are self-adjoint for the trace form, yielding symmetric matrices in a dual-basis pairing). -/
theorem exists_symplectic_semifield_spreadSet (F : Type*) [Field F] [Fintype F]
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : Submodule F (Matrix (Fin n) (Fin n) F),
      (∀ A ∈ U, A.IsSymm) ∧
        RankMetric.IsPartialSpreadSet (U : Set (Matrix (Fin n) (Fin n) F)) ∧
        (U : Set (Matrix (Fin n) (Fin n) F)).ncard = Fintype.card F ^ n := by
  classical
  obtain ⟨L, _, _, _, hfinL⟩ := exists_finiteField_extension_finrank F hn
  let b : Module.Basis (Fin n) F L :=
    (Module.finBasis F L).reindex (Fintype.equivFinOfCardEq (by simp [hfinL]))
  let Φ : L →ₗ[F] Matrix (Fin n) (Fin n) F :=
    { toFun := fun α ↦ Matrix.of fun i j ↦ Algebra.trace F L (α * b i * b j)
      map_add' := fun α β ↦ by
        ext i j
        simp only [Matrix.of_apply, Matrix.add_apply, add_mul, map_add]
      map_smul' := fun c α ↦ by
        ext i j
        simp only [Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul,
          Algebra.smul_mul_assoc, map_smul] }
  have hsymm : ∀ α : L, (Φ α).IsSymm := fun α ↦ by
    ext i j
    simp only [Matrix.transpose_apply, Φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    congr 1; ring
  have hdet_ne : ∀ α : L, α ≠ 0 → (Φ α).det ≠ 0 := by
    intro α hα
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective (Φ α).mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    let y : L := ∑ j : Fin n, v j • b j
    have hy_basis : ∀ i : Fin n, Algebra.trace F L (α * b i * y) = 0 := fun i ↦ by
      have hi := congr_fun hv i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Φ, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.of_apply, Pi.zero_apply] at hi
      have hlin : Algebra.trace F L (α * b i * y) =
          ∑ j : Fin n, v j * Algebra.trace F L (α * b i * b j) := by
        simp only [y, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
      rw [hlin]
      convert hi using 2 with j
      ring
    have hy_all : ∀ z : L, Algebra.trace F L (z * (α * y)) = 0 := fun z ↦ by
      have hz : z = ∑ i : Fin n, b.repr z i • b i := (b.sum_repr z).symm
      rw [hz, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
      have hcomm : b i * (α * y) = α * b i * y := by ring
      rw [hcomm, hy_basis i, mul_zero]
    have hy0 : y = 0 := by
      by_contra hne
      have hαy : α * y ≠ 0 := mul_ne_zero hα hne
      obtain ⟨w, hw⟩ := FiniteField.trace_surjective (K := F) (L := L) (1 : F)
      have hzero := hy_all (w * (α * y)⁻¹)
      rw [mul_assoc, inv_mul_cancel₀ hαy, mul_one, hw] at hzero
      exact one_ne_zero hzero
    have hv0 : ∀ j : Fin n, v j = 0 := fun j ↦ by
      have hsum : ∑ k : Fin n, v k • b k = 0 := hy0
      exact Fintype.linearIndependent_iff.mp b.linearIndependent v hsum j
    exact funext hv0
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro α hα
    rw [LinearMap.mem_ker] at hα
    by_contra hne
    have hdet := hdet_ne α hne
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    rw [hα, Matrix.det_zero] at hdet
    exact hdet rfl
  refine ⟨LinearMap.range Φ, ?_, ?_, ?_⟩
  · rintro _ ⟨α, rfl⟩; exact hsymm α
  · rw [RankMetric.isPartialSpreadSet_iff_det_ne_zero]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ hne
      have hαβ : α - β ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (congrArg Φ h))
      rw [← map_sub]; exact hdet_ne (α - β) hαβ
    · rintro _ ⟨α, rfl⟩ hne
      have hα : α ≠ 0 := fun h ↦ hne (by simp [h])
      exact hdet_ne α hα
  · change (Set.range Φ).ncard = Fintype.card F ^ n
    rw [Set.ncard_range_of_injective hΦ_inj, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := F) (V := L), hfinL]

/-- Helper: a square matrix over a field has full rank iff its determinant is nonzero. -/
private lemma rank_eq_card_iff_det_ne_zero {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    (M : Matrix n n F) : M.rank = Fintype.card n ↔ M.det ≠ 0 := by
  rw [Matrix.rank_eq_card_iff_mulVec_injective, Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- For a $2 \times 2$ partial spread set $U \subseteq M_2(F)$ of full size $|F|^2$ over a finite
field $F$, every nonzero vector $v \in F^2$ and every $w \in F^2$ satisfy $B v = w$ for a unique
$B \in U$. -/
private lemma exists_mulVec_eq_of_spreadSet_two {F : Type*} [Field F] [Fintype F]
    {U : Set (Matrix (Fin 2) (Fin 2) F)}
    (hdiff : RankMetric.IsConstantRankDistDiffSet 2 U)
    (hcard : U.ncard = Fintype.card F ^ 2)
    {v : Fin 2 → F} (hv : v ≠ 0) (w : Fin 2 → F) :
    ∃ B ∈ U, B.mulVec v = w := by
  classical
  let f : U → (Fin 2 → F) := fun B ↦ B.val.mulVec v
  have hfinU : U.Finite := Set.toFinite U
  have hf_inj : Function.Injective f := by
    intro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ heq
    ext1
    by_contra hne
    have hdet : (B₁ - B₂).det ≠ 0 :=
      (rank_eq_card_iff_det_ne_zero (B₁ - B₂)).mp (by simpa using hdiff B₁ hB₁ B₂ hB₂ hne)
    have hmul : (B₁ - B₂).mulVec v = 0 := by
      rw [Matrix.sub_mulVec, sub_eq_zero]
      exact heq
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    exact hv (hinj (by rw [hmul, Matrix.mulVec_zero]))
  let _ : Fintype U := hfinU.fintype
  have hcard_eq : Fintype.card U = Fintype.card (Fin 2 → F) := by
    have hU : Fintype.card U = U.ncard := by
      rw [Set.ncard_eq_toFinset_card U hfinU, Set.Finite.card_toFinset]
    rw [hU, hcard, Fintype.card_fun, Fintype.card_fin]
  obtain ⟨⟨B, hBU⟩, hB⟩ :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩ |>.2 w
  exact ⟨B, hBU, hB⟩

/-- For any $2 \times 2$ spread set $U \subseteq M_2(F)$ over a finite field $F$ and any
$A \in M_2(F) \setminus U$, the number of matrices $B \in U$ with $\det(A - B) = 0$ equals
$|F| + 1$. -/
private lemma card_filter_det_sub_eq_zero_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {U : Finset (Matrix (Fin 2) (Fin 2) F)}
    (hdiff : RankMetric.IsConstantRankDistDiffSet 2 (U : Set (Matrix (Fin 2) (Fin 2) F)))
    (hcard : U.card = Fintype.card F ^ 2)
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∉ U) :
    (U.filter fun B ↦ (A - B).det = 0).card = Fintype.card F + 1 := by
  classical
  let q := Fintype.card F
  have hncard : (U : Set (Matrix (Fin 2) (Fin 2) F)).ncard = q ^ 2 := by
    rw [Set.ncard_coe_finset, hcard]
  have hex_uniq : ∀ v : Fin 2 → F, v ≠ 0 → ∃! B ∈ U, B.mulVec v = A.mulVec v := by
    intro v hv
    obtain ⟨B, hBU, hBv⟩ := exists_mulVec_eq_of_spreadSet_two hdiff hncard hv (A.mulVec v)
    refine ⟨B, ⟨hBU, hBv⟩, ?_⟩
    rintro B' ⟨hB'U, hB'v⟩
    by_contra hne
    have hdet : (B' - B).det ≠ 0 :=
      (rank_eq_card_iff_det_ne_zero (B' - B)).mp (by simpa using hdiff B' hB'U B hBU hne)
    have hmul : (B' - B).mulVec v = 0 := by rw [Matrix.sub_mulVec, hB'v, hBv, sub_self]
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    exact hv (hinj (by rw [hmul, Matrix.mulVec_zero]))
  let rep : Option F → (Fin 2 → F)
    | none => ![0, 1]
    | some t => ![1, t]
  have hrep_ne : ∀ x : Option F, rep x ≠ 0 := by
    rintro (_ | t) h
    · exact one_ne_zero (congr_fun h 1)
    · exact one_ne_zero (congr_fun h 0)
  let φ : Option F → Matrix (Fin 2) (Fin 2) F := fun x ↦
    Classical.choose (hex_uniq (rep x) (hrep_ne x))
  have hφ_mem : ∀ x, φ x ∈ U ∧ (φ x).mulVec (rep x) = A.mulVec (rep x) := fun x ↦
    (Classical.choose_spec (hex_uniq (rep x) (hrep_ne x))).1
  have hφ_det : ∀ x, (A - φ x).det = 0 := fun x ↦ by
    by_contra hne
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
    have hmul : (A - φ x).mulVec (rep x) = 0 := by
      rw [Matrix.sub_mulVec, (hφ_mem x).2, sub_self]
    exact hrep_ne x (hinj (by rw [hmul, Matrix.mulVec_zero]))
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    by_contra hne
    have hlin : LinearIndependent F ![rep x, rep y] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 := congr_fun hc 0
      have h1 := congr_fun hc 1
      simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      rcases x with _ | s <;> rcases y with _ | t
      · exact (hne rfl).elim
      · simp only [rep, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, zero_add, mul_one] at h0 h1
        have hc1 : c 1 = 0 := h0
        rw [hc1, zero_mul, add_zero] at h1
        intro i; fin_cases i <;> assumption
      · simp only [rep, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, add_zero, mul_one] at h0 h1
        have hc0 : c 0 = 0 := h0
        rw [hc0, zero_mul, zero_add] at h1
        intro i; fin_cases i <;> assumption
      · simp only [rep, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
        have hst : s ≠ t := fun h ↦ hne (congrArg some h)
        have hc0 : c 0 = -c 1 := eq_neg_of_add_eq_zero_left h0
        rw [hc0, neg_mul] at h1
        have hfact : c 1 * (t - s) = 0 := by linear_combination h1
        have hc1 : c 1 = 0 := (mul_eq_zero.mp hfact).resolve_right (sub_ne_zero.mpr hst.symm)
        rw [hc1, neg_zero] at hc0
        intro i; fin_cases i <;> assumption
    have hker : ∀ v : Fin 2 → F, (A - φ x).mulVec v = 0 := by
      have hspan : Submodule.span F (Set.range ![rep x, rep y]) = ⊤ :=
        hlin.span_eq_top_of_card_eq_finrank (by simp)
      intro v
      have hv : v ∈ Submodule.span F (Set.range ![rep x, rep y]) := hspan.symm ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · change (A - φ x).mulVec (rep x) = 0
          rw [Matrix.sub_mulVec, (hφ_mem x).2, sub_self]
        · change (A - φ x).mulVec (rep y) = 0
          rw [Matrix.sub_mulVec, hxy, (hφ_mem y).2, sub_self]
      · simp
      · intro u₁ u₂ _ _ h₁ h₂; rw [Matrix.mulVec_add, h₁, h₂, add_zero]
      · intro a u _ hu; rw [Matrix.mulVec_smul, hu, smul_zero]
    have hAB : A = φ x := by
      ext i j
      have h := congr_fun (hker (Pi.single j 1)) i
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.sub_apply,
        Pi.zero_apply, sub_eq_zero] at h
      exact h
    exact hA (hAB ▸ (hφ_mem x).1)
  have himg : Finset.univ.image φ = U.filter fun B ↦ (A - B).det = 0 := by
    ext B
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨(hφ_mem x).1, hφ_det x⟩
    · rintro ⟨hBU, hdet⟩
      have hnot_inj : ¬ Function.Injective (A - B).mulVec := fun hinj ↦
        (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
          (Matrix.mulVec_injective_iff_isUnit.mp hinj))) hdet
      obtain ⟨v, hv_ne, hv_ker⟩ : ∃ v : Fin 2 → F, v ≠ 0 ∧ (A - B).mulVec v = 0 := by
        by_contra hall
        push Not at hall
        apply hnot_inj
        intro u₁ u₂ hu
        have hsub : (A - B).mulVec (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub, hu, sub_self]
        by_contra hne
        exact hall (u₁ - u₂) (sub_ne_zero.mpr hne) hsub
      have hBv : B.mulVec v = A.mulVec v :=
        (sub_eq_zero.mp (by rwa [Matrix.sub_mulVec] at hv_ker)).symm
      obtain ⟨x, c, hc, hvx⟩ : ∃ (x : Option F) (c : F), c ≠ 0 ∧ v = c • rep x := by
        by_cases h0 : v 0 = 0
        · refine ⟨none, v 1, fun h1 ↦ hv_ne (funext fun i ↦ by fin_cases i <;> assumption), ?_⟩
          ext i; fin_cases i <;> simp [rep, h0]
        · refine ⟨some ((v 0)⁻¹ * v 1), v 0, h0, ?_⟩
          ext i; fin_cases i <;> simp [rep, mul_inv_cancel_left₀ h0]
      have hBx : B.mulVec (rep x) = A.mulVec (rep x) := by
        have h1 : c • B.mulVec (rep x) = c • A.mulVec (rep x) := by
          rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← hvx, hBv]
        exact smul_right_injective (Fin 2 → F) hc h1
      exact ⟨x, ((Classical.choose_spec (hex_uniq (rep x) (hrep_ne x))).2 B ⟨hBU, hBx⟩).symm⟩
  rw [← himg, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_option]

/-- Polynomial-method key lemma for Aguglia–Cossidente–Ebert: if $U \subseteq M_2(F)$ is a
partial spread set of size $|F|^2$ over a finite field $F$, then
$1 + \sum_{B \in U} \det(A - B)^{|F| - 1} = 0$ in $F$ for EVERY $A \in M_2(F)$. -/
private lemma one_add_sum_det_sub_pow_eq_zero_two {F : Type*} [Field F] [Fintype F]
    {U : Finset (Matrix (Fin 2) (Fin 2) F)}
    (hdiff : RankMetric.IsConstantRankDistDiffSet 2 (U : Set (Matrix (Fin 2) (Fin 2) F)))
    (hcard : U.card = Fintype.card F ^ 2)
    (A : Matrix (Fin 2) (Fin 2) F) :
    (1 : F) + ∑ B ∈ U, (A - B).det ^ (Fintype.card F - 1) = 0 := by
  classical
  have hpow : ∀ x : F, x ^ (Fintype.card F - 1) = if x = 0 then 0 else 1 := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx, zero_pow (Nat.sub_ne_zero_of_lt Fintype.one_lt_card)]
    · simp [hx, FiniteField.pow_card_sub_one_eq_one x hx]
  simp_rw [hpow]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcompl : (U.filter fun B ↦ ¬ (A - B).det = 0).card +
      (U.filter fun B ↦ (A - B).det = 0).card = U.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (s := U) (p := fun B ↦ (A - B).det = 0)
  have hq0 : (Fintype.card F : F) = 0 := by
    obtain ⟨p, hp, n, _, hcardF⟩ := FiniteField.card' F
    let _ : CharP F p := hp
    rw [hcardF, Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow n.pos.ne']
  by_cases hA : A ∈ U
  · have hfilt : U.filter (fun B ↦ (A - B).det = 0) = {A} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hBU, hdet⟩
        by_contra hne
        have hdet_ne : (A - B).det ≠ 0 :=
          (rank_eq_card_iff_det_ne_zero (A - B)).mp
            (by simpa using hdiff A hA B hBU (Ne.symm hne))
        exact hdet_ne hdet
      · rintro rfl; exact ⟨hA, by simp⟩
    have hnz : (U.filter fun B ↦ ¬ (A - B).det = 0).card = Fintype.card F ^ 2 - 1 := by
      rw [hfilt, Finset.card_singleton, hcard] at hcompl; omega
    have hq2_ge : 1 ≤ Fintype.card F ^ 2 := by
      have := Fintype.one_lt_card (α := F); nlinarith
    rw [hnz, Nat.cast_sub hq2_ge, Nat.cast_pow, Nat.cast_one, hq0,
      zero_pow (by norm_num : 2 ≠ 0), zero_sub, add_neg_cancel]
  · have hzero := card_filter_det_sub_eq_zero_two hdiff hcard hA
    have hnz : (U.filter fun B ↦ ¬ (A - B).det = 0).card =
        Fintype.card F ^ 2 - (Fintype.card F + 1) := by
      rw [hzero, hcard] at hcompl; omega
    have hle : Fintype.card F + 1 ≤ Fintype.card F ^ 2 := by
      have := Fintype.one_lt_card (α := F); nlinarith
    rw [hnz, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_add, Nat.cast_one, hq0,
      zero_pow (by norm_num : 2 ≠ 0), zero_add, zero_sub, add_neg_cancel]

/-- A degree-`< q` polynomial identity `1 + ∑_{i ∈ s} (α_i X + β_i)^{q - 1} = 0` over an extension
field $E / F$ that holds at all $q = |F|$ elements of $F$ holds identically at every $y \in E$! -/
private lemma one_add_sum_linear_pow_eq_zero_of_forall_algebraMap
    {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (s : Finset ι) (α β : ι → E)
    (hF : ∀ t : F, (1 : E) + ∑ i ∈ s, (α i * algebraMap F E t + β i) ^ (Fintype.card F - 1) = 0)
    (y : E) :
    (1 : E) + ∑ i ∈ s, (α i * y + β i) ^ (Fintype.card F - 1) = 0 := by
  classical
  let P : Polynomial E :=
    1 + ∑ i ∈ s, (Polynomial.C (α i) * Polynomial.X + Polynomial.C (β i)) ^ (Fintype.card F - 1)
  have hdeg : P.natDegree ≤ Fintype.card F - 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    refine le_trans (Polynomial.natDegree_sum_le s _) (Finset.sup_le fun i _ ↦ ?_)
    calc ((Polynomial.C (α i) * Polynomial.X + Polynomial.C (β i)) ^
            (Fintype.card F - 1)).natDegree
        ≤ (Fintype.card F - 1) *
            (Polynomial.C (α i) * Polynomial.X + Polynomial.C (β i)).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ (Fintype.card F - 1) * 1 := by
          gcongr
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      _ = Fintype.card F - 1 := mul_one _
  have heval : ∀ u : E, Polynomial.eval u P =
      (1 : E) + ∑ i ∈ s, (α i * u + β i) ^ (Fintype.card F - 1) := fun u ↦ by
    simp only [P, Polynomial.eval_add, Polynomial.eval_one]
    congr 1
    refine Finset.induction_on s (by simp) fun a t ha ih ↦ ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]
    simp
  have hP0 : P = 0 := by
    by_contra hne
    have hroots : (Finset.univ.image (algebraMap F E)).val ⊆ P.roots := by
      intro u hu
      rw [Finset.mem_val, Finset.mem_image] at hu
      rcases hu with ⟨t, _, rfl⟩
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, heval, hF t]
    have hcard_le : (Finset.univ.image (algebraMap F E)).card ≤ P.roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hroots)
    have hcard_eq : (Finset.univ.image (algebraMap F E)).card = Fintype.card F := by
      rw [Finset.card_image_of_injective _ (RingHom.injective (algebraMap F E)), Finset.card_univ]
    have hroots_le : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    have hlt : Fintype.card F - 1 < Fintype.card F :=
      Nat.sub_lt Fintype.card_pos Nat.one_pos
    omega
  rw [← heval, hP0, Polynomial.eval_zero]

/-- **Aguglia–Cossidente–Ebert determinant-zero theorem**: let $F$ be a finite field, let $E / F$
be a field extension with an endomorphism $\sigma : E \to E$ whose fixed field is $F$, and let
$U \subseteq S_2(F)$ be a symmetric spread set ($|U| = |F|^2$, $\det(B_1 - B_2) \ne 0$ for
$B_1 \ne B_2 \in U$). Then for EVERY $\sigma$-Hermitian $2 \times 2$ matrix
$A \in H_2(E, \sigma)$, there exists $B \in U$ such that $\det(A - B_E) = 0$. -/
theorem exists_det_sub_map_eq_zero_of_symm_spreadSet_two
    {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {σ : E →+* E} (hfix : ∀ a : E, σ a = a ↔ a ∈ Set.range (algebraMap F E))
    {U : Set (Matrix (Fin 2) (Fin 2) F)}
    (hUsymm : ∀ B ∈ U, B.IsSymm)
    (hUdiff : RankMetric.IsConstantRankDistDiffSet 2 U)
    (hUcard : U.ncard = Fintype.card F ^ 2)
    {A : Matrix (Fin 2) (Fin 2) E} (hA : A.IsSigmaHermitian σ) :
    ∃ B ∈ U, (A - B.map (algebraMap F E)).det = 0 := by
  classical
  let Ufin : Finset (Matrix (Fin 2) (Fin 2) F) := (Set.toFinite U).toFinset
  have hUfin_coe : (Ufin : Set (Matrix (Fin 2) (Fin 2) F)) = U := Set.Finite.coe_toFinset _
  have hUfin_diff :
      RankMetric.IsConstantRankDistDiffSet 2 (Ufin : Set (Matrix (Fin 2) (Fin 2) F)) :=
    hUfin_coe.symm ▸ hUdiff
  have hUfin_card : Ufin.card = Fintype.card F ^ 2 := by
    rw [← Set.ncard_coe_finset, hUfin_coe, hUcard]
  have hA00 : σ (A 0 0) = A 0 0 := by
    have := congr_fun (congr_fun hA 0) 0
    simpa [Matrix.sigmaConjTranspose_apply] using this
  have hA11 : σ (A 1 1) = A 1 1 := by
    have := congr_fun (congr_fun hA 1) 1
    simpa [Matrix.sigmaConjTranspose_apply] using this
  obtain ⟨x, hx⟩ := (hfix (A 0 0)).mp hA00
  obtain ⟨z, hz⟩ := (hfix (A 1 1)).mp hA11
  have hbase : ∀ u v : F,
      (1 : E) + ∑ B ∈ Ufin,
        ((Matrix.of ![![algebraMap F E x, algebraMap F E u],
          ![algebraMap F E v, algebraMap F E z]] -
          B.map (algebraMap F E)).det) ^ (Fintype.card F - 1) = 0 := fun u v ↦ by
    have hF := one_add_sum_det_sub_pow_eq_zero_two hUfin_diff hUfin_card
      (Matrix.of ![![x, u], ![v, z]])
    have hmap := congrArg (algebraMap F E) hF
    rw [map_zero, map_add, map_one, map_sum] at hmap
    refine Eq.trans ?_ hmap
    congr 1
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [map_pow]
    congr 1
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.of_apply, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_mul]
  have hstep1 : ∀ u : F,
      (1 : E) + ∑ B ∈ Ufin,
        ((Matrix.of ![![algebraMap F E x, algebraMap F E u],
          ![A 1 0, algebraMap F E z]] -
          B.map (algebraMap F E)).det) ^ (Fintype.card F - 1) = 0 := fun u ↦ by
    have hlin : ∀ (B : Matrix (Fin 2) (Fin 2) F) (v : E),
        (Matrix.of ![![algebraMap F E x, algebraMap F E u],
          ![v, algebraMap F E z]] - B.map (algebraMap F E)).det =
        (-(algebraMap F E u - algebraMap F E (B 0 1))) * v +
          ((algebraMap F E x - algebraMap F E (B 0 0)) *
            (algebraMap F E z - algebraMap F E (B 1 1)) +
           (algebraMap F E u - algebraMap F E (B 0 1)) * algebraMap F E (B 1 0)) := fun B v ↦ by
      simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.of_apply, Matrix.map_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp_rw [hlin]
    refine one_add_sum_linear_pow_eq_zero_of_forall_algebraMap Ufin
      (fun B ↦ -(algebraMap F E u - algebraMap F E (B 0 1)))
      (fun B ↦ (algebraMap F E x - algebraMap F E (B 0 0)) *
          (algebraMap F E z - algebraMap F E (B 1 1)) +
        (algebraMap F E u - algebraMap F E (B 0 1)) * algebraMap F E (B 1 0))
      (fun v ↦ by simpa only [← hlin] using hbase u v) (A 1 0)
  have hstep2 :
      (1 : E) + ∑ B ∈ Ufin, (A - B.map (algebraMap F E)).det ^ (Fintype.card F - 1) = 0 := by
    have hA_eq : A = Matrix.of ![![algebraMap F E x, A 0 1], ![A 1 0, algebraMap F E z]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hx, hz]
    have hlin : ∀ (B : Matrix (Fin 2) (Fin 2) F) (u : E),
        (Matrix.of ![![algebraMap F E x, u],
          ![A 1 0, algebraMap F E z]] - B.map (algebraMap F E)).det =
        (-(A 1 0 - algebraMap F E (B 1 0))) * u +
          ((algebraMap F E x - algebraMap F E (B 0 0)) *
            (algebraMap F E z - algebraMap F E (B 1 1)) +
           algebraMap F E (B 0 1) * (A 1 0 - algebraMap F E (B 1 0))) := fun B u ↦ by
      simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.of_apply, Matrix.map_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hA_eq]
    simp_rw [hlin]
    exact one_add_sum_linear_pow_eq_zero_of_forall_algebraMap Ufin
      (fun B ↦ -(A 1 0 - algebraMap F E (B 1 0)))
      (fun B ↦ (algebraMap F E x - algebraMap F E (B 0 0)) *
          (algebraMap F E z - algebraMap F E (B 1 1)) +
        algebraMap F E (B 0 1) * (A 1 0 - algebraMap F E (B 1 0)))
      (fun u ↦ by simpa only [← hlin] using hstep1 u) (A 0 1)
  by_contra hall
  push Not at hall
  have hσfix : ∀ t : F, σ (algebraMap F E t) = algebraMap F E t := fun t ↦
    (hfix (algebraMap F E t)).mpr ⟨t, rfl⟩
  have hterm : ∀ B ∈ Ufin,
      (A - B.map (algebraMap F E)).det ^ (Fintype.card F - 1) = 1 := fun B hB ↦ by
    have hBU : B ∈ U := hUfin_coe ▸ hB
    have hHerm : (A - B.map (algebraMap F E)).IsSigmaHermitian σ :=
      hA.sub (isSigmaHermitian_map_of_isSymm hσfix (hUsymm B hBU))
    have hdet_fix : σ (A - B.map (algebraMap F E)).det = (A - B.map (algebraMap F E)).det := by
      rw [RingHom.map_det, ← Matrix.det_transpose]
      exact congrArg Matrix.det hHerm
    obtain ⟨d, hd⟩ := (hfix _).mp hdet_fix
    have hd_ne : d ≠ 0 := fun h ↦ hall B hBU (by rw [← hd, h, map_zero])
    rw [← hd, ← map_pow, FiniteField.pow_card_sub_one_eq_one d hd_ne, map_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hUfin_card, nsmul_eq_mul, mul_one] at hstep2
  have hq0 : (Fintype.card F : E) = 0 := by
    have hF0 : (Fintype.card F : F) = 0 := by
      obtain ⟨p, hp, n, _, hcardF⟩ := FiniteField.card' F
      let _ : CharP F p := hp
      rw [hcardF, Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow n.pos.ne']
    have := congrArg (algebraMap F E) hF0
    simpa only [map_natCast, map_zero] using this
  rw [Nat.cast_pow, hq0, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hstep2
  exact one_ne_zero hstep2

/-- **Aguglia–Cossidente–Ebert theorem (matrix form)**: the scalar extension of any symmetric
spread set $U \subseteq S_2(F)$ ($|U| = |F|^2$) to $H_2(E, \sigma)$ cannot be properly extended
inside $H_2(E, \sigma)$ to a larger partial spread set. -/
theorem not_isConstantRankDistDiffSet_insert_hermitian_two_of_symm_spreadSet
    {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {σ : E →+* E} (hfix : ∀ a : E, σ a = a ↔ a ∈ Set.range (algebraMap F E))
    {U : Set (Matrix (Fin 2) (Fin 2) F)}
    (hUsymm : ∀ B ∈ U, B.IsSymm)
    (hUdiff : RankMetric.IsConstantRankDistDiffSet 2 U)
    (hUcard : U.ncard = Fintype.card F ^ 2)
    {A : Matrix (Fin 2) (Fin 2) E} (hA : A.IsSigmaHermitian σ)
    (hAnot : A ∉ (Matrix.map · (algebraMap F E)) '' U) :
    ¬ RankMetric.IsConstantRankDistDiffSet 2
        (insert A ((Matrix.map · (algebraMap F E)) '' U)) := by
  intro hdiff
  obtain ⟨B, hBU, hdet⟩ :=
    exists_det_sub_map_eq_zero_of_symm_spreadSet_two hfix hUsymm hUdiff hUcard hA
  have hne : A ≠ B.map (algebraMap F E) := fun h ↦ hAnot ⟨B, hBU, h.symm⟩
  have hr : (A - B.map (algebraMap F E)).rank = 2 :=
    hdiff A (Set.mem_insert A _) (B.map (algebraMap F E))
      (Set.mem_insert_of_mem A ⟨B, hBU, rfl⟩) hne
  exact ((rank_eq_card_iff_det_ne_zero _).mp (by simpa using hr)) hdet

/-- **Aguglia–Cossidente–Ebert theorem (polar-space form)**: the extension of any symplectic
spread $D_U$ in $W(3, F)$ (coming from a symmetric spread set $U \subseteq S_2(F)$ of size $|F|^2$)
to a partial spread $D_{U_E}$ in the Hermitian polar space $H(3, E, \sigma)$ is a **maximal
partial spread** of generators of $H(3, E, \sigma)$. -/
theorem isMaximalPartialSpreadWithin_hermitianPolar_two_of_symm_spreadSet
    {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {σ : E →+* E} (hfix : ∀ a : E, σ a = a ↔ a ∈ Set.range (algebraMap F E))
    {U : Set (Matrix (Fin 2) (Fin 2) F)}
    (hUsymm : ∀ B ∈ U, B.IsSymm)
    (hUdiff : RankMetric.IsConstantRankDistDiffSet 2 U)
    (hUcard : U.ncard = Fintype.card F ^ 2) :
    IsMaximalPartialSpreadWithin 2 {W | IsHermitianPolarGenerator σ W}
      (augmentedGraphSpread ((Matrix.map · (algebraMap F E)) '' U)) := by
  have hσfix : ∀ t : F, σ (algebraMap F E t) = algebraMap F E t := fun t ↦
    (hfix (algebraMap F E t)).mpr ⟨t, rfl⟩
  have hUdiffE : RankMetric.IsConstantRankDistDiffSet 2
      ((Matrix.map · (algebraMap F E)) '' U) := by
    rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne
    have hBne : B₁ ≠ B₂ := fun h ↦ hne (congrArg (fun M ↦ M.map (algebraMap F E)) h)
    have hsub : B₁.map (algebraMap F E) - B₂.map (algebraMap F E) =
        (B₁ - B₂).map (algebraMap F E) := by
      ext i j; simp
    rw [hsub, Matrix.rank_map]
    exact hUdiff B₁ hB₁ B₂ hB₂ hBne
  refine ⟨?_, isPartialSpread_augmentedGraphSpread_iff.mpr hUdiffE, ?_⟩
  · rintro W (rfl | ⟨_, ⟨B, hB, rfl⟩, rfl⟩)
    · exact isHermitianPolarGenerator_inftySubspace σ
    · exact (isHermitianPolarGenerator_graphSubspace_iff σ _).mpr
        (isSigmaHermitian_map_of_isSymm hσfix (hUsymm B hB))
  · intro T hTgen hsub hTps
    refine Set.Subset.antisymm (fun W hWT ↦ ?_) hsub
    by_contra hWnot
    have hSinf_mem : inftySubspace E (Fin 2) ∈
        augmentedGraphSpread ((Matrix.map · (algebraMap F E)) '' U) :=
      (mem_augmentedGraphSpread_iff).mpr (Or.inl rfl)
    have hW_ne_inf : W ≠ inftySubspace E (Fin 2) := fun h ↦ hWnot (h ▸ hSinf_mem)
    have hdisj : Disjoint W (inftySubspace E (Fin 2)) :=
      hTps.2 hWT (hsub hSinf_mem) hW_ne_inf
    obtain ⟨A, rfl⟩ := (eq_graphSubspace_iff_disjoint_inftySubspace W).mp
      ⟨(hTgen hWT).2, hdisj⟩
    have hAherm : A.IsSigmaHermitian σ :=
      (isHermitianPolarGenerator_graphSubspace_iff σ A).mp (hTgen hWT)
    have hAnot : A ∉ (Matrix.map · (algebraMap F E)) '' U := fun hA ↦
      hWnot ((mem_augmentedGraphSpread_iff).mpr (Or.inr ⟨A, hA, rfl⟩))
    have hps' : IsPartialSpread 2
        (augmentedGraphSpread (insert A ((Matrix.map · (algebraMap F E)) '' U))) := by
      have heq : augmentedGraphSpread (insert A ((Matrix.map · (algebraMap F E)) '' U)) =
          insert (graphSubspace A)
            (augmentedGraphSpread ((Matrix.map · (algebraMap F E)) '' U)) := by
        ext M
        simp only [mem_augmentedGraphSpread_iff, Set.mem_insert_iff, exists_eq_or_imp]
        tauto
      rw [heq]
      exact hTps.mono (Set.insert_subset hWT hsub)
    exact not_isConstantRankDistDiffSet_insert_hermitian_two_of_symm_spreadSet
      hfix hUsymm hUdiff hUcard hAherm hAnot (isPartialSpread_augmentedGraphSpread_iff.mp hps')

end SymplecticExtensionAndACE

section Witnesses

/-- Concrete non-vacuity and non-tautology witness on $W(3, \mathbb{F}_2)$: the zero graph
subspace $S_0$ is a symplectic generator, while $S_A$ for the non-symmetric matrix
$A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ is NOT a symplectic generator. -/
theorem exists_isSymplecticGenerator_and_not_zmod2 :
    ∃ W₁ W₂ : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)),
      IsSymplecticGenerator W₁ ∧ ¬ IsSymplecticGenerator W₂ := by
  refine ⟨graphSubspace (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)),
    graphSubspace (Matrix.of ![![0, 1], ![0, 0]]), ?_, ?_⟩
  · exact (isSymplecticGenerator_graphSubspace_iff _).mpr Matrix.isSymm_zero
  · rw [isSymplecticGenerator_graphSubspace_iff]
    intro hsymm
    have h := congr_fun (congr_fun hsymm.eq 0) 1
    simp at h

/-- Concrete non-vacuity witness for symplectic semifield spread sets over $\mathbb{F}_2$ in
dimension $n = 2$: there exists a symmetric $\mathbb{F}_2$-linear spread set of size $4$ in
$M_2(\mathbb{F}_2)$. -/
theorem exists_symplectic_semifield_spreadSet_zmod2_two :
    ∃ U : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      (∀ A ∈ U, A.IsSymm) ∧
        RankMetric.IsPartialSpreadSet (U : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) ∧
        (U : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))).ncard = 4 := by
  simpa using exists_symplectic_semifield_spreadSet (ZMod 2) (n := 2) (by omega)

end Witnesses

end Projectivization

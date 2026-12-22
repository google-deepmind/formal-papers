module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import PaperLib.Algebra.Lie.InvertibleDerivation

/-!
# Homogeneous Lie Algebra Dilations and Graded Lie Algebras

This module develops the algebraic theory of positive dilation derivations, one-parameter families
of Lie algebra dilations, homogeneous dimension, and finite-step positively graded real Lie
algebras:

1. **Positive dilation derivations and homogeneous dimension**: a Lie derivation
   $A \in \mathrm{Der}_{\mathbb{R}}(\mathfrak{g})$ is a *positive dilation derivation*
   (`LieAlgebra.IsPositiveDilationDerivation`) if $\mathfrak{g}$ admits a finite eigenbasis
   $\{b_1, \dots, b_n\}$ for $A$ with strictly positive real eigenvalues $\nu_1, \dots, \nu_n > 0$.
   Every such derivation forces $\mathfrak{g}$ to be finite-dimensional, is bijective, and has
   *homogeneous dimension* `LieAlgebra.homDim A = LinearMap.trace ℝ L A.toLinearMap = ∑ i, ν i`,
   which is non-negative and strictly positive whenever $\mathfrak{g}$ is nontrivial.
2. **One-parameter Lie algebra dilations**: for any eigenbasis $(b, \nu)$ of a derivation
   $A \in \mathrm{Der}_{\mathbb{R}}(\mathfrak{g})$ and every $r > 0$, `LieAlgebra.lieDilation`
   constructs the Lie algebra automorphism $D_r \in \mathrm{Aut}_{\mathbb{R}}(\mathfrak{g})$ acting
   on $b_i$ by $r^{\nu_i} b_i$ (corresponding to $\exp(\ln(r) A)$). It acts on every eigenvector of
   $A$ with eigenvalue $c$ by $r^c$, is independent of the choice of eigenbasis, forms a
   one-parameter group ($D_1 = \mathrm{id}$, $D_{rs} = D_r \circ D_s$, $D_{r^{-1}} = D_r^{-1}$),
   and has determinant $\det(D_r) = r^{\sum_i \nu_i} = r^{\mathrm{Tr}(A)}$.
3. **Nilpotency from positive dilations**: by Jacobson's theorem on invertible derivations in
   characteristic zero (`LieAlgebra.isNilpotent_of_bijective_lieDerivation`), every real Lie
   algebra admitting a positive dilation derivation is nilpotent
   (`LieAlgebra.isNilpotent_of_isPositiveDilationDerivation`).
4. **Graded Lie algebras**: an $s$-step *graded real Lie algebra* (`LieAlgebra.IsGradedLieAlgebra`)
   is an internal direct sum decomposition $\mathfrak{g} = \bigoplus_{i=1}^s \mathfrak{g}_i$
   satisfying $[\mathfrak{g}_p, \mathfrak{g}_q] \subseteq \mathfrak{g}_{p+q}$ (with
   $\mathfrak{g}_m = \{0\}$ for $m > s$). Every graded Lie algebra admits a canonical grading
   derivation `IsGradedLieAlgebra.gradingDerivation` acting as $p \cdot \mathrm{id}$ on
   $\mathfrak{g}_p$, is nilpotent of step at most $s$
   (`IsGradedLieAlgebra.lowerCentralSeries_eq_bot`, `IsGradedLieAlgebra.isNilpotent`), and when
   finite-dimensional satisfies `IsPositiveDilationDerivation` with homogeneous dimension
   $\sum_{p=1}^s p \dim_{\mathbb{R}}(\mathfrak{g}_p)$.
5. **Nontrivial positive and negative witnesses**: general abelian Lie algebras and specifically
   $\mathbb{R}^n$ ($s = 1$, homogeneous dimension $n$), the $3$-dimensional Heisenberg Lie algebra
   `TauCeti.heisenberg ℝ` ($s = 2$, strata of dimensions $2$ and $1$, weights $(1, 1, 2)$,
   homogeneous dimension $4$), and the non-nilpotent simple Lie algebra
   $\mathfrak{sl}_2(\mathbb{R})$ admitting neither a positive dilation derivation nor a grading.

## Main declarations

* `LieAlgebra.IsPositiveDilationDerivation`, `LieAlgebra.isPositiveDilationDerivation_def`,
  `LieAlgebra.isPositiveDilationDerivation_iff`,
  `LieAlgebra.IsPositiveDilationDerivation.finiteDimensional`,
  `LieAlgebra.IsPositiveDilationDerivation.bijective`,
  `LieAlgebra.IsPositiveDilationDerivation.of_lieEquiv`, `LieAlgebra.homDim`,
  `LieAlgebra.homDim_def`, `LieAlgebra.trace_eq_sum_weights`, `LieAlgebra.homDim_eq_sum_weights`,
  `LieAlgebra.IsPositiveDilationDerivation.homDim_nonneg`,
  `LieAlgebra.IsPositiveDilationDerivation.homDim_pos`.
* `LieAlgebra.lieDilation`, `LieAlgebra.lieDilation_apply_basis`,
  `LieAlgebra.lieDilation_symm_apply_basis`, `LieAlgebra.lieDilation_apply_of_eigenvector`,
  `LieAlgebra.lieDilation_eq_of_eigenbasis`, `LieAlgebra.lieDilation_one`,
  `LieAlgebra.lieDilation_mul`, `LieAlgebra.lieDilation_mul_apply`, `LieAlgebra.lieDilation_inv`,
  `LieAlgebra.det_lieDilation`, `LieAlgebra.det_lieDilation_eq_rpow_homDim`.
* `LieAlgebra.isNilpotent_of_isPositiveDilationDerivation`.
* `LieAlgebra.IsGradedLieAlgebra`, `LieAlgebra.isGradedLieAlgebra_def`,
  `LieAlgebra.isGradedLieAlgebra_iff`, `LieAlgebra.IsGradedLieAlgebra.lie_mem_of_lt`,
  `LieAlgebra.IsGradedLieAlgebra.lie_eq_zero_of_ge`, `LieAlgebra.IsGradedLieAlgebra.map_lieEquiv`,
  `LieAlgebra.IsGradedLieAlgebra.gradingDerivation`,
  `LieAlgebra.IsGradedLieAlgebra.gradingDerivation_apply_of_mem`,
  `LieAlgebra.IsGradedLieAlgebra.isPositiveDilationDerivation_gradingDerivation`,
  `LieAlgebra.IsGradedLieAlgebra.trace_gradingDerivation`,
  `LieAlgebra.IsGradedLieAlgebra.homDim_gradingDerivation`,
  `LieAlgebra.IsGradedLieAlgebra.exists_isPositiveDilationDerivation`,
  `LieAlgebra.IsGradedLieAlgebra.lowerCentralSeries_eq_bot`,
  `LieAlgebra.IsGradedLieAlgebra.isNilpotent`.
* `LieAlgebra.isGradedLieAlgebra_of_isLieAbelian`, `LieAlgebra.idLieDerivationOfIsLieAbelian`,
  `LieAlgebra.isPositiveDilationDerivation_id_of_isLieAbelian`,
  `LieAlgebra.abelianGrading`, `LieAlgebra.isGradedLieAlgebra_abelian`,
  `LieAlgebra.abelianDilationDerivation`, `LieAlgebra.isPositiveDilationDerivation_abelian`,
  `LieAlgebra.trace_abelianDilationDerivation`, `LieAlgebra.homDim_abelianDilationDerivation`,
  `LieAlgebra.heisenbergGrading`, `LieAlgebra.finrank_heisenbergGrading_zero`,
  `LieAlgebra.finrank_heisenbergGrading_one`, `LieAlgebra.isGradedLieAlgebra_heisenberg`,
  `LieAlgebra.heisenbergDilationDerivation`, `LieAlgebra.isPositiveDilationDerivation_heisenberg`,
  `LieAlgebra.trace_heisenbergDilationDerivation`,
  `LieAlgebra.homDim_heisenbergDilationDerivation`, `LieAlgebra.not_isNilpotent_sl_fin_two_real`,
  `LieAlgebra.not_exists_isPositiveDilationDerivation_sl_fin_two_real`,
  `LieAlgebra.not_exists_isGradedLieAlgebra_sl_fin_two_real`.

## References

* Duván Cardona, Julio Delgado, Michael Ruzhansky, *Boundedness of the dyadic maximal function
  on graded Lie groups*, arXiv:2301.08964 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace LieAlgebra

/-! ### Part 1: Positive Dilation Derivations, Homogeneous Dimension, and Dilations -/

section PositiveDilation

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A real Lie derivation `A` is a *positive dilation derivation* if `L` admits a finite basis of
eigenvectors of `A` with strictly positive real eigenvalues (the dilation weights). -/
def IsPositiveDilationDerivation (A : LieDerivation ℝ L L) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ),
    (∀ i, 0 < ν i) ∧ (∀ i, A (b i) = ν i • b i)

/-- Definitional unfolding of `LieAlgebra.IsPositiveDilationDerivation`. -/
theorem isPositiveDilationDerivation_def (A : LieDerivation ℝ L L) :
    IsPositiveDilationDerivation A =
      (∃ (n : ℕ) (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ),
        (∀ i, 0 < ν i) ∧ (∀ i, A (b i) = ν i • b i)) := by rfl

/-- Characterization of `LieAlgebra.IsPositiveDilationDerivation` in terms of an eigenbasis
with strictly positive eigenvalues. -/
theorem isPositiveDilationDerivation_iff (A : LieDerivation ℝ L L) :
    IsPositiveDilationDerivation A ↔
      ∃ (n : ℕ) (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ),
        (∀ i, 0 < ν i) ∧ (∀ i, A (b i) = ν i • b i) := Iff.rfl

/-- A real Lie algebra admitting a positive dilation derivation is finite-dimensional. -/
theorem IsPositiveDilationDerivation.finiteDimensional {A : LieDerivation ℝ L L}
    (hA : IsPositiveDilationDerivation A) : FiniteDimensional ℝ L := by
  obtain ⟨_, b, _, _, _⟩ := hA
  exact Module.Finite.of_basis b

/-- Every positive dilation derivation is bijective, with explicit inverse scaling each eigenvector
`b i` by `(ν i)⁻¹`. -/
theorem IsPositiveDilationDerivation.bijective {A : LieDerivation ℝ L L}
    (hA : IsPositiveDilationDerivation A) : Function.Bijective A := by
  obtain ⟨n, b, ν, hν, heig⟩ := hA
  let inv : L →ₗ[ℝ] L := b.constr ℝ (fun i ↦ (ν i)⁻¹ • b i)
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun x ↦ ?_, fun x ↦ ?_⟩
  · change (inv.comp A.toLinearMap) x = (LinearMap.id : L →ₗ[ℝ] L) x
    refine LinearMap.congr_fun (b.ext fun i ↦ ?_) x
    simp only [LinearMap.comp_apply, LieDerivation.coeFn_coe, heig, map_smul, LinearMap.id_apply,
      inv, Module.Basis.constr_basis, smul_smul, mul_inv_cancel₀ (hν i).ne', one_smul]
  · change (A.toLinearMap.comp inv) x = (LinearMap.id : L →ₗ[ℝ] L) x
    refine LinearMap.congr_fun (b.ext fun i ↦ ?_) x
    simp only [LinearMap.comp_apply, LieDerivation.coeFn_coe, LinearMap.id_apply, inv,
      Module.Basis.constr_basis, map_smul, heig, smul_smul, inv_mul_cancel₀ (hν i).ne', one_smul]

/-- Transport of `IsPositiveDilationDerivation` along a Lie algebra isomorphism intertwining two
derivations. -/
theorem IsPositiveDilationDerivation.of_lieEquiv {L' : Type*} [LieRing L'] [LieAlgebra ℝ L']
    {A : LieDerivation ℝ L L} (hA : IsPositiveDilationDerivation A) (e : L ≃ₗ⁅ℝ⁆ L')
    {A' : LieDerivation ℝ L' L'} (he : ∀ x, A' (e x) = e (A x)) :
    IsPositiveDilationDerivation A' := by
  obtain ⟨n, b, ν, hν, heig⟩ := hA
  refine ⟨n, b.map e.toLinearEquiv, ν, hν, fun i ↦ ?_⟩
  simp only [Module.Basis.map_apply, LieEquiv.coe_toLinearEquiv, he, heig, map_smul]

/-- The *homogeneous dimension* $Q = \mathrm{Tr}(A)$ associated with a real Lie derivation `A`. -/
noncomputable def homDim (A : LieDerivation ℝ L L) : ℝ :=
  LinearMap.trace ℝ L A.toLinearMap

/-- Definitional unfolding of `LieAlgebra.homDim`. -/
theorem homDim_def (A : LieDerivation ℝ L L) :
    homDim A = LinearMap.trace ℝ L A.toLinearMap := by rfl

private lemma toLinearMap_eq_toLin_diagonal {n : ℕ} (b : Module.Basis (Fin n) ℝ L)
    (c : Fin n → ℝ) (f : L →ₗ[ℝ] L) (hf : ∀ i, f (b i) = c i • b i) :
    f = Matrix.toLin b b (Matrix.diagonal c) := by
  refine b.ext fun i ↦ ?_
  rw [hf i, Matrix.toLin_apply, Module.Basis.repr_self]
  simp only [Matrix.mulVec_diagonal]
  have hvec : ∀ j : Fin n, (c j * Finsupp.single i (1 : ℝ) j) • b j =
      if j = i then c i • b i else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp [hvec]

/-- If a linear endomorphism `f` acts diagonally on a finite basis `b` with eigenvalues `c`, its
trace equals `∑ i, c i`. -/
private lemma trace_eq_sum_of_basis_eigenvectors {n : ℕ} (b : Module.Basis (Fin n) ℝ L)
    (c : Fin n → ℝ) (f : L →ₗ[ℝ] L) (hf : ∀ i, f (b i) = c i • b i) :
    LinearMap.trace ℝ L f = ∑ i, c i := by
  rw [toLinearMap_eq_toLin_diagonal b c f hf, Matrix.trace_toLin_eq, Matrix.trace_diagonal]

/-- The trace of a derivation acting diagonally on a finite basis `b` with weights `ν` equals
`∑ i, ν i`. -/
theorem trace_eq_sum_weights {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ)
    (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i) :
    LinearMap.trace ℝ L A.toLinearMap = ∑ i, ν i :=
  trace_eq_sum_of_basis_eigenvectors b ν A.toLinearMap hA

/-- The homogeneous dimension of a derivation acting diagonally on a finite basis `b` with weights
`ν` equals `∑ i, ν i`. -/
theorem homDim_eq_sum_weights {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ)
    (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i) :
    homDim A = ∑ i, ν i :=
  trace_eq_sum_weights b ν A hA

/-- Every positive dilation derivation has non-negative homogeneous dimension. -/
theorem IsPositiveDilationDerivation.homDim_nonneg {A : LieDerivation ℝ L L}
    (hA : IsPositiveDilationDerivation A) : 0 ≤ homDim A := by
  obtain ⟨_, b, ν, hν, heig⟩ := hA
  rw [homDim_eq_sum_weights b ν A heig]
  exact Finset.sum_nonneg fun i _ ↦ (hν i).le

/-- On a nontrivial real Lie algebra, every positive dilation derivation has strictly positive
homogeneous dimension. -/
theorem IsPositiveDilationDerivation.homDim_pos [Nontrivial L] {A : LieDerivation ℝ L L}
    (hA : IsPositiveDilationDerivation A) : 0 < homDim A := by
  obtain ⟨n, b, ν, hν, heig⟩ := hA
  rw [homDim_eq_sum_weights b ν A heig]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : IsEmpty (Fin n) := ⟨fun i ↦ by
      have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
      rw [hemp] at hi
      exact Finset.notMem_empty i hi⟩
    have hsub : Subsingleton L := b.repr.injective.subsingleton
    exact not_subsingleton L hsub
  exact Finset.sum_pos (fun i _ ↦ hν i) hne

private lemma repr_eq_zero_of_eigenvector_ne {n : ℕ} (b : Module.Basis (Fin n) ℝ L)
    (ν : Fin n → ℝ) (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i)
    {x : L} {c : ℝ} (hx : A x = c • x) {k : Fin n} (hk : ν k ≠ c) :
    b.repr x k = 0 := by
  have hAx : b.repr (A x) k = ν k * b.repr x k := by
    change b.coord k (A x) = ν k * b.repr x k
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, map_sum]
    simp only [map_smul, hA, smul_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      smul_eq_mul, Finsupp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_comm]
  have hcx : b.repr (A x) k = c * b.repr x k := by
    rw [hx, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hdiff : (ν k - c) * b.repr x k = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hk)

private lemma constr_rpow_apply_of_eigenvector {n : ℕ} (b : Module.Basis (Fin n) ℝ L)
    (ν : Fin n → ℝ) (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i)
    (r : ℝ) {x : L} {c : ℝ} (hx : A x = c • x) :
    b.constr ℝ (fun i ↦ r ^ (ν i) • b i) x = r ^ c • x := by
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum]
  have hterm : ∀ k : Fin n,
      b.constr ℝ (fun i ↦ r ^ (ν i) • b i) (b.repr x k • b k) =
        r ^ c • (b.repr x k • b k) := by
    intro k
    rw [map_smul, Module.Basis.constr_basis, smul_smul, smul_smul]
    by_cases hk : ν k = c
    · rw [hk, mul_comm]
    · rw [repr_eq_zero_of_eigenvector_ne b ν A hA hx hk, zero_mul, mul_zero]
  simp_rw [hterm, ← Finset.smul_sum, b.sum_repr]

private lemma constr_rpow_map_lie {n : ℕ} (b : Module.Basis (Fin n) ℝ L)
    (ν : Fin n → ℝ) (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i)
    {r : ℝ} (hr : 0 < r) (x y : L) :
    b.constr ℝ (fun i ↦ r ^ (ν i) • b i) ⁅x, y⁆ =
      ⁅b.constr ℝ (fun i ↦ r ^ (ν i) • b i) x, b.constr ℝ (fun i ↦ r ^ (ν i) • b i) y⁆ := by
  let D : L →ₗ[ℝ] L := b.constr ℝ (fun i ↦ r ^ (ν i) • b i)
  have hbasis : ∀ i j : Fin n, D ⁅b i, b j⁆ = ⁅D (b i), D (b j)⁆ := by
    intro i j
    have heig : A ⁅b i, b j⁆ = (ν i + ν j) • ⁅b i, b j⁆ := by
      rw [A.apply_lie_eq_add, hA i, hA j, lie_smul, smul_lie, ← add_smul, add_comm]
    rw [constr_rpow_apply_of_eigenvector b ν A hA r heig, Real.rpow_add hr]
    simp only [D, Module.Basis.constr_basis, smul_lie, lie_smul, smul_smul, mul_comm]
  change D ⁅x, y⁆ = ⁅D x, D y⁆
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [sum_lie, lie_sum, map_sum, smul_lie, lie_smul, map_smul, hbasis]

/-- The one-parameter *Lie algebra dilation* automorphism $D_r \in \mathrm{Aut}_{\mathbb{R}}(L)$
($r > 0$) associated with a derivation `A` diagonalized on a finite basis `b` with weights `ν`,
sending `b i ↦ r ^ (ν i) • b i`. -/
noncomputable def lieDilation {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ)
    (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i) (r : ℝ) (hr : 0 < r) :
    L ≃ₗ⁅ℝ⁆ L where
  toLinearMap := b.constr ℝ (fun i ↦ r ^ (ν i) • b i)
  invFun := b.constr ℝ (fun i ↦ r⁻¹ ^ (ν i) • b i)
  left_inv x := by
    change (b.constr ℝ (fun i ↦ r⁻¹ ^ (ν i) • b i) ∘ₗ
      b.constr ℝ (fun i ↦ r ^ (ν i) • b i)) x = (LinearMap.id : L →ₗ[ℝ] L) x
    refine LinearMap.congr_fun (b.ext fun i ↦ ?_) x
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis, map_smul, smul_smul,
      LinearMap.id_apply, Real.inv_rpow hr.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne',
      one_smul]
  right_inv x := by
    change (b.constr ℝ (fun i ↦ r ^ (ν i) • b i) ∘ₗ
      b.constr ℝ (fun i ↦ r⁻¹ ^ (ν i) • b i)) x = (LinearMap.id : L →ₗ[ℝ] L) x
    refine LinearMap.congr_fun (b.ext fun i ↦ ?_) x
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis, map_smul, smul_smul,
      LinearMap.id_apply, Real.inv_rpow hr.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hr _).ne',
      one_smul]
  map_lie' {x y} := constr_rpow_map_lie b ν A hA hr x y

/-- Definitional characterization of the underlying linear map of `LieAlgebra.lieDilation`. -/
theorem lieDilation_toLinearMap_def {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ)
    (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i) (r : ℝ) (hr : 0 < r) :
    (lieDilation b ν A hA r hr).toLinearMap = b.constr ℝ (fun i ↦ r ^ (ν i) • b i) := by rfl

@[simp, grind =]
theorem lieDilation_apply_basis {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ)
    (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i) (r : ℝ) (hr : 0 < r)
    (i : Fin n) :
    lieDilation b ν A hA r hr (b i) = r ^ (ν i) • b i :=
  Module.Basis.constr_basis b ℝ (fun j ↦ r ^ (ν j) • b j) i

@[simp, grind =]
theorem lieDilation_symm_apply_basis {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ)
    (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i) (r : ℝ) (hr : 0 < r)
    (i : Fin n) :
    (lieDilation b ν A hA r hr).symm (b i) = r⁻¹ ^ (ν i) • b i :=
  Module.Basis.constr_basis b ℝ (fun j ↦ r⁻¹ ^ (ν j) • b j) i

/-- On any eigenvector `x` of `A` with eigenvalue `c`, the dilation `lieDilation` scales `x` by
`r ^ c`. -/
theorem lieDilation_apply_of_eigenvector {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ)
    (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i) (r : ℝ) (hr : 0 < r)
    {x : L} {c : ℝ} (hx : A x = c • x) :
    lieDilation b ν A hA r hr x = r ^ c • x :=
  constr_rpow_apply_of_eigenvector b ν A hA r hx

/-- The one-parameter dilation `lieDilation` depends only on the derivation `A` and parameter
`r > 0`, not on the choice of eigenbasis. -/
theorem lieDilation_eq_of_eigenbasis {n m : ℕ} (b₁ : Module.Basis (Fin n) ℝ L) (ν₁ : Fin n → ℝ)
    (b₂ : Module.Basis (Fin m) ℝ L) (ν₂ : Fin m → ℝ) (A : LieDerivation ℝ L L)
    (hA₁ : ∀ i, A (b₁ i) = ν₁ i • b₁ i) (hA₂ : ∀ j, A (b₂ j) = ν₂ j • b₂ j)
    (r : ℝ) (hr : 0 < r) :
    lieDilation b₁ ν₁ A hA₁ r hr = lieDilation b₂ ν₂ A hA₂ r hr := by
  ext x
  change (lieDilation b₁ ν₁ A hA₁ r hr).toLinearMap x =
    (lieDilation b₂ ν₂ A hA₂ r hr).toLinearMap x
  refine LinearMap.congr_fun (b₂.ext fun j ↦ ?_) x
  change lieDilation b₁ ν₁ A hA₁ r hr (b₂ j) = lieDilation b₂ ν₂ A hA₂ r hr (b₂ j)
  rw [lieDilation_apply_basis, lieDilation_apply_of_eigenvector b₁ ν₁ A hA₁ r hr (hA₂ j)]

/-- Dilation by `1` is the identity Lie algebra automorphism. -/
@[simp]
theorem lieDilation_one {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ)
    (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i) :
    lieDilation b ν A hA 1 one_pos = LieEquiv.refl := by
  ext x
  change (lieDilation b ν A hA 1 one_pos).toLinearMap x = (LinearMap.id : L →ₗ[ℝ] L) x
  refine LinearMap.congr_fun (b.ext fun i ↦ ?_) x
  change lieDilation b ν A hA 1 one_pos (b i) = b i
  simp

/-- One-parameter group composition law: $D_{r s} = D_r \circ D_s$. -/
theorem lieDilation_mul {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ)
    (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    lieDilation b ν A hA (r * s) (mul_pos hr hs) =
      (lieDilation b ν A hA s hs).trans (lieDilation b ν A hA r hr) := by
  ext x
  change (lieDilation b ν A hA (r * s) (mul_pos hr hs)).toLinearMap x =
    ((lieDilation b ν A hA r hr).toLinearMap.comp
      (lieDilation b ν A hA s hs).toLinearMap) x
  refine LinearMap.congr_fun (b.ext fun i ↦ ?_) x
  change lieDilation b ν A hA (r * s) (mul_pos hr hs) (b i) =
    lieDilation b ν A hA r hr (lieDilation b ν A hA s hs (b i))
  simp [Real.mul_rpow hr.le hs.le, smul_smul, mul_comm]

/-- Pointwise form of the one-parameter composition law: $D_{r s}(x) = D_r(D_s(x))$. -/
theorem lieDilation_mul_apply {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ)
    (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x : L) :
    lieDilation b ν A hA (r * s) (mul_pos hr hs) x =
      lieDilation b ν A hA r hr (lieDilation b ν A hA s hs x) := by
  rw [lieDilation_mul b ν A hA hr hs]; rfl

/-- Dilation by `r⁻¹` is the inverse Lie algebra automorphism of dilation by `r`. -/
@[simp]
theorem lieDilation_inv {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ)
    (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i)
    {r : ℝ} (hr : 0 < r) :
    lieDilation b ν A hA r⁻¹ (inv_pos.mpr hr) = (lieDilation b ν A hA r hr).symm := by
  ext x
  change (lieDilation b ν A hA r⁻¹ (inv_pos.mpr hr)).toLinearMap x =
    (lieDilation b ν A hA r hr).symm.toLinearMap x
  refine LinearMap.congr_fun (b.ext fun i ↦ ?_) x
  change lieDilation b ν A hA r⁻¹ (inv_pos.mpr hr) (b i) =
    (lieDilation b ν A hA r hr).symm (b i)
  simp

/-- The determinant (Jacobian) of the dilation $D_r$ equals $r^{\sum_i \nu_i}$. -/
theorem det_lieDilation {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ)
    (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i)
    (r : ℝ) (hr : 0 < r) :
    LinearMap.det (lieDilation b ν A hA r hr).toLinearMap = r ^ (∑ i, ν i) := by
  have hlin : (lieDilation b ν A hA r hr).toLinearMap =
      Matrix.toLin b b (Matrix.diagonal (fun i ↦ r ^ (ν i))) :=
    toLinearMap_eq_toLin_diagonal b (fun i ↦ r ^ (ν i)) _
      (fun i ↦ lieDilation_apply_basis b ν A hA r hr i)
  rw [hlin, LinearMap.det_toLin, Matrix.det_diagonal, Real.rpow_sum_of_pos hr]

/-- The determinant of the dilation $D_r$ equals $r^Q$, where $Q = \mathrm{Tr}(A)$ is the
homogeneous dimension. -/
theorem det_lieDilation_eq_rpow_homDim {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ)
    (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i)
    (r : ℝ) (hr : 0 < r) :
    LinearMap.det (lieDilation b ν A hA r hr).toLinearMap = r ^ (homDim A) := by
  rw [det_lieDilation b ν A hA r hr, homDim_eq_sum_weights b ν A hA]

/-! ### Part 2: Nilpotency from Positive Dilation Derivations -/

/-- Every real Lie algebra admitting a positive dilation derivation is nilpotent, by Jacobson's
theorem on invertible derivations in characteristic zero. -/
theorem isNilpotent_of_isPositiveDilationDerivation
    (A : LieDerivation ℝ L L) (hA : IsPositiveDilationDerivation A) :
    LieRing.IsNilpotent L := by
  have : FiniteDimensional ℝ L := hA.finiteDimensional
  exact isNilpotent_of_bijective_lieDerivation A hA.bijective

end PositiveDilation

/-! ### Part 3: Graded Lie Algebras -/

section GradedLieAlgebra

open scoped DirectSum

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- An $s$-step *graded real Lie algebra* decomposition $\mathfrak{g} = \mathfrak{g}_1 \oplus
\dots \oplus \mathfrak{g}_s$ (indexed by `Fin s`, with `i : Fin s` representing degree `i.1 + 1`),
requiring internal direct sum decomposition and $[\mathfrak{g}_p, \mathfrak{g}_q] \subseteq
\mathfrak{g}_{p+q}$ (with $\mathfrak{g}_m = \{0\}$ for $m > s$). -/
def IsGradedLieAlgebra (s : ℕ) (𝔤 : Fin s → Submodule ℝ L) : Prop :=
  DirectSum.IsInternal 𝔤 ∧
    ∀ (i j : Fin s), ∀ x ∈ 𝔤 i, ∀ y ∈ 𝔤 j,
      ⁅x, y⁆ ∈ if h : i.val + j.val + 1 < s then 𝔤 ⟨i.val + j.val + 1, h⟩ else ⊥

/-- Definitional unfolding of `LieAlgebra.IsGradedLieAlgebra`. -/
theorem isGradedLieAlgebra_def (s : ℕ) (𝔤 : Fin s → Submodule ℝ L) :
    IsGradedLieAlgebra s 𝔤 =
      (DirectSum.IsInternal 𝔤 ∧
        ∀ (i j : Fin s), ∀ x ∈ 𝔤 i, ∀ y ∈ 𝔤 j,
          ⁅x, y⁆ ∈ if h : i.val + j.val + 1 < s then 𝔤 ⟨i.val + j.val + 1, h⟩ else ⊥) := by rfl

/-- Characterization of `LieAlgebra.IsGradedLieAlgebra` as an internal direct sum with
degree-respecting Lie brackets. -/
theorem isGradedLieAlgebra_iff (s : ℕ) (𝔤 : Fin s → Submodule ℝ L) :
    IsGradedLieAlgebra s 𝔤 ↔
      DirectSum.IsInternal 𝔤 ∧
        ∀ (i j : Fin s), ∀ x ∈ 𝔤 i, ∀ y ∈ 𝔤 j,
          ⁅x, y⁆ ∈ if h : i.val + j.val + 1 < s then 𝔤 ⟨i.val + j.val + 1, h⟩ else ⊥ := Iff.rfl

/-- The underlying internal direct sum decomposition of a graded Lie algebra. -/
theorem IsGradedLieAlgebra.isInternal {s : ℕ} {𝔤 : Fin s → Submodule ℝ L}
    (h𝔤 : IsGradedLieAlgebra s 𝔤) : DirectSum.IsInternal 𝔤 := h𝔤.1

/-- Bracket compatibility in range: for `x ∈ 𝔤 i`, `y ∈ 𝔤 j` with `i.1 + j.1 + 1 < s`,
`⁅x, y⁆ ∈ 𝔤 ⟨i.1 + j.1 + 1, h⟩`. -/
theorem IsGradedLieAlgebra.lie_mem_of_lt {s : ℕ} {𝔤 : Fin s → Submodule ℝ L}
    (h𝔤 : IsGradedLieAlgebra s 𝔤) {i j : Fin s} {x y : L} (hx : x ∈ 𝔤 i) (hy : y ∈ 𝔤 j)
    (h : i.val + j.val + 1 < s) : ⁅x, y⁆ ∈ 𝔤 ⟨i.val + j.val + 1, h⟩ := by
  have hmem := h𝔤.2 i j x hx y hy
  simpa [dite_eq_left h] using hmem

/-- Bracket vanishing above the top degree: for `x ∈ 𝔤 i`, `y ∈ 𝔤 j` with `s ≤ i.1 + j.1 + 1`,
`⁅x, y⁆ = 0`. -/
theorem IsGradedLieAlgebra.lie_eq_zero_of_ge {s : ℕ} {𝔤 : Fin s → Submodule ℝ L}
    (h𝔤 : IsGradedLieAlgebra s 𝔤) {i j : Fin s} {x y : L} (hx : x ∈ 𝔤 i) (hy : y ∈ 𝔤 j)
    (h : s ≤ i.val + j.val + 1) : ⁅x, y⁆ = 0 := by
  have hmem := h𝔤.2 i j x hx y hy
  have hnot : ¬ (i.val + j.val + 1 < s) := not_lt.mpr h
  simpa [dite_eq_right hnot] using hmem

/-- Pushing a Lie algebra grading forward along a Lie algebra isomorphism `e : L ≃ₗ⁅ℝ⁆ L'`. -/
theorem IsGradedLieAlgebra.map_lieEquiv {L' : Type*} [LieRing L'] [LieAlgebra ℝ L']
    {s : ℕ} {𝔤 : Fin s → Submodule ℝ L} (h𝔤 : IsGradedLieAlgebra s 𝔤) (e : L ≃ₗ⁅ℝ⁆ L') :
    IsGradedLieAlgebra s (fun i ↦ (𝔤 i).map e.toLinearMap) := by
  refine ⟨?_, ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨LinearMap.iSupIndep_map e.toLinearMap e.injective h𝔤.1.submodule_iSupIndep, ?_⟩
    rw [← Submodule.map_iSup, h𝔤.1.submodule_iSup_eq_top, Submodule.map_top,
      LinearMap.range_eq_top]
    exact e.surjective
  · intro i j x' hx' y' hy'
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hx'
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hy'
    change ⁅e x, e y⁆ ∈ _
    rw [← e.map_lie x y]
    split_ifs with h
    · exact Submodule.mem_map_of_mem (h𝔤.lie_mem_of_lt hx hy h)
    · rw [h𝔤.lie_eq_zero_of_ge hx hy (not_lt.mp h), map_zero]
      exact Submodule.zero_mem _

private noncomputable def gradingLinearMap {s : ℕ} {𝔤 : Fin s → Submodule ℝ L}
    (h𝔤 : DirectSum.IsInternal 𝔤) : L →ₗ[ℝ] L :=
  (DirectSum.toModule ℝ (Fin s) L (fun i ↦ ((i.val + 1 : ℝ) • (𝔤 i).subtype))).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝔤) h𝔤).symm.toLinearMap

private lemma gradingLinearMap_apply_of_mem {s : ℕ} {𝔤 : Fin s → Submodule ℝ L}
    (h𝔤 : DirectSum.IsInternal 𝔤) {i : Fin s} {x : L} (hx : x ∈ 𝔤 i) :
    gradingLinearMap h𝔤 x = (i.val + 1 : ℝ) • x := by
  have hsymm : (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝔤) h𝔤).symm x =
      DirectSum.lof ℝ (Fin s) (fun j ↦ 𝔤 j) i ⟨x, hx⟩ := by
    apply (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝔤) h𝔤).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of 𝔤 i ⟨x, hx⟩).symm
  simp only [gradingLinearMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm,
    DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.coe_subtype]

/-- The canonical *grading derivation* of an $s$-step graded Lie algebra `𝔤`, acting on the
$p$-th stratum `𝔤 i` (degree $p = i + 1$) as multiplication by `(i.1 + 1 : ℝ)`. -/
noncomputable def IsGradedLieAlgebra.gradingDerivation {s : ℕ} {𝔤 : Fin s → Submodule ℝ L}
    (h𝔤 : IsGradedLieAlgebra s 𝔤) : LieDerivation ℝ L L where
  toLinearMap := gradingLinearMap h𝔤.1
  leibniz' x y := by
    let f := gradingLinearMap h𝔤.1
    have htop : ⨆ i : Fin s, 𝔤 i = ⊤ := h𝔤.1.submodule_iSup_eq_top
    have hx_mem : x ∈ ⨆ i : Fin s, 𝔤 i := htop ▸ Submodule.mem_top
    have hy_mem : y ∈ ⨆ i : Fin s, 𝔤 i := htop ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun x ↦ f ⁅x, y⁆ = ⁅x, f y⁆ - ⁅y, f x⁆) hx_mem
      (fun i x hx ↦ ?_) (by simp) (fun x₁ x₂ h₁ h₂ ↦ by
        simp only [add_lie, lie_add, map_add, h₁, h₂]; abel)
    refine Submodule.iSup_induction _ (motive := fun y ↦ f ⁅x, y⁆ = ⁅x, f y⁆ - ⁅y, f x⁆) hy_mem
      (fun j y hy ↦ ?_) (by simp) (fun y₁ y₂ h₁ h₂ ↦ by
        simp only [lie_add, add_lie, map_add, h₁, h₂]; abel)
    rw [gradingLinearMap_apply_of_mem h𝔤.1 hx, gradingLinearMap_apply_of_mem h𝔤.1 hy,
      lie_smul, lie_smul, ← lie_skew y x, smul_neg, sub_neg_eq_add, ← add_smul]
    by_cases hlt : i.val + j.val + 1 < s
    · rw [gradingLinearMap_apply_of_mem h𝔤.1 (h𝔤.lie_mem_of_lt hx hy hlt)]
      congr 1; push_cast; ring
    · rw [h𝔤.lie_eq_zero_of_ge hx hy (not_lt.mp hlt), map_zero, smul_zero]

/-- On the stratum `𝔤 i`, the canonical grading derivation acts as scalar multiplication by
`(i.1 + 1 : ℝ)`. -/
theorem IsGradedLieAlgebra.gradingDerivation_apply_of_mem {s : ℕ} {𝔤 : Fin s → Submodule ℝ L}
    (h𝔤 : IsGradedLieAlgebra s 𝔤) {i : Fin s} {x : L} (hx : x ∈ 𝔤 i) :
    h𝔤.gradingDerivation x = (i.val + 1 : ℝ) • x :=
  gradingLinearMap_apply_of_mem h𝔤.1 hx

/-- In a finite-dimensional graded real Lie algebra, the canonical grading derivation is a positive
dilation derivation with integer weights `i.1 + 1` on `𝔤 i`. -/
theorem IsGradedLieAlgebra.isPositiveDilationDerivation_gradingDerivation
    [FiniteDimensional ℝ L] {s : ℕ} {𝔤 : Fin s → Submodule ℝ L} (h𝔤 : IsGradedLieAlgebra s 𝔤) :
    IsPositiveDilationDerivation h𝔤.gradingDerivation := by
  let v : ∀ i : Fin s, Module.Basis (Fin (Module.finrank ℝ (𝔤 i))) ℝ (𝔤 i) :=
    fun i ↦ Module.finBasis ℝ (𝔤 i)
  let B := h𝔤.1.collectedBasis v
  let idx := Σ i : Fin s, Fin (Module.finrank ℝ (𝔤 i))
  let e : idx ≃ Fin (Fintype.card idx) := Fintype.equivFin idx
  refine ⟨Fintype.card idx, B.reindex e, fun k ↦ ((e.symm k).1.val + 1 : ℝ),
    fun k ↦ by positivity, fun k ↦ ?_⟩
  rw [Module.Basis.reindex_apply]
  exact h𝔤.gradingDerivation_apply_of_mem (h𝔤.1.collectedBasis_mem v (e.symm k))

/-- In a finite-dimensional graded real Lie algebra, the trace of the canonical grading derivation
equals $\sum_{i=0}^{s-1} (i + 1) \dim_{\mathbb{R}}(\mathfrak{g}_{i+1})$. -/
theorem IsGradedLieAlgebra.trace_gradingDerivation [FiniteDimensional ℝ L]
    {s : ℕ} {𝔤 : Fin s → Submodule ℝ L} (h𝔤 : IsGradedLieAlgebra s 𝔤) :
    LinearMap.trace ℝ L h𝔤.gradingDerivation.toLinearMap =
      ∑ i : Fin s, ((i.val + 1 : ℝ) * Module.finrank ℝ (𝔤 i)) := by
  let v : ∀ i : Fin s, Module.Basis (Fin (Module.finrank ℝ (𝔤 i))) ℝ (𝔤 i) :=
    fun i ↦ Module.finBasis ℝ (𝔤 i)
  let B := h𝔤.1.collectedBasis v
  let idx := Σ i : Fin s, Fin (Module.finrank ℝ (𝔤 i))
  let e : idx ≃ Fin (Fintype.card idx) := Fintype.equivFin idx
  have heig : ∀ k : Fin (Fintype.card idx),
      h𝔤.gradingDerivation ((B.reindex e) k) = ((e.symm k).1.val + 1 : ℝ) • (B.reindex e) k := by
    intro k
    rw [Module.Basis.reindex_apply]
    exact h𝔤.gradingDerivation_apply_of_mem (h𝔤.1.collectedBasis_mem v (e.symm k))
  rw [trace_eq_sum_weights (B.reindex e) (fun k ↦ ((e.symm k).1.val + 1 : ℝ)) _ heig]
  rw [Fintype.sum_equiv e.symm _ (fun p : idx ↦ (p.1.val + 1 : ℝ)) (fun _ ↦ rfl)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Homogeneous dimension formula for the canonical grading derivation of a finite-dimensional
graded real Lie algebra. -/
theorem IsGradedLieAlgebra.homDim_gradingDerivation [FiniteDimensional ℝ L]
    {s : ℕ} {𝔤 : Fin s → Submodule ℝ L} (h𝔤 : IsGradedLieAlgebra s 𝔤) :
    homDim h𝔤.gradingDerivation = ∑ i : Fin s, ((i.val + 1 : ℝ) * Module.finrank ℝ (𝔤 i)) :=
  h𝔤.trace_gradingDerivation

/-- Every finite-dimensional graded real Lie algebra admits a positive dilation derivation acting
as `(i.1 + 1 : ℝ) • x` on `𝔤 i` with trace `∑ i, (i.1 + 1 : ℝ) * Module.finrank ℝ (𝔤 i)`. -/
theorem IsGradedLieAlgebra.exists_isPositiveDilationDerivation [FiniteDimensional ℝ L]
    {s : ℕ} {𝔤 : Fin s → Submodule ℝ L} (h𝔤 : IsGradedLieAlgebra s 𝔤) :
    ∃ A : LieDerivation ℝ L L,
      IsPositiveDilationDerivation A ∧
      (∀ i : Fin s, ∀ x ∈ 𝔤 i, A x = (i.val + 1 : ℝ) • x) ∧
      LinearMap.trace ℝ L A.toLinearMap =
        ∑ i : Fin s, ((i.val + 1 : ℝ) * Module.finrank ℝ (𝔤 i)) :=
  ⟨h𝔤.gradingDerivation, h𝔤.isPositiveDilationDerivation_gradingDerivation,
    fun _ _ hx ↦ h𝔤.gradingDerivation_apply_of_mem hx, h𝔤.trace_gradingDerivation⟩

private lemma IsGradedLieAlgebra.lie_mem_degreeTail {s : ℕ} {𝔤 : Fin s → Submodule ℝ L}
    (h𝔤 : IsGradedLieAlgebra s 𝔤) {k : ℕ} {x y : L}
    (hy : y ∈ ⨆ (j : Fin s) (_ : k ≤ j.val), 𝔤 j) :
    ⁅x, y⁆ ∈ ⨆ (m : Fin s) (_ : k + 1 ≤ m.val), 𝔤 m := by
  have hx_mem : x ∈ ⨆ i : Fin s, 𝔤 i := h𝔤.1.submodule_iSup_eq_top ▸ Submodule.mem_top
  let T : Submodule ℝ L := ⨆ (m : Fin s) (_ : k + 1 ≤ m.val), 𝔤 m
  change ⁅x, y⁆ ∈ T
  refine Submodule.iSup_induction _ (motive := fun x ↦ ⁅x, y⁆ ∈ T) hx_mem
    (fun i x hx ↦ ?_) (by simp) (fun x₁ x₂ h₁ h₂ ↦ by simpa [add_lie] using T.add_mem h₁ h₂)
  refine Submodule.iSup_induction _ (motive := fun y ↦ ⁅x, y⁆ ∈ T) hy
    (fun j y hy ↦ ?_) (by simp) (fun y₁ y₂ h₁ h₂ ↦ by simpa [lie_add] using T.add_mem h₁ h₂)
  refine Submodule.iSup_induction _ (motive := fun y ↦ ⁅x, y⁆ ∈ T) hy
    (fun hkj y hy ↦ ?_) (by simp) (fun y₁ y₂ h₁ h₂ ↦ by simpa [lie_add] using T.add_mem h₁ h₂)
  by_cases hlt : i.val + j.val + 1 < s
  · refine Submodule.mem_iSup_of_mem ⟨i.val + j.val + 1, hlt⟩ ?_
    refine Submodule.mem_iSup_of_mem (by dsimp; omega) ?_
    exact h𝔤.lie_mem_of_lt hx hy hlt
  · rw [h𝔤.lie_eq_zero_of_ge hx hy (not_lt.mp hlt)]
    exact T.zero_mem

private def IsGradedLieAlgebra.degreeTailIdeal {s : ℕ} {𝔤 : Fin s → Submodule ℝ L}
    (h𝔤 : IsGradedLieAlgebra s 𝔤) (k : ℕ) : LieIdeal ℝ L where
  toSubmodule := ⨆ (i : Fin s) (_ : k ≤ i.val), 𝔤 i
  lie_mem {x y} hy := by
    have hle : (⨆ (m : Fin s) (_ : k + 1 ≤ m.val), 𝔤 m) ≤ ⨆ (m : Fin s) (_ : k ≤ m.val), 𝔤 m :=
      iSup_mono fun m ↦ iSup_le fun hm ↦ le_iSup_of_le (Nat.le_of_succ_le hm) le_rfl
    exact hle (h𝔤.lie_mem_degreeTail hy)

private lemma IsGradedLieAlgebra.lowerCentralSeries_le_degreeTailIdeal {s : ℕ}
    {𝔤 : Fin s → Submodule ℝ L} (h𝔤 : IsGradedLieAlgebra s 𝔤) (k : ℕ) :
    LieModule.lowerCentralSeries ℝ L L k ≤ h𝔤.degreeTailIdeal k := by
  induction k with
  | zero =>
    intro x _
    change x ∈ ⨆ (i : Fin s) (_ : 0 ≤ i.val), 𝔤 i
    have hzero : (⨆ (i : Fin s) (_ : 0 ≤ i.val), 𝔤 i) = ⨆ i : Fin s, 𝔤 i :=
      iSup_congr fun i ↦ by simp
    rw [hzero, h𝔤.1.submodule_iSup_eq_top]
    exact Submodule.mem_top
  | succ k ih =>
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
    intro x _ y hy
    exact h𝔤.lie_mem_degreeTail (ih hy)

/-- The $s$-th term of the lower central series of an $s$-step graded Lie algebra vanishes. -/
theorem IsGradedLieAlgebra.lowerCentralSeries_eq_bot {s : ℕ} {𝔤 : Fin s → Submodule ℝ L}
    (h𝔤 : IsGradedLieAlgebra s 𝔤) :
    LieModule.lowerCentralSeries ℝ L L s = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hmem : x ∈ (⨆ (i : Fin s) (_ : s ≤ i.val), 𝔤 i) :=
    h𝔤.lowerCentralSeries_le_degreeTailIdeal s hx
  have hbot : (⨆ (i : Fin s) (_ : s ≤ i.val), 𝔤 i) = ⊥ := by
    rw [eq_bot_iff, iSup_le_iff]
    intro i
    rw [iSup_le_iff]
    intro hi
    exact absurd hi (not_le.mpr i.isLt)
  rw [hbot] at hmem
  exact hmem

/-- Every $s$-step graded real Lie algebra is nilpotent (of nilpotency step at most $s$). -/
theorem IsGradedLieAlgebra.isNilpotent {s : ℕ} {𝔤 : Fin s → Submodule ℝ L}
    (h𝔤 : IsGradedLieAlgebra s 𝔤) : LieRing.IsNilpotent L :=
  (LieModule.isNilpotent_iff ℝ L L).mpr ⟨s, h𝔤.lowerCentralSeries_eq_bot⟩

end GradedLieAlgebra

/-! ### Part 4: Concrete Nontrivial Positive and Negative Witnesses -/

section AbelianWitness

/-- Every abelian real Lie algebra is $1$-step graded with its single stratum equal to `⊤`. -/
theorem isGradedLieAlgebra_of_isLieAbelian {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [IsLieAbelian L] : IsGradedLieAlgebra 1 (fun _ : Fin 1 ↦ (⊤ : Submodule ℝ L)) := by
  refine ⟨?_, ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i ↦ ?_, by simp⟩
    have hdisj : (⨆ (j : Fin 1) (_ : j ≠ i), (⊤ : Submodule ℝ L)) = ⊥ := by
      rw [eq_bot_iff, iSup_le_iff]; intro j; rw [iSup_le_iff]; intro hji
      exact absurd (Subsingleton.elim j i) hji
    rw [hdisj]
    exact disjoint_bot_right
  · intro i j x _ y _
    have hge : ¬ (i.val + j.val + 1 < 1) := by omega
    rw [dite_eq_right hge, Submodule.mem_bot]
    exact trivial_lie_zero L L x y

/-- The identity linear map is a Lie derivation on any abelian real Lie algebra. -/
def idLieDerivationOfIsLieAbelian (L : Type*) [LieRing L] [LieAlgebra ℝ L] [IsLieAbelian L] :
    LieDerivation ℝ L L where
  toLinearMap := LinearMap.id
  leibniz' x y := by simp [trivial_lie_zero L L]

/-- Definitional unfolding of `LieAlgebra.idLieDerivationOfIsLieAbelian`. -/
theorem idLieDerivationOfIsLieAbelian_def (L : Type*) [LieRing L] [LieAlgebra ℝ L]
    [IsLieAbelian L] :
    (idLieDerivationOfIsLieAbelian L).toLinearMap = LinearMap.id := by rfl

@[simp, grind =]
theorem idLieDerivationOfIsLieAbelian_apply {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [IsLieAbelian L] (x : L) :
    idLieDerivationOfIsLieAbelian L x = x := by rfl

/-- On any finite-dimensional abelian real Lie algebra, the identity derivation is a positive
dilation derivation with all weights equal to `1`. -/
theorem isPositiveDilationDerivation_id_of_isLieAbelian {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [IsLieAbelian L] [FiniteDimensional ℝ L] :
    IsPositiveDilationDerivation (idLieDerivationOfIsLieAbelian L) :=
  ⟨Module.finrank ℝ L, Module.finBasis ℝ L, fun _ ↦ 1, fun _ ↦ one_pos, fun _ ↦ by simp⟩

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem isLieAbelian_fin_real (n : ℕ) : IsLieAbelian (Fin n → ℝ) :=
  ⟨fun x y ↦ by ext i; simp [LieRing.of_associative_ring_bracket, mul_comm]⟩

/-- Trivial $1$-step grading on the abelian Lie algebra `Fin n → ℝ`, placing the whole space in
degree $1$. -/
def abelianGrading (n : ℕ) : Fin 1 → Submodule ℝ (Fin n → ℝ) :=
  fun _ ↦ ⊤

/-- Definitional unfolding of `LieAlgebra.abelianGrading`. -/
theorem abelianGrading_def (n : ℕ) :
    abelianGrading n = fun _ : Fin 1 ↦ (⊤ : Submodule ℝ (Fin n → ℝ)) := by rfl

@[simp, grind =]
theorem abelianGrading_apply (n : ℕ) (i : Fin 1) : abelianGrading n i = ⊤ := by rfl

/-- The abelian real Lie algebra `Fin n → ℝ` (with its trivial associative-ring Lie bracket) is
$1$-step graded. -/
theorem isGradedLieAlgebra_abelian (n : ℕ) :
    IsGradedLieAlgebra 1 (abelianGrading n) := by
  have : IsLieAbelian (Fin n → ℝ) := isLieAbelian_fin_real n
  exact isGradedLieAlgebra_of_isLieAbelian

/-- The identity map as a positive dilation derivation on the abelian real Lie algebra
`Fin n → ℝ`. -/
def abelianDilationDerivation (n : ℕ) : LieDerivation ℝ (Fin n → ℝ) (Fin n → ℝ) :=
  @idLieDerivationOfIsLieAbelian (Fin n → ℝ) _ _ (isLieAbelian_fin_real n)

/-- Definitional unfolding of `LieAlgebra.abelianDilationDerivation`. -/
theorem abelianDilationDerivation_def (n : ℕ) :
    (abelianDilationDerivation n).toLinearMap = LinearMap.id := by rfl

@[simp, grind =]
theorem abelianDilationDerivation_apply (n : ℕ) (x : Fin n → ℝ) :
    abelianDilationDerivation n x = x := by rfl

/-- `abelianDilationDerivation n` is a positive dilation derivation on `Fin n → ℝ` with all
weights equal to `1`. -/
theorem isPositiveDilationDerivation_abelian (n : ℕ) :
    IsPositiveDilationDerivation (abelianDilationDerivation n) :=
  ⟨n, Pi.basisFun ℝ (Fin n), fun _ ↦ 1, fun _ ↦ one_pos, fun _ ↦ by simp⟩

/-- The trace of `abelianDilationDerivation n` on `Fin n → ℝ` equals `n`. -/
theorem trace_abelianDilationDerivation (n : ℕ) :
    LinearMap.trace ℝ (Fin n → ℝ) (abelianDilationDerivation n).toLinearMap = n := by
  rw [trace_eq_sum_weights (Pi.basisFun ℝ (Fin n)) (fun _ ↦ 1) (abelianDilationDerivation n)
    (fun _ ↦ by simp)]
  simp

/-- The homogeneous dimension of `Fin n → ℝ` with respect to `abelianDilationDerivation n` is
`n`. -/
theorem homDim_abelianDilationDerivation (n : ℕ) :
    homDim (abelianDilationDerivation n) = n :=
  trace_abelianDilationDerivation n

end AbelianWitness

section HeisenbergAndSl2Witnesses

/-! #### Heisenberg witness: `TauCeti.heisenberg ℝ` -/

/-- Canonical $2$-step grading on the $3$-dimensional real Heisenberg Lie algebra
`TauCeti.heisenberg ℝ`: degree $1$ is $\mathrm{span}\{X, Y\}$ and degree $2$ is
$\mathrm{span}\{Z\}$. -/
def heisenbergGrading : Fin 2 → Submodule ℝ (TauCeti.heisenberg ℝ) :=
  ![Submodule.span ℝ ({TauCeti.heisenbergX ℝ, TauCeti.heisenbergY ℝ} : Set (TauCeti.heisenberg ℝ)),
    Submodule.span ℝ ({TauCeti.heisenbergZ ℝ} : Set (TauCeti.heisenberg ℝ))]

/-- Definitional unfolding of `LieAlgebra.heisenbergGrading`. -/
theorem heisenbergGrading_def :
    heisenbergGrading =
      ![Submodule.span ℝ ({TauCeti.heisenbergX ℝ, TauCeti.heisenbergY ℝ} : Set _),
        Submodule.span ℝ ({TauCeti.heisenbergZ ℝ} : Set _)] := by rfl

@[simp, grind =]
theorem heisenbergGrading_zero :
    heisenbergGrading 0 =
      Submodule.span ℝ ({TauCeti.heisenbergX ℝ, TauCeti.heisenbergY ℝ} : Set _) := by rfl

@[simp, grind =]
theorem heisenbergGrading_one :
    heisenbergGrading 1 =
      Submodule.span ℝ ({TauCeti.heisenbergZ ℝ} : Set _) := by rfl

private lemma mem_heisenbergGrading_zero_iff (v : TauCeti.heisenberg ℝ) :
    v ∈ heisenbergGrading 0 ↔ (TauCeti.heisenbergBasis ℝ).repr v 2 = 0 := by
  rw [heisenbergGrading_zero, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp [← TauCeti.heisenbergBasis_zero, ← TauCeti.heisenbergBasis_one]
  · intro hv2
    refine ⟨(TauCeti.heisenbergBasis ℝ).repr v 0, (TauCeti.heisenbergBasis ℝ).repr v 1, ?_⟩
    have hsum := (TauCeti.heisenbergBasis ℝ).sum_repr v
    rw [Fin.sum_univ_three, TauCeti.heisenbergBasis_zero, TauCeti.heisenbergBasis_one,
      TauCeti.heisenbergBasis_two, hv2, zero_smul, add_zero] at hsum
    exact hsum

private lemma mem_heisenbergGrading_one_iff (v : TauCeti.heisenberg ℝ) :
    v ∈ heisenbergGrading 1 ↔
      (TauCeti.heisenbergBasis ℝ).repr v 0 = 0 ∧ (TauCeti.heisenbergBasis ℝ).repr v 1 = 0 := by
  rw [heisenbergGrading_one, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp [← TauCeti.heisenbergBasis_two]
  · rintro ⟨hv0, hv1⟩
    refine ⟨(TauCeti.heisenbergBasis ℝ).repr v 2, ?_⟩
    have hsum := (TauCeti.heisenbergBasis ℝ).sum_repr v
    rw [Fin.sum_univ_three, TauCeti.heisenbergBasis_zero, TauCeti.heisenbergBasis_one,
      TauCeti.heisenbergBasis_two] at hsum
    simpa [hv0, hv1] using hsum

/-- The first stratum of `TauCeti.heisenberg ℝ` has dimension $2$. -/
theorem finrank_heisenbergGrading_zero :
    Module.finrank ℝ (heisenbergGrading 0) = 2 := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] heisenbergGrading 0 :=
    { toFun := fun f ↦
        ⟨f 0 • TauCeti.heisenbergX ℝ + f 1 • TauCeti.heisenbergY ℝ,
          (mem_heisenbergGrading_zero_iff _).mpr
            (by simp [← TauCeti.heisenbergBasis_zero, ← TauCeti.heisenbergBasis_one])⟩
      invFun := fun v ↦
        ![(TauCeti.heisenbergBasis ℝ).repr v.val 0, (TauCeti.heisenbergBasis ℝ).repr v.val 1]
      map_add' := fun f g ↦ Subtype.ext (by
        simp only [Submodule.coe_add, Pi.add_apply, add_smul]
        abel)
      map_smul' := fun r f ↦ Subtype.ext (by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
          smul_smul])
      left_inv := fun f ↦ by
        ext i
        fin_cases i <;>
          simp [← TauCeti.heisenbergBasis_zero, ← TauCeti.heisenbergBasis_one]
      right_inv := fun v ↦ Subtype.ext (by
        have hv2 := (mem_heisenbergGrading_zero_iff v.val).mp v.property
        have hsum := (TauCeti.heisenbergBasis ℝ).sum_repr v.val
        rw [Fin.sum_univ_three, TauCeti.heisenbergBasis_zero, TauCeti.heisenbergBasis_one,
          TauCeti.heisenbergBasis_two, hv2, zero_smul, add_zero] at hsum
        simpa using hsum) }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- The second (central) stratum of `TauCeti.heisenberg ℝ` has dimension $1$. -/
theorem finrank_heisenbergGrading_one :
    Module.finrank ℝ (heisenbergGrading 1) = 1 := by
  let e : ℝ ≃ₗ[ℝ] heisenbergGrading 1 :=
    { toFun := fun c ↦
        ⟨c • TauCeti.heisenbergZ ℝ,
          (mem_heisenbergGrading_one_iff _).mpr (by simp [← TauCeti.heisenbergBasis_two])⟩
      invFun := fun v ↦ (TauCeti.heisenbergBasis ℝ).repr v.val 2
      map_add' := fun a b ↦ Subtype.ext (add_smul a b _)
      map_smul' := fun r a ↦ Subtype.ext (by simp [smul_smul])
      left_inv := fun c ↦ by simp [← TauCeti.heisenbergBasis_two]
      right_inv := fun v ↦ Subtype.ext (by
        obtain ⟨hv0, hv1⟩ := (mem_heisenbergGrading_one_iff v.val).mp v.property
        have hsum := (TauCeti.heisenbergBasis ℝ).sum_repr v.val
        rw [Fin.sum_univ_three, TauCeti.heisenbergBasis_zero, TauCeti.heisenbergBasis_one,
          TauCeti.heisenbergBasis_two] at hsum
        simpa [hv0, hv1] using hsum) }
  rw [← e.finrank_eq, Module.finrank_self]

/-- The $3$-dimensional real Heisenberg Lie algebra `TauCeti.heisenberg ℝ` is $2$-step graded. -/
theorem isGradedLieAlgebra_heisenberg :
    IsGradedLieAlgebra 2 heisenbergGrading := by
  refine ⟨?_, ?_⟩
  · have huniv : (Set.univ : Set (Fin 2)) = {0, 1} := by
      ext i; fin_cases i <;> simp
    rw [DirectSum.isInternal_submodule_iff_isCompl heisenbergGrading (by decide : (0 : Fin 2) ≠ 1)
      huniv]
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro v hv0 hv1
      have h2 := (mem_heisenbergGrading_zero_iff v).mp hv0
      obtain ⟨h0, h1⟩ := (mem_heisenbergGrading_one_iff v).mp hv1
      apply (TauCeti.heisenbergBasis ℝ).repr.injective
      ext k; fin_cases k <;> simp [h0, h1, h2]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hsum := (TauCeti.heisenbergBasis ℝ).sum_repr v
      rw [Fin.sum_univ_three, TauCeti.heisenbergBasis_zero, TauCeti.heisenbergBasis_one,
        TauCeti.heisenbergBasis_two] at hsum
      rw [← hsum]
      refine Submodule.add_mem_sup ?_ ?_
      · exact (mem_heisenbergGrading_zero_iff _).mpr
          (by simp [← TauCeti.heisenbergBasis_zero, ← TauCeti.heisenbergBasis_one])
      · exact (mem_heisenbergGrading_one_iff _).mpr (by simp [← TauCeti.heisenbergBasis_two])
  · intro i j x hx y hy
    fin_cases i <;> fin_cases j
    · simp only [zero_add, Nat.one_lt_ofNat, ↓reduceDIte]
      rw [TauCeti.lie_eq_smul_heisenbergZ]
      exact (mem_heisenbergGrading_one_iff _).mpr (by simp [← TauCeti.heisenbergBasis_two])
    · simp only [zero_add, Nat.lt_irrefl, ↓reduceDIte, Submodule.mem_bot]
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [lie_smul, TauCeti.lie_heisenbergZ, smul_zero]
    · simp only [add_zero, Nat.lt_irrefl, ↓reduceDIte, Submodule.mem_bot]
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [smul_lie, TauCeti.heisenbergZ_lie, smul_zero]
    · simp only [show ¬ (1 + 1 + 1 < 2) by omega, ↓reduceDIte, Submodule.mem_bot]
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [smul_lie, TauCeti.heisenbergZ_lie, smul_zero]

/-- Canonical positive dilation derivation on `TauCeti.heisenberg ℝ`, scaling `X` and `Y` by `1`
and `Z` by `2`. -/
noncomputable def heisenbergDilationDerivation :
    LieDerivation ℝ (TauCeti.heisenberg ℝ) (TauCeti.heisenberg ℝ) :=
  isGradedLieAlgebra_heisenberg.gradingDerivation

/-- Definitional unfolding of `LieAlgebra.heisenbergDilationDerivation`. -/
theorem heisenbergDilationDerivation_def :
    heisenbergDilationDerivation = isGradedLieAlgebra_heisenberg.gradingDerivation := by rfl

@[simp, grind =]
theorem heisenbergDilationDerivation_heisenbergX :
    heisenbergDilationDerivation (TauCeti.heisenbergX ℝ) = TauCeti.heisenbergX ℝ := by
  have hx : TauCeti.heisenbergX ℝ ∈ heisenbergGrading 0 :=
    Submodule.subset_span (Set.mem_insert _ _)
  simpa [heisenbergDilationDerivation] using
    isGradedLieAlgebra_heisenberg.gradingDerivation_apply_of_mem hx

@[simp, grind =]
theorem heisenbergDilationDerivation_heisenbergY :
    heisenbergDilationDerivation (TauCeti.heisenbergY ℝ) = TauCeti.heisenbergY ℝ := by
  have hy : TauCeti.heisenbergY ℝ ∈ heisenbergGrading 0 :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simpa [heisenbergDilationDerivation] using
    isGradedLieAlgebra_heisenberg.gradingDerivation_apply_of_mem hy

@[simp, grind =]
theorem heisenbergDilationDerivation_heisenbergZ :
    heisenbergDilationDerivation (TauCeti.heisenbergZ ℝ) = (2 : ℝ) • TauCeti.heisenbergZ ℝ := by
  have hz : TauCeti.heisenbergZ ℝ ∈ heisenbergGrading 1 :=
    Submodule.subset_span (Set.mem_singleton _)
  have h := isGradedLieAlgebra_heisenberg.gradingDerivation_apply_of_mem hz
  norm_num at h
  exact h

/-- `heisenbergDilationDerivation` is a positive dilation derivation on `TauCeti.heisenberg ℝ`
with dilation weights `(1, 1, 2)` on `TauCeti.heisenbergBasis ℝ`. -/
theorem isPositiveDilationDerivation_heisenberg :
    IsPositiveDilationDerivation heisenbergDilationDerivation := by
  refine ⟨3, TauCeti.heisenbergBasis ℝ, ![1, 1, 2], ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i
    fin_cases i
    · simp [TauCeti.heisenbergBasis_zero]
    · simp [TauCeti.heisenbergBasis_one]
    · simp [TauCeti.heisenbergBasis_two]

/-- The trace of `heisenbergDilationDerivation` on `TauCeti.heisenberg ℝ` equals `4`. -/
theorem trace_heisenbergDilationDerivation :
    LinearMap.trace ℝ (TauCeti.heisenberg ℝ) heisenbergDilationDerivation.toLinearMap = 4 := by
  rw [heisenbergDilationDerivation, isGradedLieAlgebra_heisenberg.trace_gradingDerivation,
    Fin.sum_univ_two, finrank_heisenbergGrading_zero, finrank_heisenbergGrading_one]
  norm_num

/-- The homogeneous dimension of `TauCeti.heisenberg ℝ` with respect to
`heisenbergDilationDerivation` is `4`. -/
theorem homDim_heisenbergDilationDerivation :
    homDim heisenbergDilationDerivation = 4 :=
  trace_heisenbergDilationDerivation

/-! #### Negative non-nilpotent witness: `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ` -/

/-- The real special linear Lie algebra $\mathfrak{sl}_2(\mathbb{R})$ is not nilpotent: the Cartan
element $h = E_{00} - E_{11}$ satisfies $\mathrm{ad}(h)^k(E_{01}) = 2^k E_{01} \ne 0$ for all
$k \in \mathbb{N}$. -/
theorem not_isNilpotent_sl_fin_two_real :
    ¬ LieRing.IsNilpotent (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) := by
  intro hnilp
  let h : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
    ⟨Matrix.single (0 : Fin 2) 0 (1 : ℝ) - Matrix.single 1 1 1, by
      change _ ∈ LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℝ ℝ)
      simp [LinearMap.mem_ker, Matrix.trace, Fin.sum_univ_two]⟩
  let e : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
    ⟨Matrix.single (0 : Fin 2) 1 (1 : ℝ), by
      change _ ∈ LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℝ ℝ)
      simp [LinearMap.mem_ker, Matrix.trace]⟩
  have hhe : ⁅h, e⁆ = (2 : ℝ) • e := by
    apply Subtype.ext
    ext i j
    change (h.val * e.val - e.val * h.val) i j = (2 : ℝ) * e.val i j
    simp only [h, e, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  have hpow : ∀ k : ℕ,
      ((LieModule.toEnd ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) h) ^ k) e = (2 : ℝ) ^ k • e := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
      change (2 : ℝ) ^ k • ⁅h, e⁆ = (2 : ℝ) ^ (k + 1) • e
      rw [hhe, smul_smul, pow_succ, mul_comm]
  obtain ⟨k, hk⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent ℝ
    (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) h
  have h0 : (2 : ℝ) ^ k • e = 0 := by
    rw [← hpow k, hk]; rfl
  have h01 : ((2 : ℝ) ^ k • e).val 0 1 = (0 : ℝ) := by rw [h0]; rfl
  simp only [e, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
    and_self, ↓reduceIte, mul_one] at h01
  exact pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0) h01

/-- $\mathfrak{sl}_2(\mathbb{R})$ admits no positive dilation derivation. -/
theorem not_exists_isPositiveDilationDerivation_sl_fin_two_real :
    ¬ ∃ A : LieDerivation ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ),
        IsPositiveDilationDerivation A := by
  rintro ⟨A, hA⟩
  exact not_isNilpotent_sl_fin_two_real (isNilpotent_of_isPositiveDilationDerivation A hA)

/-- $\mathfrak{sl}_2(\mathbb{R})$ admits no finite-step Lie algebra grading. -/
theorem not_exists_isGradedLieAlgebra_sl_fin_two_real :
    ¬ ∃ (s : ℕ) (𝔤 : Fin s → Submodule ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)),
        IsGradedLieAlgebra s 𝔤 := by
  rintro ⟨s, 𝔤, h𝔤⟩
  exact not_isNilpotent_sl_fin_two_real h𝔤.isNilpotent

end HeisenbergAndSl2Witnesses

end LieAlgebra

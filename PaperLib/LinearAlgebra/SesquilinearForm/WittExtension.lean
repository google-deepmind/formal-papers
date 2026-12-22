module

public import PaperLib.LinearAlgebra.SesquilinearForm.Adjoint
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Transvection.Basic

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import PaperLib.LinearAlgebra.SesquilinearForm.EpsilonHermitian
import Mathlib.Tactic.FinCases
import TauCeti.FieldTheory.Finite.Four
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Characteristic-Free Hermitian Witt's Extension Theorem and Unitary Transvections

Sesquilinear isometric equivalences and isometry groups,
characteristic-free Hermitian Witt cancellation and extension for involutive $\sigma \neq
\mathrm{id}_K$ (including char $2$), unitary transvections $\tau_{v, a}(x) = x + a B(v, x) v$, and
$\mathbb{F}_4$ $3$-transpositions. Characteristic-free orthogonal line splitting
(`LinearMap.isCompl_span_singleton_orthogonalBilin`) and orthogonal diagonalization
(`LinearMap.IsSymm.exists_isOrthoᵢ_finBasis_of_ne_id`) live in
`PaperLib.LinearAlgebra.SesquilinearForm.EpsilonHermitian`, and `Submodule.IsTotallyIsotropic`
lives in `PaperLib.LinearAlgebra.SesquilinearForm.IndefiniteHermitian`.

## Main declarations

* `LinearMap.SesqIsometryEquiv`, `LinearMap.sesqProd`, `LinearMap.sesqIsometryGroup`,
  `LinearMap.specialSesqIsometryGroup`: bundled isometric equivalences, orthogonal sums, and groups.
* `RingHom.exists_add_map_eq_one_of_involutive`, `RingHom.exists_add_map_eq_of_map_eq`,
  `RingHom.exists_ne_zero_add_map_eq_zero`, `RingEquiv.involutive_coe_of_symm_eq`,
  `RingEquiv.coe_ne_id_iff`: characteristic-free trace surjectivity and trace-zero scalars.
* `LinearMap.sesqReflection`, `LinearMap.unitaryTransvection`,
  `LinearMap.unitaryTransvection_mem_sesqIsometryGroup`,
  `LinearMap.unitaryTransvection_mem_specialSesqIsometryGroup`,
  `LinearMap.mul_unitaryTransvection_inv`, `LinearMap.unitaryTransvection_smul_left`:
  Hermitian pseudo-reflections and unitary transvections.
* `LinearMap.finrank_add_finrank_orthogonalBilin`,
  `LinearMap.IsSymm.exists_sesqIsometryGroup_apply_eq_of_apply_self_ne_zero`,
  `LinearMap.IsSymm.exists_sesqIsometryGroup_apply_eq`,
  `LinearMap.IsSymm.exists_sesqIsometryGroup_extend`,
  `LinearMap.IsSymm.exists_sesqIsometryEquiv_extend_self`,
  `LinearMap.IsSymm.exists_sesqIsometryEquiv_extend`,
  `LinearMap.IsSymm.nonempty_sesqIsometryEquiv_orthogonalBilin`,
  `LinearMap.IsSymm.nonempty_sesqIsometryEquiv_of_sesqProd`:
  involutive orthogonal complement dimension law, Hermitian Witt cancellation, and extension.
  (Line splitting `LinearMap.isCompl_span_singleton_orthogonalBilin` and orthogonal diagonalization
  `LinearMap.IsSymm.exists_isOrthoᵢ_finBasis_of_ne_id` reside in
  `PaperLib.LinearAlgebra.SesquilinearForm.EpsilonHermitian`.)
* `LinearMap.stdHermitianFormF4`, `LinearMap.orderOf_unitaryTransvection_stdHermitianFormF4`,
  `LinearMap.unitaryTransvection_stdHermitianFormF4_eq_iff`,
  `LinearMap.commutator_unitaryTransvection_stdHermitianFormF4_eq_one_iff`,
  `LinearMap.orderOf_unitaryTransvection_stdHermitianFormF4_mul_pos_and_le_three`,
  `LinearMap.exists_char_two_sharpness_witness`:
  $\mathbb{F}_4$ $3$-transposition geometry and witnesses.

## References

* E. Witt, *Theorie der quadratischen Formen in beliebigen Körpern*,
  J. reine angew. Math. **176** (1937), 31--44, doi:10.1515/crll.1937.176.31.
* J. Dieudonné, *La Géométrie des Groupes Classiques*, Springer, 1963,
  doi:10.1007/978-3-662-59144-4.
* W. Scharlau, *Quadratic and Hermitian Forms*, Grundlehren der mathematischen
  Wissenschaften **270**, Springer, 1985, doi:10.1007/978-3-642-69971-9.
* D. E. Taylor, *The Geometry of the Classical Groups*, Sigma Series in Pure
  Mathematics **9**, Heldermann Verlag, 1992.
* L. C. Grove, *Classical Groups and Geometric Algebra*, Graduate Studies in
  Mathematics **39**, American Mathematical Society, 2001, doi:10.1090/gsm/039.
* N. Bourbaki, *Algèbre. Chapitre IX*, Springer, 2007, ISBN 978-3-540-35338-6.
* Albert Gevorgyan, *Towards the standard Majorana representations of 3-transposition groups*,
  arXiv:2203.10801 (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### Section 1: Characteristic-Free Trace Surjectivity for Field Involutions -/

namespace RingHom
variable {K : Type*} [Field K] {σ : K →+* K}

/-- For involutive $\sigma \neq \mathrm{id}_K$ in any characteristic, $\exists t,\, t + \sigma t
= 1$. -/
theorem exists_add_map_eq_one_of_involutive (hσ : Function.Involutive σ) (hne : σ ≠ RingHom.id K) :
    ∃ t : K, t + σ t = 1 := by
  obtain ⟨u, hu⟩ : ∃ u : K, σ u ≠ u := by by_contra! h; exact hne (RingHom.ext h)
  by_cases hsum : u + σ u = 0
  · have h2 : (2 : K) ≠ 0 := left_ne_zero_of_mul fun h0 ↦ hu <| by
      rw [eq_neg_of_add_eq_zero_right hsum]
      exact (eq_neg_of_add_eq_zero_right (by simpa [two_mul] using h0)).symm
    exact ⟨(2 : K)⁻¹, by rw [map_inv₀, map_ofNat]; field_simp; norm_num⟩
  · refine ⟨u / (u + σ u), ?_⟩
    rw [map_div₀, show σ (u + σ u) = u + σ u by rw [map_add, hσ u, add_comm], ← add_div,
      div_self hsum]

/-- Characteristic-free trace surjectivity: $\sigma c = c \implies \exists a,\, a + \sigma a = c$.
-/
theorem exists_add_map_eq_of_map_eq (hσ : Function.Involutive σ) (hne : σ ≠ RingHom.id K)
    {c : K} (hc : σ c = c) : ∃ a : K, a + σ a = c := by
  obtain ⟨t, ht⟩ := exists_add_map_eq_one_of_involutive hσ hne
  exact ⟨c * t, by rw [map_mul, hc, ← mul_add, ht, mul_one]⟩

/-- Every involutive $\sigma \neq \mathrm{id}_K$ admits $s \neq 0$ with $s + \sigma s = 0$. -/
theorem exists_ne_zero_add_map_eq_zero (hσ : Function.Involutive σ) (hne : σ ≠ RingHom.id K) :
    ∃ s : K, s ≠ 0 ∧ s + σ s = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : K, σ u ≠ u := by by_contra! h; exact hne (RingHom.ext h)
  exact ⟨u - σ u, sub_ne_zero.mpr hu.symm, by rw [map_sub, hσ u]; ring⟩
end RingHom

namespace RingEquiv
/-- An involutive `RingEquiv` with `σ.symm = σ` induces an involutive `RingHom`. -/
theorem involutive_coe_of_symm_eq {R : Type*} [Semiring R] {σ : R ≃+* R}
    (hσ : σ.symm = σ) : Function.Involutive (σ : R →+* R) := fun x ↦ by
  change σ (σ x) = x; calc σ (σ x) = σ (σ.symm x) := by rw [hσ]
    _ = x := σ.apply_symm_apply x

/-- A ring equivalence coerces to `RingHom.id R` iff it is `RingEquiv.refl R`. -/
theorem coe_ne_id_iff {R : Type*} [Semiring R] (σ : R ≃+* R) :
    (σ : R →+* R) ≠ RingHom.id R ↔ σ ≠ RingEquiv.refl R := by
  rw [ne_eq, ne_eq, not_iff_not, RingEquiv.toRingHom_inj_iff, RingEquiv.toRingHom_refl]
end RingEquiv

namespace LinearMap
open Module
open scoped commutatorElement

/-! ### Section 2: Sesquilinear Isometric Equivalences, Orthogonal Sums, and Isometry Groups -/

section SesqIsometryEquiv
variable {R M M₁ M₂ M₃ P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid P] [Module R P] {σ₁ σ₂ : R →+* R}

/-- Bundled isometric equivalence between $(\sigma_1, \sigma_2)$-sesquilinear spaces. -/
structure SesqIsometryEquiv (B₁ : M₁ →ₛₗ[σ₁] M₁ →ₛₗ[σ₂] P) (B₂ : M₂ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] P)
    extends M₁ ≃ₗ[R] M₂ where
  /-- The sesquilinear pairings agree across the equivalence. -/
  map_app' : ∀ x y : M₁, B₂ (toFun x) (toFun y) = B₁ x y

namespace SesqIsometryEquiv
variable {B₁ : M₁ →ₛₗ[σ₁] M₁ →ₛₗ[σ₂] P} {B₂ : M₂ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] P}
  {B₃ : M₃ →ₛₗ[σ₁] M₃ →ₛₗ[σ₂] P}
@[macro_inline] instance : EquivLike (B₁.SesqIsometryEquiv B₂) M₁ M₂ where
  coe f := f.toLinearEquiv; inv f := f.toLinearEquiv.symm
  left_inv f := f.toLinearEquiv.left_inv; right_inv f := f.toLinearEquiv.right_inv
  coe_injective' f g := by cases f; cases g; simp +contextual

instance : LinearEquivClass (B₁.SesqIsometryEquiv B₂) R M₁ M₂ where
  map_add f := map_add f.toLinearEquiv; map_smulₛₗ f := map_smulₛₗ f.toLinearEquiv

instance : CoeOut (B₁.SesqIsometryEquiv B₂) (M₁ ≃ₗ[R] M₂) := ⟨SesqIsometryEquiv.toLinearEquiv⟩

@[ext] theorem ext ⦃f g : B₁.SesqIsometryEquiv B₂⦄ (h : ∀ x : M₁, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] theorem coe_toLinearEquiv (f : B₁.SesqIsometryEquiv B₂) : ⇑(f : M₁ ≃ₗ[R] M₂) = f := rfl

@[simp, grind =] theorem map_app (f : B₁.SesqIsometryEquiv B₂) (x y : M₁) :
    B₂ (f x) (f y) = B₁ x y := f.map_app' x y

theorem isSesqIsometry {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} (f : B.SesqIsometryEquiv B) :
    B.IsSesqIsometry f := f.map_app

/-- The identity sesquilinear isometric equivalence. -/
@[expose, refl] def refl (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) : B.SesqIsometryEquiv B where
  __ := LinearEquiv.refl R M; map_app' _ _ := rfl

@[simp] theorem refl_apply (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) (x : M) : refl B x = x := rfl

/-- The inverse of a sesquilinear isometric equivalence. -/
@[expose, symm] def symm (f : B₁.SesqIsometryEquiv B₂) : B₂.SesqIsometryEquiv B₁ where
  __ := f.toLinearEquiv.symm
  map_app' x y := by
    have hm := f.map_app (f.toLinearEquiv.symm x) (f.toLinearEquiv.symm y)
    change B₂ (f.toLinearEquiv (f.toLinearEquiv.symm x))
      (f.toLinearEquiv (f.toLinearEquiv.symm y)) = _ at hm
    rwa [f.toLinearEquiv.apply_symm_apply, f.toLinearEquiv.apply_symm_apply, eq_comm] at hm

@[simp] theorem symm_apply_apply (f : B₁.SesqIsometryEquiv B₂) (x : M₁) : f.symm (f x) = x :=
  f.toLinearEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply (f : B₁.SesqIsometryEquiv B₂) (x : M₂) : f (f.symm x) = x :=
  f.toLinearEquiv.apply_symm_apply x

/-- Composition of two sesquilinear isometric equivalences. -/
@[expose, trans] def trans (f : B₁.SesqIsometryEquiv B₂) (g : B₂.SesqIsometryEquiv B₃) :
    B₁.SesqIsometryEquiv B₃ where
  __ := f.toLinearEquiv.trans g.toLinearEquiv
  map_app' x y := by change B₃ (g (f x)) (g (f y)) = B₁ x y; rw [g.map_app, f.map_app]

@[simp] theorem trans_apply (f : B₁.SesqIsometryEquiv B₂) (g : B₂.SesqIsometryEquiv B₃)
    (x : M₁) : f.trans g x = g (f x) := rfl
end SesqIsometryEquiv

/-- The **orthogonal direct sum** $B_1 \perp B_2$ on $M_1 \times M_2$. -/
@[expose] def sesqProd (B₁ : M₁ →ₛₗ[σ₁] M₁ →ₛₗ[σ₂] P) (B₂ : M₂ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] P) :
    (M₁ × M₂) →ₛₗ[σ₁] (M₁ × M₂) →ₛₗ[σ₂] P :=
  (B₁.comp (fst R M₁ M₂)).compl₂ (fst R M₁ M₂) + (B₂.comp (snd R M₁ M₂)).compl₂ (snd R M₁ M₂)

theorem sesqProd_def (B₁ : M₁ →ₛₗ[σ₁] M₁ →ₛₗ[σ₂] P) (B₂ : M₂ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] P) :
    B₁.sesqProd B₂ = (B₁.comp (fst R M₁ M₂)).compl₂ (fst R M₁ M₂) +
      (B₂.comp (snd R M₁ M₂)).compl₂ (snd R M₁ M₂) := rfl

@[simp, grind =] theorem sesqProd_apply (B₁ : M₁ →ₛₗ[σ₁] M₁ →ₛₗ[σ₂] P)
    (B₂ : M₂ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] P) (x y : M₁ × M₂) :
    B₁.sesqProd B₂ x y = B₁ x.1 y.1 + B₂ x.2 y.2 := rfl

theorem IsSymm.sesqProd {σ : R →+* R} {B₁ : M₁ →ₛₗ[σ] M₁ →ₗ[R] R} {B₂ : M₂ →ₛₗ[σ] M₂ →ₗ[R] R}
    (h₁ : B₁.IsSymm) (h₂ : B₂.IsSymm) : (B₁.sesqProd B₂).IsSymm where
  eq x y := by simp only [sesqProd_apply, map_add, h₁.eq x.1 y.1, h₂.eq x.2 y.2]

theorem Nondegenerate.sesqProd {B₁ : M₁ →ₛₗ[σ₁] M₁ →ₛₗ[σ₂] P} {B₂ : M₂ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] P}
    (h₁ : B₁.Nondegenerate) (h₂ : B₂.Nondegenerate) : (B₁.sesqProd B₂).Nondegenerate where
  left x hx := Prod.ext (h₁.1 x.1 fun y₁ ↦ by simpa using hx (y₁, 0))
    (h₂.1 x.2 fun y₂ ↦ by simpa using hx (0, y₂))
  right y hy := Prod.ext (h₁.2 y.1 fun x₁ ↦ by simpa using hy (x₁, 0))
    (h₂.2 y.2 fun x₂ ↦ by simpa using hy (0, x₂))

/-- The **sesquilinear isometry group** $\mathrm{Aut}(M, B) \le (M \simeqₗ[R] M)$. -/
@[expose] def sesqIsometryGroup (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) : Subgroup (M ≃ₗ[R] M) where
  carrier := {e : M ≃ₗ[R] M | B.IsSesqIsometry e}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb x y := (ha (b x) (b y)).trans (hb x y)
  inv_mem' {a} ha x y := by simpa using (ha (a.symm x) (a.symm y)).symm

theorem sesqIsometryGroup_def (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) :
    (B.sesqIsometryGroup : Set (M ≃ₗ[R] M)) = {e : M ≃ₗ[R] M | B.IsSesqIsometry e} := rfl

@[simp, grind =] theorem mem_sesqIsometryGroup_iff {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P}
    {e : M ≃ₗ[R] M} : e ∈ B.sesqIsometryGroup ↔ B.IsSesqIsometry e := Iff.rfl

/-- Equivalence between `B.sesqIsometryGroup` and `B.SesqIsometryEquiv B`. -/
@[expose] def sesqIsometryGroupEquivSesqIsometryEquiv (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) :
    B.sesqIsometryGroup ≃ B.SesqIsometryEquiv B where
  toFun e := ⟨e.val, mem_sesqIsometryGroup_iff.mp e.property⟩
  invFun e := ⟨e.toLinearEquiv, mem_sesqIsometryGroup_iff.mpr e.isSesqIsometry⟩
  left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem coe_sesqIsometryGroupEquivSesqIsometryEquiv (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P)
    (e : B.sesqIsometryGroup) :
    ⇑(B.sesqIsometryGroupEquivSesqIsometryEquiv e) = ⇑(e : M ≃ₗ[R] M) := rfl

@[simp] theorem coe_sesqIsometryGroupEquivSesqIsometryEquiv_symm (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P)
    (e : B.SesqIsometryEquiv B) :
    (((B.sesqIsometryGroupEquivSesqIsometryEquiv.symm e : B.sesqIsometryGroup) :
      M ≃ₗ[R] M) : M → M) = ⇑e := rfl
end SesqIsometryEquiv

section SpecialSesqIsometryGroup
variable {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommMonoid P] [Module R P] {σ₁ σ₂ : R →+* R}

/-- The **special sesquilinear isometry group** $\mathrm{SAut}(M, B)$ of `det = 1` isometries. -/
@[expose] noncomputable def specialSesqIsometryGroup (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) :
    Subgroup (M ≃ₗ[R] M) :=
  B.sesqIsometryGroup ⊓ (LinearEquiv.det (R := R) (M := M)).ker

theorem specialSesqIsometryGroup_def (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) :
    B.specialSesqIsometryGroup =
      B.sesqIsometryGroup ⊓ (LinearEquiv.det (R := R) (M := M)).ker := rfl

@[grind =] theorem mem_specialSesqIsometryGroup_iff {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P}
    {e : M ≃ₗ[R] M} :
    e ∈ B.specialSesqIsometryGroup ↔ B.IsSesqIsometry e ∧ LinearEquiv.det e = 1 := Iff.rfl

theorem specialSesqIsometryGroup_le_sesqIsometryGroup (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P) :
    B.specialSesqIsometryGroup ≤ B.sesqIsometryGroup := inf_le_left

@[simp] theorem det_coe_specialSesqIsometryGroup {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P}
    (e : B.specialSesqIsometryGroup) : LinearEquiv.det (e : M ≃ₗ[R] M) = 1 :=
  (mem_specialSesqIsometryGroup_iff.mp e.property).2
end SpecialSesqIsometryGroup

/-! ### Section 3: Hermitian Pseudo-Reflections and Unitary Transvections -/

section ReflectionAndTransvection
variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {σ : R →+* R}

/-- **Hermitian pseudo-reflection** $x \mapsto x - (\lambda B(w, x)) w$ for $\lambda +
\sigma(\lambda) = \lambda \sigma(\lambda) B(w, w)$. -/
@[expose] def sesqReflection (B : M →ₛₗ[σ] M →ₗ[R] R) (w : M) (lam : R)
    (hlam : lam + σ lam = lam * σ lam * B w w) : M ≃ₗ[R] M where
  toFun x := x - (lam * B w x) • w; invFun x := x - (σ lam * B w x) • w
  map_add' x y := by simp only [map_add]; module
  map_smul' c x := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]; ring_nf
  left_inv x := by
    simp only [map_sub, map_smul, smul_eq_mul]
    rw [show (x - (lam * B w x) • w) - (σ lam * (B w x - lam * B w x * B w w)) • w =
      x - (lam + σ lam - lam * σ lam * B w w) • (B w x • w) by rw [smul_smul]; module,
      sub_eq_zero.mpr hlam, zero_smul, sub_zero]
  right_inv x := by
    simp only [map_sub, map_smul, smul_eq_mul]
    rw [show (x - (σ lam * B w x) • w) - (lam * (B w x - σ lam * B w x * B w w)) • w =
      x - (lam + σ lam - lam * σ lam * B w w) • (B w x • w) by rw [smul_smul]; module,
      sub_eq_zero.mpr hlam, zero_smul, sub_zero]

theorem sesqReflection_def (B : M →ₛₗ[σ] M →ₗ[R] R) (w : M) (lam : R)
    (hlam : lam + σ lam = lam * σ lam * B w w) :
    (sesqReflection B w lam hlam : M →ₗ[R] M) = LinearMap.id - (lam • B w).smulRight w := by
  ext x; rfl

@[simp, grind =] theorem sesqReflection_apply (B : M →ₛₗ[σ] M →ₗ[R] R) (w : M) (lam : R)
    (hlam : lam + σ lam = lam * σ lam * B w w) (x : M) :
    sesqReflection B w lam hlam x = x - (lam * B w x) • w := rfl

@[simp, grind =] theorem sesqReflection_symm_apply (B : M →ₛₗ[σ] M →ₗ[R] R) (w : M) (lam : R)
    (hlam : lam + σ lam = lam * σ lam * B w w) (x : M) :
    (sesqReflection B w lam hlam).symm x = x - (σ lam * B w x) • w := rfl

theorem sesqReflection_mem_sesqIsometryGroup {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsSymm) (w : M)
    (lam : R) (hlam : lam + σ lam = lam * σ lam * B w w) :
    sesqReflection B w lam hlam ∈ B.sesqIsometryGroup := by
  rw [mem_sesqIsometryGroup_iff, isSesqIsometry_iff]; intro x y
  simp only [sesqReflection_apply, map_sub, map_smul, map_smulₛₗ₂, LinearMap.sub_apply,
    smul_eq_mul, map_mul, ← hB.eq w x]
  linear_combination -(σ (B w x) * B w y) * (sub_eq_zero.mpr hlam)

/-- **Unitary transvection** $\tau_{v, a}(x) = x + (a B(v, x)) v$ along an isotropic vector $v$. -/
@[expose] def unitaryTransvection (B : M →ₛₗ[σ] M →ₗ[R] R) (v : M) (a : R) (hv : B v v = 0) :
    M ≃ₗ[R] M :=
  LinearEquiv.transvection (f := a • B v) (v := v) (by simp [hv])

theorem unitaryTransvection_def (B : M →ₛₗ[σ] M →ₗ[R] R) (v : M) (a : R) (hv : B v v = 0) :
    unitaryTransvection B v a hv =
      LinearEquiv.transvection (f := a • B v) (v := v) (by simp [hv]) := rfl

@[simp, grind =] theorem unitaryTransvection_apply (B : M →ₛₗ[σ] M →ₗ[R] R) (v : M) (a : R)
    (hv : B v v = 0) (x : M) : unitaryTransvection B v a hv x = x + (a * B v x) • v := rfl

@[simp, grind =] theorem unitaryTransvection_symm_apply (B : M →ₛₗ[σ] M →ₗ[R] R) (v : M) (a : R)
    (hv : B v v = 0) (x : M) : (unitaryTransvection B v a hv).symm x = x - (a * B v x) • v := by
  change x + (a * B v x) • (-v) = x - (a * B v x) • v; rw [smul_neg, sub_eq_add_neg]

@[simp, grind =] theorem unitaryTransvection_zero_right (B : M →ₛₗ[σ] M →ₗ[R] R) (v : M)
    (hv : B v v = 0) : unitaryTransvection B v 0 hv = 1 := by ext x; simp

@[simp, grind =] theorem unitaryTransvection_zero_left (B : M →ₛₗ[σ] M →ₗ[R] R) (a : R)
    (h0 : B 0 0 = 0 := by simp) : unitaryTransvection B 0 a h0 = 1 := by ext x; simp

@[simp, grind =] theorem unitaryTransvection_mul (B : M →ₛₗ[σ] M →ₗ[R] R) (v : M) (a b : R)
    (hv : B v v = 0) : unitaryTransvection B v a hv * unitaryTransvection B v b hv =
      unitaryTransvection B v (a + b) hv := by
  ext x; simp only [mul_apply_eq_comp, unitaryTransvection_apply, map_add, map_smul, hv, mul_zero]
  module

@[simp, grind =] theorem unitaryTransvection_inv (B : M →ₛₗ[σ] M →ₗ[R] R) (v : M) (a : R)
    (hv : B v v = 0) : (unitaryTransvection B v a hv)⁻¹ = unitaryTransvection B v (-a) hv :=
  mul_eq_one_iff_inv_eq.mp (by rw [unitaryTransvection_mul, add_neg_cancel,
    unitaryTransvection_zero_right])

/-- Scalar scaling law: $\tau_{c v, a} = \tau_{v, a c \sigma(c)}$. -/
theorem unitaryTransvection_smul_left (B : M →ₛₗ[σ] M →ₗ[R] R) (c : R) (v : M) (a : R)
    (hv : B v v = 0) (hcv : B (c • v) (c • v) = 0 := by simp [map_smulₛₗ, hv]) :
    unitaryTransvection B (c • v) a hcv = unitaryTransvection B v (a * c * σ c) hv := by
  ext x; simp only [unitaryTransvection_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  rw [smul_smul, mul_assoc a c (σ c), mul_comm c (σ c), ← mul_assoc a (σ c) c, mul_assoc (a * σ c)]
  module

theorem unitaryTransvection_apply_eq_self (B : M →ₛₗ[σ] M →ₗ[R] R) {v x : M} (a : R)
    (hv : B v v = 0) (hx : B v x = 0) : unitaryTransvection B v a hv x = x := by simp [hx]

@[simp, grind =] theorem det_unitaryTransvection (B : M →ₛₗ[σ] M →ₗ[R] R) (v : M) (a : R)
    (hv : B v v = 0) : LinearEquiv.det (unitaryTransvection B v a hv) = 1 :=
  LinearEquiv.transvection.det_eq_one _

/-- **Isometry defect**: $B(\tau_{v, a}(x), \tau_{v, a}(y)) = B(x, y) + (a + \sigma(a)) B(x, v)
B(v, y)$. -/
theorem apply_unitaryTransvection {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsSymm) {v : M} (hv : B v v = 0)
    (a : R) (x y : M) :
    B (unitaryTransvection B v a hv x) (unitaryTransvection B v a hv y) =
      B x y + (a + σ a) * B x v * B v y := by
  simp only [unitaryTransvection_apply, map_add, map_smul, map_smulₛₗ₂, LinearMap.add_apply,
    smul_eq_mul, map_mul, hv, mul_zero, add_zero, ← hB.eq v x]; ring

/-- When $a + \sigma(a) = 0$, `unitaryTransvection B v a hv ∈ B.sesqIsometryGroup`. -/
theorem unitaryTransvection_mem_sesqIsometryGroup {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsSymm)
    {v : M} (hv : B v v = 0) {a : R} (ha : a + σ a = 0) :
    unitaryTransvection B v a hv ∈ B.sesqIsometryGroup := by
  rw [mem_sesqIsometryGroup_iff, isSesqIsometry_iff]
  intro x y; rw [apply_unitaryTransvection hB hv a x y, ha, zero_mul, zero_mul, add_zero]

/-- When $a + \sigma(a) = 0$, `unitaryTransvection B v a hv ∈ B.specialSesqIsometryGroup`. -/
theorem unitaryTransvection_mem_specialSesqIsometryGroup {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsSymm)
    {v : M} (hv : B v v = 0) {a : R} (ha : a + σ a = 0) :
    unitaryTransvection B v a hv ∈ B.specialSesqIsometryGroup :=
  mem_specialSesqIsometryGroup_iff.mpr ⟨isSesqIsometry_iff.mp (mem_sesqIsometryGroup_iff.mp
    (unitaryTransvection_mem_sesqIsometryGroup hB hv ha)), det_unitaryTransvection B v a hv⟩

/-- **Conjugation law**: for $g \in B.\mathrm{sesqIsometryGroup}$, $g \tau_{v, a} g^{-1} =
\tau_{g v, a}$. -/
theorem mul_unitaryTransvection_inv {B : M →ₛₗ[σ] M →ₗ[R] R} {g : M ≃ₗ[R] M}
    (hg : g ∈ B.sesqIsometryGroup) {v : M} (hv : B v v = 0) (a : R)
    (hgv : B (g v) (g v) = 0 := by
      rw [(isSesqIsometry_iff.mp (mem_sesqIsometryGroup_iff.mp hg)) v v, hv]) :
    g * unitaryTransvection B v a hv * g⁻¹ = unitaryTransvection B (g v) a hgv := by
  apply mul_inv_eq_iff_eq_mul.mpr; ext x
  simp only [mul_apply_eq_comp, unitaryTransvection_apply, map_add, map_smul,
    (isSesqIsometry_iff.mp (mem_sesqIsometryGroup_iff.mp hg)) v x]

/-- Equivariance of unitary transvections across $\varphi : B.\mathrm{SesqIsometryEquiv}\; B'$. -/
theorem autCongr_unitaryTransvection {B : M →ₛₗ[σ] M →ₗ[R] R} {B' : M' →ₛₗ[σ] M' →ₗ[R] R}
    (φ : B.SesqIsometryEquiv B') {v : M} (hv : B v v = 0) (a : R)
    (hφv : B' (φ v) (φ v) = 0 := by rw [φ.map_app v v, hv]) :
    LinearEquiv.autCongr (φ : M ≃ₗ[R] M') (unitaryTransvection B v a hv) =
      unitaryTransvection B' (φ v) a hφv := by
  ext y
  have hφ : B' (φ v) y = B v ((φ : M ≃ₗ[R] M').symm y) := by
    conv_lhs => rw [← (φ : M ≃ₗ[R] M').apply_symm_apply y, SesqIsometryEquiv.coe_toLinearEquiv,
      φ.map_app]
  simp only [LinearEquiv.autCongr_apply_apply, unitaryTransvection_apply, map_add, map_smul,
    SesqIsometryEquiv.coe_toLinearEquiv, LinearEquiv.apply_symm_apply, hφ]
end ReflectionAndTransvection

/-! ### Section 4: Characteristic-Free Hermitian Witt Cancellation and Extension Theorem -/

section HermitianWitt
/-- Orthogonal complement dimension law for a nondegenerate $\sigma$-sesquilinear form with
involutive $\sigma$. -/
theorem finrank_add_finrank_orthogonalBilin {K V : Type*} [Field K] {σ : K →+* K}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (hσ : Function.Involutive σ)
    {B : V →ₛₗ[σ] V →ₗ[K] K} (hnd : B.Nondegenerate) (W : Submodule K V) :
    Module.finrank K W + Module.finrank K (W.orthogonalBilin B) = Module.finrank K V := by
  have _ : RingHomInvPair σ σ := ⟨RingHom.ext hσ, RingHom.ext hσ⟩
  exact Submodule.finrank_add_finrank_orthogonalBilin_sesq (σ' := σ) hnd W

variable {K V V₁ V₂ : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] {σ : K →+* K}

private lemma exists_sesqReflection_apply_eq_of_sub_ne_zero {B : V →ₛₗ[σ] V →ₗ[K] K}
    (hB : B.IsSymm) {x y : V} (hnorm : B x x = B y y) (hsub : B (x - y) (x - y) ≠ 0) :
    ∃ Φ ∈ B.sesqIsometryGroup, Φ x = y := by
  let w := x - y
  have hww : B w w = B w x + σ (B w x) := by
    simp only [w, map_sub, LinearMap.sub_apply, hB.eq y x, hB.eq x x, ← hnorm]; ring
  have hwx : B w x ≠ 0 := fun h0 ↦ hsub (by rw [hww, h0, map_zero, add_zero])
  have hlam : (B w x)⁻¹ + σ (B w x)⁻¹ = (B w x)⁻¹ * σ (B w x)⁻¹ * B w w := by
    rw [hww, map_inv₀]; field_simp [hwx, (map_ne_zero σ).mpr hwx]; ring
  refine ⟨sesqReflection B w (B w x)⁻¹ hlam, sesqReflection_mem_sesqIsometryGroup hB w _ hlam, ?_⟩
  rw [sesqReflection_apply, inv_mul_cancel₀ hwx, one_smul]; dsimp only [w]; exact sub_sub_cancel x y

private lemma exists_sesqReflection_scale_apply_eq {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.IsSymm)
    {x y : V} (hnorm : B x x = B y y) (hx : B x x ≠ 0) {c : K} (hc : σ c * c = 1)
    (hsub : B (x - c • y) (x - c • y) ≠ 0) : ∃ Φ ∈ B.sesqIsometryGroup, Φ x = y := by
  have hcy : B x x = B (c • y) (c • y) := by
    rw [map_smulₛₗ₂, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc, one_mul, hnorm]
  obtain ⟨Φ₁, hΦ₁_mem, hΦ₁⟩ := exists_sesqReflection_apply_eq_of_sub_ne_zero hB hcy hsub
  have hc0 : c ≠ 0 := right_ne_zero_of_mul (hc ▸ one_ne_zero)
  have hy : B y y ≠ 0 := hnorm ▸ hx; let lam := (1 - c⁻¹) * (B y y)⁻¹
  have hlam : lam + σ lam = lam * σ lam * B y y := by
    simp only [lam, map_mul, map_sub, map_one, map_inv₀, inv_eq_of_mul_eq_one_right hc, hB.eq y y]
    field_simp [hy, hc0]; ring
  refine ⟨sesqReflection B y lam hlam * Φ₁,
    mul_mem (sesqReflection_mem_sesqIsometryGroup hB y lam hlam) hΦ₁_mem, ?_⟩
  rw [mul_apply_eq_comp, hΦ₁, sesqReflection_apply, map_smul, smul_eq_mul,
    show (1 - c⁻¹) * (B y y)⁻¹ * (c * B y y) = c - 1 by
      rw [mul_assoc, mul_comm c (B y y), ← mul_assoc _ (B y y) c, inv_mul_cancel₀ hy, one_mul,
        sub_mul, one_mul, inv_mul_cancel₀ hc0]]
  module

/-- **Equal-nonzero-norm vector transitivity** (characteristic-free): for $\sigma$-symmetric $B$
over $K$ with involutive $\sigma \neq \mathrm{id}_K$, any $x, y$ with $B(x, x) = B(y, y) \neq 0$
are conjugate under $B.\mathrm{sesqIsometryGroup}$. -/
theorem IsSymm.exists_sesqIsometryGroup_apply_eq_of_apply_self_ne_zero
    (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id K) {B : V →ₛₗ[σ] V →ₗ[K] K}
    (hB : B.IsSymm) {x y : V} (hnorm : B x x = B y y) (hx : B x x ≠ 0) :
    ∃ Φ ∈ B.sesqIsometryGroup, Φ x = y := by
  by_cases h1 : B (x - y) (x - y) ≠ 0
  · exact exists_sesqReflection_apply_eq_of_sub_ne_zero hB hnorm h1
  push Not at h1
  obtain ⟨u, hu⟩ : ∃ u : K, σ u ≠ u := by by_contra! h; exact hσne (RingHom.ext h)
  have hu0 : u ≠ 0 := fun h0 ↦ hu (by rw [h0, map_zero])
  let c : K := σ u / u
  have hc_norm : σ c * c = 1 := by
    simp only [c, map_div₀, hσ u]; field_simp [hu0, (map_ne_zero σ).mpr hu0]
  have hc1 : c ≠ 1 := fun h ↦ hu (by simp only [c, div_eq_one_iff_eq hu0] at h; exact h)
  by_cases h2 : B (x - c • y) (x - c • y) ≠ 0
  · exact exists_sesqReflection_scale_apply_eq hB hnorm hx hc_norm h2
  push Not at h2
  have hσc_norm : σ (σ c) * σ c = 1 := by rw [hσ c, mul_comm, hc_norm]
  by_cases h3 : B (x - σ c • y) (x - σ c • y) ≠ 0
  · exact exists_sesqReflection_scale_apply_eq hB hnorm hx hσc_norm h3
  push Not at h3
  have hexp (a : K) : B (x - a • y) (x - a • y) =
      B x x - a * B x y - σ a * B y x + σ a * a * B y y := by
    simp only [map_sub, map_smulₛₗ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]; ring
  have heq1 : B x y + B y x = 2 * B x x := by
    have h1' : B (x - (1 : K) • y) (x - (1 : K) • y) = 0 := by simpa only [one_smul] using h1
    rw [hexp, map_one, one_mul, ← hnorm] at h1'; linear_combination -h1'
  have heq2 : c * B x y + σ c * B y x = 2 * B x x := by
    rw [hexp, hc_norm, one_mul, ← hnorm] at h2; linear_combination -h2
  have heq3 : σ c * B x y + c * B y x = 2 * B x x := by
    rw [hexp, hσc_norm, hσ c, one_mul, ← hnorm] at h3; linear_combination -h3
  have hdiff : c * (c + σ c - 2) = (c - 1) ^ 2 := by
    have hmul : c * σ c = 1 := mul_comm c (σ c) ▸ hc_norm; linear_combination hmul
  have hne0 : c + σ c - 2 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hdiff; exact hc1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdiff.symm))
  have hchar2 : (2 : K) = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination (heq2 + heq3) - (c + σ c) * heq1 :
      2 * B x x * (c + σ c - 2) = 0)).resolve_right hne0)).resolve_right hx
  have hyx_eq : B y x = B x y := by linear_combination heq1 + B x x * hchar2 - B x y * hchar2
  have hBxy0 : B x y = 0 := (mul_eq_zero.mp (by
    linear_combination heq2 - σ c * hyx_eq + B x x * hchar2 :
      (c + σ c) * B x y = 0)).resolve_left (by rwa [hchar2, sub_zero] at hne0)
  have hByx0 : B y x = 0 := by rw [hyx_eq, hBxy0]
  have hz_iso : B (x + y) (x + y) = 0 := by
    simp only [map_add, LinearMap.add_apply, hBxy0, hByx0, ← hnorm]
    linear_combination B x x * hchar2
  have ha : (B x x)⁻¹ + σ (B x x)⁻¹ = 0 := by
    rw [map_inv₀, hB.eq x x]; linear_combination (B x x)⁻¹ * hchar2
  refine ⟨unitaryTransvection B (x + y) (B x x)⁻¹ hz_iso,
    unitaryTransvection_mem_sesqIsometryGroup hB hz_iso ha, ?_⟩
  have h2x : x + x = 0 := by rw [← two_smul K x, hchar2, zero_smul]
  rw [unitaryTransvection_apply, map_add, LinearMap.add_apply, hByx0, add_zero,
    inv_mul_cancel₀ hx, one_smul, ← add_assoc, h2x, zero_add]

private lemma exists_sesqIsometryGroup_extend_ortho_tuple
    (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id K) :
    ∀ (m : ℕ) {U : Type*} [AddCommGroup U] [Module K U] {C : U →ₛₗ[σ] U →ₗ[K] K}
      (_hC : C.IsSymm) (v w : Fin m → U),
      C.IsOrthoᵢ v → (∀ i, C (v i) (v i) ≠ 0) → (∀ i j, C (w i) (w j) = C (v i) (v j)) →
      ∃ Φ ∈ C.sesqIsometryGroup, ∀ i, Φ (v i) = w i := by
  intro m; induction m with
  | zero => intro U _ _ C _ _ _ _ _ _; exact ⟨1, one_mem _, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro U _ _ C hC v w hv hv_ne hvw
    obtain ⟨Ψ, hΨ_mem, hΨ⟩ :=
      hC.exists_sesqIsometryGroup_apply_eq_of_apply_self_ne_zero hσ hσne (hvw 0 0).symm (hv_ne 0)
    let w' : Fin (m + 1) → U := fun i ↦ Ψ.symm (w i)
    have hΨ_iso : ∀ x y, C (Ψ.symm x) (Ψ.symm y) = C x y :=
      isSesqIsometry_iff.mp (mem_sesqIsometryGroup_iff.mp (inv_mem hΨ_mem))
    have hw'_eq0 : w' 0 = v 0 := by simp [w', ← hΨ]
    have hw'_iso (i j : Fin (m + 1)) : C (w' i) (w' j) = C (v i) (v j) := by rw [hΨ_iso, hvw]
    let W : Submodule K U := (K ∙ v 0).orthogonalBilin C
    have hc : IsCompl (K ∙ v 0) W := C.isCompl_span_singleton_orthogonalBilin (hv_ne 0)
    have hvW (i : Fin m) : v i.succ ∈ W := Submodule.mem_orthogonalBilin_span.mpr fun _ h ↦ by
      rw [Set.mem_singleton_iff.mp h]; exact hv (Fin.succ_ne_zero i).symm
    have hw'W (i : Fin m) : w' i.succ ∈ W := Submodule.mem_orthogonalBilin_span.mpr fun _ h ↦ by
      rw [Set.mem_singleton_iff.mp h, ← hw'_eq0, hw'_iso]; exact hv (Fin.succ_ne_zero i).symm
    obtain ⟨ΦW, hΦW_mem, hΦW⟩ := ih (hC.domRestrict W) (fun i ↦ ⟨v i.succ, hvW i⟩)
      (fun i ↦ ⟨w' i.succ, hw'W i⟩) (fun i j hij ↦ hv (Fin.succ_injective _ |>.ne hij))
      (fun i ↦ hv_ne i.succ) (fun i j ↦ hw'_iso i.succ j.succ)
    let E := Submodule.prodEquivOfIsCompl (K ∙ v 0) W hc
    let Φ₁ : U ≃ₗ[K] U :=
      E.symm.trans ((LinearEquiv.prodCongr (LinearEquiv.refl K (K ∙ v 0)) ΦW).trans E)
    have hE (p : (K ∙ v 0) × W) : E p = p.1.val + p.2.val := rfl
    have hΦ₁_add (u : K ∙ v 0) (w₀ : W) : Φ₁ (u.val + w₀.val) = u.val + (ΦW w₀).val := by
      rw [← hE (u, w₀)]; simp only [Φ₁, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]; rfl
    have hΦ₁_mem : Φ₁ ∈ C.sesqIsometryGroup := by
      rw [mem_sesqIsometryGroup_iff, isSesqIsometry_iff]; intro a b
      obtain ⟨⟨u₁, w₁⟩, rfl⟩ := E.surjective a; obtain ⟨⟨u₂, w₂⟩, rfl⟩ := E.surjective b
      rw [hE, hE, hΦ₁_add, hΦ₁_add]
      simp only [map_add, LinearMap.add_apply, w₂.property u₁.val u₁.property,
          (ΦW w₂).property u₁.val u₁.property,
        hC.isRefl.eq_zero (w₁.property u₂.val u₂.property), hC.isRefl.eq_zero
            ((ΦW w₁).property u₂.val u₂.property),
        add_zero, zero_add]
      congr 1; exact (isSesqIsometry_iff.mp (mem_sesqIsometryGroup_iff.mp hΦW_mem)) w₁ w₂
    refine ⟨Ψ * Φ₁, mul_mem hΨ_mem hΦ₁_mem, Fin.cases ?_ (fun j ↦ ?_)⟩
    · rw [mul_apply_eq_comp, show Φ₁ (v 0) = v 0 by
        simpa using hΦ₁_add ⟨v 0, Submodule.mem_span_singleton_self (v 0)⟩ 0]; exact hΨ
    · have hΦ₁j : Φ₁ (v j.succ) = w' j.succ := by
        simpa [congrArg Subtype.val (hΦW j)] using hΦ₁_add 0 ⟨v j.succ, hvW j⟩
      simp [mul_apply_eq_comp, hΦ₁j, w']

private lemma exists_hyperbolic_partner_sesq [FiniteDimensional K V]
    (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id K) {B : V →ₛₗ[σ] V →ₗ[K] K}
    (hB : B.IsSymm) (hnd : B.Nondegenerate) {U : Submodule K V} {u : V}
    (huU : u ∉ U) (hu_orth : u ∈ U.orthogonalBilin B) (huu : B u u = 0) :
    ∃ v : V, v ∈ U.orthogonalBilin B ∧ B u v = 1 ∧ B v v = 0 ∧ v ∉ U ⊔ (K ∙ u) := by
  have hlt : U < U ⊔ (K ∙ u) := lt_of_le_of_ne le_sup_left
    fun h ↦ huU (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
  have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
  have h1 := finrank_add_finrank_orthogonalBilin hσ hnd U
  have h2 := finrank_add_finrank_orthogonalBilin hσ hnd (U ⊔ (K ∙ u))
  have horth_lt : (U ⊔ (K ∙ u)).orthogonalBilin B < U.orthogonalBilin B :=
    lt_of_le_of_ne (Submodule.orthogonalBilin_le le_sup_left) fun h ↦ by rw [h] at h2; omega
  obtain ⟨z, hzU, hzS⟩ := not_le_iff_exists_mem_notMem.1 horth_lt.not_ge
  have huz : B u z ≠ 0 := fun huz0 ↦ hzS <| Submodule.mem_orthogonalBilin.mpr fun y hy ↦ by
    obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hq
    simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Submodule.mem_orthogonalBilin.mp hzU w hw, huz0, mul_zero, add_zero]
  let z₁ : V := (B u z)⁻¹ • z; have huz₁ : B u z₁ = 1 := by simp [z₁, inv_mul_cancel₀ huz]
  obtain ⟨c, hc⟩ := RingHom.exists_add_map_eq_of_map_eq hσ hσne (hB.eq z₁ z₁)
  let v : V := z₁ - c • u; have huv : B u v = 1 := by simp [v, huz₁, huu]
  have hvv : B v v = 0 := by
    simp only [v, map_sub, map_smul, map_smulₛₗ₂, LinearMap.sub_apply, smul_eq_mul, huz₁, huu,
      mul_zero, mul_one, sub_zero]; rw [← hB.eq u z₁, huz₁, map_one]; linear_combination -hc
  refine ⟨v, Submodule.sub_mem _ (Submodule.smul_mem _ _ hzU) (Submodule.smul_mem _ _ hu_orth),
    huv, hvv, fun hv_mem ↦ ?_⟩
  obtain ⟨w, hw, y, hy, hwy⟩ := Submodule.mem_sup.mp hv_mem
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact one_ne_zero <| huv.symm.trans <| by
    rw [← hwy, map_add, map_smul, smul_eq_mul, hB.isRefl.eq_zero
      (Submodule.mem_orthogonalBilin.mp hu_orth w hw), huu, mul_zero, add_zero]

private lemma mem_sup_sup_span_pair {U : Submodule K V} {u v x : V} :
    x ∈ U ⊔ (K ∙ u) ⊔ (K ∙ v) ↔ ∃ w ∈ U, ∃ a b : K, x = w + a • u + b • v := by
  refine ⟨fun hx ↦ ?_, fun ⟨w, hw, a, b, hx⟩ ↦ hx ▸ Submodule.add_mem_sup
    (Submodule.add_mem_sup hw (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self u)))
    (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self v))⟩
  obtain ⟨s, hs, yv, hyv, hxy⟩ := Submodule.mem_sup.mp hx
  obtain ⟨w, hw, yu, hyu, hwy⟩ := Submodule.mem_sup.mp hs
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hyu
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hyv
  exact ⟨w, hw, a, b, by rw [← hxy, ← hwy, ha, hb]⟩

private lemma radical_sup_hyperbolic_partner_eq_sesq {B : V →ₛₗ[σ] V →ₗ[K] K} (hB : B.IsSymm)
    {U : Submodule K V} {u v : V} (hu_orth : u ∈ U.orthogonalBilin B)
    (hv_orth : v ∈ U.orthogonalBilin B) (huv : B u v = 1) (huu : B u u = 0) :
    (U ⊔ (K ∙ u) ⊔ (K ∙ v)) ⊓ (U ⊔ (K ∙ u) ⊔ (K ∙ v)).orthogonalBilin B =
      U ⊓ U.orthogonalBilin B := by
  apply le_antisymm
  · rintro x ⟨hxS', hxO⟩; obtain ⟨w, hw, a, b, rfl⟩ := mem_sup_sup_span_pair.mp hxS'
    have hb0 : b = 0 := by
      have h := Submodule.mem_orthogonalBilin.mp hxO u (Submodule.mem_sup_left
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)))
      rwa [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hB.isRefl.eq_zero (Submodule.mem_orthogonalBilin.mp hu_orth w hw), huu, huv,
        mul_zero, mul_one, add_zero, zero_add] at h
    have ha0 : a = 0 := by
      have h := Submodule.mem_orthogonalBilin.mp hxO v
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
      have hvu : B v u = 1 := by rw [← hB.eq u v, huv, map_one]
      rwa [hb0, zero_smul, add_zero, map_add, map_smul, smul_eq_mul,
        hB.isRefl.eq_zero (Submodule.mem_orthogonalBilin.mp hv_orth w hw), hvu, mul_one,
        zero_add] at h
    rw [ha0, hb0, zero_smul, zero_smul, add_zero, add_zero] at hxO ⊢
    exact ⟨hw, Submodule.orthogonalBilin_le (le_sup_left.trans le_sup_left) hxO⟩
  · rintro x ⟨hxU, hxO⟩
    refine ⟨Submodule.mem_sup_left (Submodule.mem_sup_left hxU),
      Submodule.mem_orthogonalBilin.mpr fun y hy ↦ ?_⟩
    obtain ⟨w, hw, a, b, rfl⟩ := mem_sup_sup_span_pair.mp hy
    simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Submodule.mem_orthogonalBilin.mp hxO w hw,
      hB.isRefl.eq_zero (Submodule.mem_orthogonalBilin.mp hu_orth x hxU),
      hB.isRefl.eq_zero (Submodule.mem_orthogonalBilin.mp hv_orth x hxU), mul_zero, add_zero]

private lemma finrank_radical_compl_line_sesq [FiniteDimensional K V] {B : V →ₛₗ[σ] V →ₗ[K] K}
    (hB : B.IsSymm) {S : Submodule K V} {U_S : Submodule K S} {u₀ : S} (hu₀_ne : u₀ ≠ 0)
    (hu_orth : (u₀ : V) ∈ S.orthogonalBilin B) (hcompl : IsCompl (K ∙ u₀) U_S) {r : ℕ}
    (hr : finrank K ↥(S ⊓ S.orthogonalBilin B) = r + 1) :
    finrank K ↥(U_S.map S.subtype ⊓ (U_S.map S.subtype).orthogonalBilin B) = r := by
  set U := U_S.map S.subtype; set u : V := (u₀ : V)
  have hS_eq : S = (K ∙ u) ⊔ U := by
    have hmap := congrArg (Submodule.map S.subtype) hcompl.sup_eq_top
    rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype,
      Submodule.map_span, Set.image_singleton] at hmap; exact hmap.symm
  have hdisj : (K ∙ u) ⊓ (U ⊓ U.orthogonalBilin B) = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨hku, hxU, -⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hku
    obtain ⟨w, hw, hw_eq⟩ := Submodule.mem_map.mp hxU
    have hmem : c • u₀ ∈ (K ∙ u₀) ⊓ U_S := ⟨Submodule.smul_mem _ c
      (Submodule.mem_span_singleton_self u₀), (Subtype.ext hw_eq : w = c • u₀) ▸ hw⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem; exact congrArg Subtype.val hmem
  have hsup : (K ∙ u) ⊔ (U ⊓ U.orthogonalBilin B) = S ⊓ S.orthogonalBilin B := by
    apply le_antisymm
    · refine sup_le ((Submodule.span_singleton_le_iff_mem u _).mpr ⟨u₀.property, hu_orth⟩) ?_
      rintro z ⟨hzU, hzO⟩
      refine ⟨(Submodule.map_subtype_le S U_S) hzU, Submodule.mem_orthogonalBilin.mpr fun y hy ↦ ?_⟩
      rw [hS_eq] at hy; obtain ⟨ku, hku, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hku
      simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        Submodule.mem_orthogonalBilin.mp hzO w hw, hB.isRefl.eq_zero
          (Submodule.mem_orthogonalBilin.mp hu_orth z ((Submodule.map_subtype_le S U_S) hzU)),
        mul_zero, add_zero]
    · rintro z ⟨hzS, hzO⟩; rw [hS_eq] at hzS
      obtain ⟨ku, hku, w, hw, rfl⟩ := Submodule.mem_sup.mp hzS
      refine Submodule.add_mem_sup hku ⟨hw, ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hku
      exact Submodule.orthogonalBilin_le (Submodule.map_subtype_le S U_S)
        (by simpa using Submodule.sub_mem _ hzO (Submodule.smul_mem _ c hu_orth))
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ u) (U ⊓ U.orthogonalBilin B)
  rw [hsup, hdisj, finrank_bot, add_zero,
    finrank_span_singleton (fun h ↦ hu₀_ne (Subtype.ext h)), hr] at hdim; omega

private lemma exists_sesqIsometryGroup_extend_aux [FiniteDimensional K V]
    (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id K) {B : V →ₛₗ[σ] V →ₗ[K] K}
    (hB : B.IsSymm) (hnd : B.Nondegenerate) :
    ∀ (r : ℕ) (g : V →ₗ.[K] V),
      finrank K ↥(g.domain ⊓ g.domain.orthogonalBilin B) = r → Function.Injective g →
      (∀ x y : g.domain, B (g x) (g y) = B x y) →
      ∃ Φ ∈ B.sesqIsometryGroup, ∀ x : g.domain, Φ x = g x := by
  intro r; induction r with
  | zero =>
    intro g hr _ hiso
    have hSnd : (B.domRestrict₁₂ g.domain g.domain).Nondegenerate := by
      rw [(hB.domRestrict g.domain).isRefl.nondegenerate_iff_separatingLeft_sesq]
      intro ⟨x, hx⟩ hx'; rw [Submodule.mk_eq_zero]
      have hmem : x ∈ g.domain ⊓ g.domain.orthogonalBilin B :=
        ⟨hx, fun y hy ↦ by simpa using hB.isRefl.eq_zero (hx' ⟨y, hy⟩)⟩
      rwa [Submodule.finrank_eq_zero.mp hr, Submodule.mem_bot] at hmem
    obtain ⟨b, hb⟩ := (hB.domRestrict g.domain).exists_isOrthoᵢ_finBasis_of_ne_id hσne
    obtain ⟨Φ, hΦ_mem, hΦ⟩ := exists_sesqIsometryGroup_extend_ortho_tuple hσ hσne
      (finrank K g.domain) hB (fun i ↦ (b i : V)) (fun i ↦ g (b i))
      (fun i j hij ↦ hb hij) (fun i ↦ hb.not_isOrtho_basis_self_of_separatingLeft hSnd.1 i)
      (fun i j ↦ hiso (b i) (b j))
    exact ⟨Φ, hΦ_mem, fun x ↦ LinearMap.congr_fun
      (b.ext fun i ↦ by simpa using hΦ i : (Φ.toLinearMap ∘ₗ g.domain.subtype) = g.toFun) x⟩
  | succ r ih =>
    intro g hr hinj hiso; set S := g.domain
    have hrad_ne : S ⊓ S.orthogonalBilin B ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hr; omega
    obtain ⟨u, ⟨huS, hu_orth_S⟩, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrad_ne
    let u₀ : S := ⟨u, huS⟩; have hu₀_ne : u₀ ≠ 0 := fun h ↦ hu_ne (congrArg Subtype.val h)
    obtain ⟨U_S, hcompl⟩ := (K ∙ u₀).exists_isCompl
    have hu₀_not_US : u₀ ∉ U_S := fun hmem ↦ hu₀_ne <|
      Submodule.disjoint_def.mp hcompl.disjoint u₀ (Submodule.mem_span_singleton_self u₀) hmem
    have huu : B u u = 0 := Submodule.mem_orthogonalBilin.mp hu_orth_S u huS
    set U : Submodule K V := U_S.map S.subtype
    have hS_eq : S = U ⊔ (K ∙ u) := by
      have hmap := congrArg (Submodule.map S.subtype) hcompl.symm.sup_eq_top
      rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype,
        Submodule.map_span, Set.image_singleton] at hmap; exact hmap.symm
    have hu_not_U : u ∉ U := fun ⟨x, hx, hxu⟩ ↦ hu₀_not_US ((Subtype.ext hxu : x = u₀) ▸ hx)
    have hu_orth_U : u ∈ U.orthogonalBilin B :=
      Submodule.orthogonalBilin_le (Submodule.map_subtype_le S U_S) hu_orth_S
    obtain ⟨v, hvU, huv, hvv, hv_not_S⟩ :=
      exists_hyperbolic_partner_sesq hσ hσne hB hnd hu_not_U hu_orth_U huu
    rw [← hS_eq] at hv_not_S; set U' : Submodule K V := U_S.map g.toFun
    have hT_eq : LinearMap.range g.toFun = U' ⊔ (K ∙ g u₀) := by
      rw [← Submodule.map_top g.toFun, ← hcompl.symm.sup_eq_top, Submodule.map_sup,
        Submodule.map_span, Set.image_singleton]; rfl
    have hu'_not_U' : g u₀ ∉ U' := fun ⟨x, hx, hxu⟩ ↦ hu₀_not_US (hinj hxu ▸ hx)
    have hu'_orth_U' : g u₀ ∈ U'.orthogonalBilin B := by
      rw [Submodule.mem_orthogonalBilin]; rintro _ ⟨x, _, rfl⟩
      change B (g x) (g u₀) =
          0; rw [hiso]; exact Submodule.mem_orthogonalBilin.mp hu_orth_S x x.property
    obtain ⟨v', hv'U', hu'v', hv'v', hv'_not_T⟩ :=
      exists_hyperbolic_partner_sesq hσ hσne hB hnd hu'_not_U' hu'_orth_U' ((hiso u₀ u₀).trans huu)
    rw [← hT_eq] at hv'_not_T
    have hpair : ∀ s : S, B (g s) v' = B s v := fun s ↦ by
      obtain ⟨x, hx, y, hy, rfl⟩ :=
        Submodule.mem_sup.mp (hcompl.symm.sup_eq_top ▸ Submodule.mem_top (x := s))
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hgx0 := Submodule.mem_orthogonalBilin.mp hv'U' (g x) (Submodule.mem_map_of_mem hx)
      have hx0 := Submodule.mem_orthogonalBilin.mp hvU x (Submodule.mem_map_of_mem hx)
      change B (g.toFun (x + c • u₀)) v' = B ((x : V) + c • u) v
      simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearPMap.toFun_eq_coe, RingHom.id_apply, hgx0, hx0, hu'v', huv]
    let g' := g.supSpanSingleton v v' hv_not_S
    have hfin_g' : finrank K ↥(g'.domain ⊓ g'.domain.orthogonalBilin B) = r := by
      change finrank K ↥((S ⊔ (K ∙ v)) ⊓ (S ⊔ (K ∙ v)).orthogonalBilin B) = r
      rw [hS_eq, radical_sup_hyperbolic_partner_eq_sesq hB hu_orth_U hvU huv huu]
      exact finrank_radical_compl_line_sesq hB hu₀_ne hu_orth_S hcompl hr
    have hg'_iso : ∀ x y : g'.domain, B (g' x) (g' y) = B x y := fun x y ↦ by
      obtain ⟨s, c, hx, hgx⟩ := LinearPMap.exists_eq_add_smul_supSpanSingleton g v' hv_not_S x
      obtain ⟨t, d, hy, hgy⟩ := LinearPMap.exists_eq_add_smul_supSpanSingleton g v' hv_not_S y
      simp only [RingHom.id_apply] at hgx hgy; rw [hgx, hgy, hx, hy]
      have h₁ := hpair s
      have h₂ : B v' (g t) = B v t := by rw [← hB.eq (g t) v', hpair t, hB.eq t v]
      have h₃ := hiso s t
      simp only [map_add, map_smul, map_smulₛₗ₂, LinearMap.add_apply, smul_eq_mul, hvv, hv'v']
        at h₁ h₂ h₃ ⊢; rw [h₁, h₂, h₃]
    obtain ⟨Φ, hΦ_mem, hext⟩ := ih g' hfin_g'
      (LinearPMap.supSpanSingleton_injective hinj hv_not_S hv'_not_T) hg'_iso
    exact ⟨Φ, hΦ_mem, fun x ↦ (hext ⟨x, Submodule.mem_sup_left x.property⟩).trans
      (LinearPMap.supSpanSingleton_apply_mk_of_mem g v' hv_not_S x.property)⟩

/-- **Characteristic-free Hermitian Witt extension theorem (isometry-group form)**: over any field
$K$ (including char $2$) with involutive $\sigma \neq \mathrm{id}_K$, every injective
form-preserving $f : S \to_K V$ extends to $\Phi \in B.\mathrm{sesqIsometryGroup}$. -/
theorem IsSymm.exists_sesqIsometryGroup_extend [FiniteDimensional K V]
    (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id K) {B : V →ₛₗ[σ] V →ₗ[K] K}
    (hB : B.IsSymm) (hnd : B.Nondegenerate) {S : Submodule K V} (f : S →ₗ[K] V)
    (hf : Function.Injective f) (hfB : ∀ x y : S, B (f x) (f y) = B x y) :
    ∃ Φ ∈ B.sesqIsometryGroup, ∀ x : S, Φ x = f x :=
  exists_sesqIsometryGroup_extend_aux hσ hσne hB hnd _ ⟨S, f⟩ rfl hf hfB

/-- Single-space Hermitian Witt extension into `B.SesqIsometryEquiv B`. -/
theorem IsSymm.exists_sesqIsometryEquiv_extend_self [FiniteDimensional K V]
    (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id K) {B : V →ₛₗ[σ] V →ₗ[K] K}
    (hB : B.IsSymm) (hnd : B.Nondegenerate) {S : Submodule K V} (f : S →ₗ[K] V)
    (hf : Function.Injective f) (hfB : ∀ x y : S, B (f x) (f y) = B x y) :
    ∃ Φ : B.SesqIsometryEquiv B, ∀ x : S, Φ x = f x := by
  obtain ⟨Φ, hΦ_mem, hΦ⟩ := hB.exists_sesqIsometryGroup_extend hσ hσne hnd f hf hfB
  exact ⟨B.sesqIsometryGroupEquivSesqIsometryEquiv ⟨Φ, hΦ_mem⟩, fun x ↦ hΦ x⟩

/-- **Characteristic-free Hermitian Witt extension theorem (two-space form)**: if $(V_1, B_1) \simeq
(V_2, B_2)$, every injective form-preserving $f : S \to_K V_2$ extends to
$B_1.\mathrm{SesqIsometryEquiv}\; B_2$. -/
theorem IsSymm.exists_sesqIsometryEquiv_extend [FiniteDimensional K V₁]
    (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id K)
    {B₁ : V₁ →ₛₗ[σ] V₁ →ₗ[K] K} {B₂ : V₂ →ₛₗ[σ] V₂ →ₗ[K] K}
    (hB₁ : B₁.IsSymm) (hnd₁ : B₁.Nondegenerate) (hequiv : Nonempty (B₁.SesqIsometryEquiv B₂))
    {S : Submodule K V₁} (f : S →ₗ[K] V₂) (hf : Function.Injective f)
    (hfB : ∀ x y : S, B₂ (f x) (f y) = B₁ x y) :
    ∃ Φ : B₁.SesqIsometryEquiv B₂, ∀ x : S, Φ x = f x := by
  obtain ⟨e⟩ := hequiv; let e' : B₂.SesqIsometryEquiv B₁ := SesqIsometryEquiv.symm e
  obtain ⟨Ψ, hΨ⟩ := hB₁.exists_sesqIsometryEquiv_extend_self hσ hσne hnd₁
    ((e' : V₂ ≃ₗ[K] V₁).toLinearMap ∘ₗ f) ((e' : V₂ ≃ₗ[K] V₁).injective.comp hf)
    fun x y ↦ (e'.map_app (f x) (f y)).trans (hfB x y)
  refine ⟨Ψ.trans e, fun x ↦ ?_⟩; change e (Ψ x) = f x; rw [hΨ x]; exact e.apply_symm_apply (f x)

/-- Subspace isomorphism form of `IsSymm.exists_sesqIsometryGroup_extend`. -/
theorem IsSymm.exists_sesqIsometryGroup_extend_restrict [FiniteDimensional K V]
    (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id K) {B : V →ₛₗ[σ] V →ₗ[K] K}
    (hB : B.IsSymm) (hnd : B.Nondegenerate) {S T : Submodule K V}
    (e : (B.domRestrict₁₂ S S).SesqIsometryEquiv (B.domRestrict₁₂ T T)) :
    ∃ Φ ∈ B.sesqIsometryGroup, ∀ x : S, Φ x = e x :=
  hB.exists_sesqIsometryGroup_extend hσ hσne hnd (T.subtype ∘ₗ (e : S ≃ₗ[K] T).toLinearMap)
    (T.injective_subtype.comp (e : S ≃ₗ[K] T).injective) fun x y ↦ e.map_app x y

/-- Subspace isomorphism form of `IsSymm.exists_sesqIsometryEquiv_extend_self`. -/
theorem IsSymm.exists_sesqIsometryEquiv_extend_restrict [FiniteDimensional K V]
    (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id K) {B : V →ₛₗ[σ] V →ₗ[K] K}
    (hB : B.IsSymm) (hnd : B.Nondegenerate) {S T : Submodule K V}
    (e : (B.domRestrict₁₂ S S).SesqIsometryEquiv (B.domRestrict₁₂ T T)) :
    ∃ Φ : B.SesqIsometryEquiv B, ∀ x : S, Φ x = e x :=
  hB.exists_sesqIsometryEquiv_extend_self hσ hσne hnd (T.subtype ∘ₗ (e : S ≃ₗ[K] T).toLinearMap)
    (T.injective_subtype.comp (e : S ≃ₗ[K] T).injective) fun x y ↦ e.map_app x y

/-- **Equal-norm vector transitivity** (all nonzero vectors): in finite-dimensional nondegenerate
$(V, B)$ with involutive $\sigma \neq \mathrm{id}_K$, nonzero $x, y$ with $B(x, x) = B(y, y)$ are
conjugate under $B.\mathrm{sesqIsometryGroup}$. -/
theorem IsSymm.exists_sesqIsometryGroup_apply_eq [FiniteDimensional K V]
    (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id K) {B : V →ₛₗ[σ] V →ₗ[K] K}
    (hB : B.IsSymm) (hnd : B.Nondegenerate) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (hnorm : B x x = B y y) : ∃ Φ ∈ B.sesqIsometryGroup, Φ x = y := by
  let e : K ≃ₗ[K] (K ∙ x) := LinearEquiv.toSpanNonzeroSingleton K V x hx
  let f : (K ∙ x) →ₗ[K] V := LinearMap.toSpanSingleton K V y ∘ₗ e.symm.toLinearMap
  have hf_x : f ⟨x, Submodule.mem_span_singleton_self x⟩ = y := by
    have h1 : e.symm ⟨x, Submodule.mem_span_singleton_self x⟩ = 1 :=
      e.symm_apply_eq.mpr (by simp [e])
    simp [f, h1]
  have hiso : ∀ u v : K ∙ x, B (f u) (f v) = B u v := fun u v ↦ by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp u.property
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.property
    have hfu : f u = a • y := by
      rw [show u = a • ⟨x, Submodule.mem_span_singleton_self x⟩ from Subtype.ext ha.symm,
        map_smul, hf_x]
    have hfv : f v = c • y := by
      rw [show v = c • ⟨x, Submodule.mem_span_singleton_self x⟩ from Subtype.ext hc.symm,
        map_smul, hf_x]
    rw [hfu, hfv, ← ha, ← hc, map_smulₛₗ₂, map_smul, map_smulₛₗ₂, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hnorm]
  obtain ⟨Φ, hΦ_mem, hΦ⟩ := hB.exists_sesqIsometryGroup_extend hσ hσne hnd f
    (fun _ _ h ↦ e.symm.injective (smul_left_injective K hy h)) hiso
  exact ⟨Φ, hΦ_mem, (hΦ ⟨x, Submodule.mem_span_singleton_self x⟩).trans hf_x⟩

/-- **Hermitian Witt cancellation (subspace form)**: isometric $S_1, S_2 \le V$ have isometric
orthogonal complements $S_1^\perp, S_2^\perp$. -/
theorem IsSymm.nonempty_sesqIsometryEquiv_orthogonalBilin [FiniteDimensional K V]
    (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id K) {B : V →ₛₗ[σ] V →ₗ[K] K}
    (hB : B.IsSymm) (hnd : B.Nondegenerate) {S₁ S₂ : Submodule K V}
    (e : (B.domRestrict₁₂ S₁ S₁).SesqIsometryEquiv (B.domRestrict₁₂ S₂ S₂)) :
    Nonempty ((B.domRestrict₁₂ (S₁.orthogonalBilin B) (S₁.orthogonalBilin B)).SesqIsometryEquiv
      (B.domRestrict₁₂ (S₂.orthogonalBilin B) (S₂.orthogonalBilin B))) := by
  obtain ⟨Φ, hΦ_mem, hΦ⟩ := hB.exists_sesqIsometryGroup_extend_restrict hσ hσne hnd e
  have hmap : ∀ w ∈ S₁.orthogonalBilin B, Φ w ∈ S₂.orthogonalBilin B := fun w hw s₂ hs₂ ↦ by
    obtain ⟨s₁, hs₁⟩ := (e : S₁ ≃ₗ[K] S₂).surjective ⟨s₂, hs₂⟩
    have hs₂_eq : s₂ = Φ s₁.val := (congrArg Subtype.val hs₁).symm.trans (hΦ s₁).symm
    rw [hs₂_eq, (isSesqIsometry_iff.mp (mem_sesqIsometryGroup_iff.mp hΦ_mem)) s₁.val w]
    exact hw s₁.val s₁.property
  have hmap_symm : ∀ w ∈ S₂.orthogonalBilin B, Φ.symm w ∈ S₁.orthogonalBilin B :=
    fun w hw s₁ hs₁ ↦ by
      have hinv := isSesqIsometry_iff.mp (mem_sesqIsometryGroup_iff.mp (inv_mem hΦ_mem)) (Φ s₁) w
      change B (Φ.symm (Φ s₁)) (Φ.symm w) = B (Φ s₁) w at hinv
      rw [Φ.symm_apply_apply] at hinv
      rw [hinv]; refine hw (Φ s₁) ?_; rw [hΦ ⟨s₁, hs₁⟩]; exact (e ⟨s₁, hs₁⟩).property
  refine ⟨{
    toFun := fun w ↦ ⟨Φ w.val, hmap w.val w.property⟩, invFun :=
        fun w ↦ ⟨Φ.symm w.val, hmap_symm w.val w.property⟩
    left_inv := fun w ↦ Subtype.ext (Φ.symm_apply_apply w.val)
    right_inv := fun w ↦ Subtype.ext (Φ.apply_symm_apply w.val)
    map_add' := fun a b ↦ Subtype.ext (map_add Φ a.val b.val)
    map_smul' := fun c a ↦ Subtype.ext (map_smul Φ c a.val)
    map_app' := fun x y ↦
      (isSesqIsometry_iff.mp (mem_sesqIsometryGroup_iff.mp hΦ_mem)) x.val y.val }⟩

/-- **Hermitian Witt cancellation (orthogonal-sum form)**: $B_0 \perp B_1 \simeq B_0 \perp B_2$
implies $B_1 \simeq B_2$ when $B_0, B_2$ are nondegenerate. -/
theorem IsSymm.nonempty_sesqIsometryEquiv_of_sesqProd
    {V₀ : Type*} [AddCommGroup V₀] [Module K V₀]
    [FiniteDimensional K V₀] [FiniteDimensional K V₁]
    (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id K)
    {B₀ : V₀ →ₛₗ[σ] V₀ →ₗ[K] K} {B₁ : V₁ →ₛₗ[σ] V₁ →ₗ[K] K} {B₂ : V₂ →ₛₗ[σ] V₂ →ₗ[K] K}
    (hB₀ : B₀.IsSymm) (hnd₀ : B₀.Nondegenerate) (hB₂ : B₂.IsSymm) (hnd₂ : B₂.Nondegenerate)
    (hprod : Nonempty ((B₀.sesqProd B₁).SesqIsometryEquiv (B₀.sesqProd B₂))) :
    Nonempty (B₁.SesqIsometryEquiv B₂) := by
  obtain ⟨e⟩ := hprod
  let S₁ : Submodule K (V₀ × V₁) := LinearMap.range (LinearMap.inl K V₀ V₁)
  let f : S₁ →ₗ[K] (V₀ × V₂) := LinearMap.inl K V₀ V₂ ∘ₗ LinearMap.fst K V₀ V₁ ∘ₗ S₁.subtype
  have hf_inj : Function.Injective f := fun ⟨_, a₀, ha⟩ ⟨_, b₀, hb⟩ hab ↦ by
    subst ha hb; have h0 : a₀ = b₀ := congrArg Prod.fst hab; subst h0; rfl
  have hf_iso : ∀ a b : S₁, (B₀.sesqProd B₂) (f a) (f b) = (B₀.sesqProd B₁) a b := by
    rintro ⟨_, a₀, rfl⟩ ⟨_, b₀, rfl⟩; simp [f]
  have hB₁ : B₁.IsSymm := ⟨fun x y ↦ by simpa using (hB₀.sesqProd hB₂).eq (e (0, x)) (e (0, y))⟩
  have hnd₁ : B₁.Nondegenerate := by
    have hnd12 : (B₀.sesqProd B₁).Nondegenerate :=
      ⟨fun x hx ↦ (e : (V₀ × V₁) ≃ₗ[K] (V₀ × V₂)).injective (map_zero e ▸
        (hnd₀.sesqProd hnd₂).1 (e x) fun y ↦ by
          obtain ⟨z, rfl⟩ := (e : (V₀ × V₁) ≃ₗ[K] (V₀ × V₂)).surjective y; simpa using hx z),
       fun y hy ↦ (e : (V₀ × V₁) ≃ₗ[K] (V₀ × V₂)).injective (map_zero e ▸
        (hnd₀.sesqProd hnd₂).2 (e y) fun x ↦ by
          obtain ⟨z, rfl⟩ := (e : (V₀ × V₁) ≃ₗ[K] (V₀ × V₂)).surjective x; simpa using hy z)⟩
    exact ⟨fun x hx ↦ congrArg Prod.snd (hnd12.1 (0, x) fun y ↦ by simp [hx y.2]),
      fun y hy ↦ congrArg Prod.snd (hnd12.2 (0, y) fun x ↦ by simp [hy x.2])⟩
  obtain ⟨Ψ, hΨ⟩ := (hB₀.sesqProd hB₁).exists_sesqIsometryEquiv_extend hσ hσne
    (hnd₀.sesqProd hnd₁) ⟨e⟩ f hf_inj hf_iso
  let Ψ' := SesqIsometryEquiv.symm Ψ
  have hΨ_v₀ (v₀ : V₀) : Ψ (v₀, (0 : V₁)) = (v₀, (0 : V₂)) := hΨ ⟨(v₀, 0), ⟨v₀, rfl⟩⟩
  have hΨ_fst (v₁ : V₁) : (Ψ (0, v₁)).1 = 0 := hnd₀.2 _ fun v₀ ↦ by
    have hp := Ψ.map_app (v₀, (0 : V₁)) ((0 : V₀), v₁); rw [hΨ_v₀ v₀] at hp; simpa using hp
  have hΨ_symm_fst (v₂ : V₂) : (Ψ' (0, v₂)).1 = 0 := hnd₀.2 _ fun v₀ ↦ by
    have hs := (Ψ : (V₀ × V₁) ≃ₗ[K] (V₀ × V₂)).symm_apply_eq.mpr (hΨ_v₀ v₀).symm
    have hp := Ψ'.map_app (v₀, (0 : V₂)) ((0 : V₀), v₂); rw [show Ψ' _ = _ from hs] at hp
    simpa using hp
  refine ⟨{
    toFun := fun v₁ ↦ (Ψ (0, v₁)).2, invFun := fun v₂ ↦ (Ψ' (0, v₂)).2
    left_inv := fun v₁ ↦ by
      have h2 : (0, (Ψ (0, v₁)).2) = Ψ (0, v₁) := Prod.ext (hΨ_fst v₁).symm rfl
      change (Ψ' (0, (Ψ (0, v₁)).2)).2 = v₁; rw [h2]; exact congrArg Prod.snd (Ψ.symm_apply_apply _)
    right_inv := fun v₂ ↦ by
      have h1 : (0, (Ψ' (0, v₂)).2) = Ψ' (0, v₂) := Prod.ext (hΨ_symm_fst v₂).symm rfl
      change (Ψ (0, (Ψ' (0, v₂)).2)).2 = v₂; rw [h1]; exact congrArg Prod.snd (Ψ.apply_symm_apply _)
    map_add' := fun a b ↦ by
      have hab : ((0 : V₀), a + b) = (0, a) + (0, b) := by simp
      change (Ψ (0, a + b)).2 = (Ψ (0, a)).2 + (Ψ (0, b)).2; rw [hab, map_add, Prod.snd_add]
    map_smul' := fun c a ↦ by
      have hca : ((0 : V₀), c • a) = c • (0, a) := by simp
      change (Ψ (0, c • a)).2 = c • (Ψ (0, a)).2; rw [hca, map_smul]; rfl
    map_app' := fun x y ↦ by
      have hm := Ψ.map_app (0, x) (0, y)
      rw [sesqProd_apply, sesqProd_apply, hΨ_fst x, hΨ_fst y, map_zero, zero_add, zero_add] at hm
      simpa using hm }⟩
end HermitianWitt

/-! ### Section 5: Canonical `𝔽₄` Hermitian Space, `3`-Transpositions, and Witnesses -/

section CanonicalF4

private lemma f4_card_eq_four : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 two_ne_zero

private lemma f4_one_add_one : (1 + 1 : GaloisField 2 2) = 0 := by
  simpa [one_add_one_eq_two] using TauCeti.two_eq_zero_of_natCard_eq_four f4_card_eq_four

private lemma involutive_f4Frob_coe :
    Function.Involutive (iterateFrobeniusEquiv (GaloisField 2 2) 2 1 :
      GaloisField 2 2 →+* GaloisField 2 2) :=
  TauCeti.FiniteField.iterateFrobenius_involutive (K := GaloisField 2 2) (p := 2) (n := 1)
    (by simpa using f4_card_eq_four)

private lemma f4Frob_coe_ne_id :
    (iterateFrobeniusEquiv (GaloisField 2 2) 2 1 : GaloisField 2 2 →+* GaloisField 2 2) ≠
      RingHom.id (GaloisField 2 2) := fun heq ↦
  FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two.ne_id
    (RingHom.ext fun x ↦ DFunLike.congr_fun heq x)

private lemma f4Frob_mul_self_of_ne_zero {c : GaloisField 2 2} (hc : c ≠ 0) :
    c * (iterateFrobeniusEquiv (GaloisField 2 2) 2 1 : GaloisField 2 2 →+* GaloisField 2 2) c =
      1 := by
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have h3 : c ^ 3 = 1 := by
    simpa [show Fintype.card (GaloisField 2 2) = 4 from
      Nat.card_eq_fintype_card.symm.trans f4_card_eq_four] using
      FiniteField.pow_card_sub_one_eq_one c hc
  rw [RingHom.coe_coe, iterateFrobeniusEquiv_one_apply, ← pow_succ']; exact h3

private lemma commutator_eq_one_iff_mul_eq {G : Type*} [Group G] (a b : G) :
    ⁅a, b⁆ = 1 ↔ a * b = b * a := by
  rw [commutatorElement_def, mul_inv_eq_one, mul_inv_eq_iff_eq_mul, eq_comm]

private lemma unitaryTransvection_f4_sq {n : ℕ}
    (B : (Fin n → GaloisField 2 2) →ₛₗ[(iterateFrobeniusEquiv (GaloisField 2 2) 2 1 :
        GaloisField 2 2 →+* GaloisField 2 2)]
      (Fin n → GaloisField 2 2) →ₗ[GaloisField 2 2] GaloisField 2 2)
    (v : Fin n → GaloisField 2 2) (hv : B v v = 0) :
    unitaryTransvection B v 1 hv * unitaryTransvection B v 1 hv = 1 := by
  rw [unitaryTransvection_mul, f4_one_add_one, unitaryTransvection_zero_right]

/-- The **canonical $\mathbb{F}_4$ Hermitian form** $B(x, y) = \sum_{i = 0}^{n - 1} x_i^2 y_i$ on
$\mathbb{F}_4^n$, with Frobenius involution `iterateFrobeniusEquiv (GaloisField 2 2) 2 1`. -/
@[expose] noncomputable def stdHermitianFormF4 (n : ℕ) :
    (Fin n → GaloisField 2 2) →ₛₗ[(iterateFrobeniusEquiv (GaloisField 2 2) 2 1 :
        GaloisField 2 2 →+* GaloisField 2 2)]
      (Fin n → GaloisField 2 2) →ₗ[GaloisField 2 2] GaloisField 2 2 :=
  Matrix.toLinearMapₛₗ₂' (GaloisField 2 2)
    (iterateFrobeniusEquiv (GaloisField 2 2) 2 1 : GaloisField 2 2 →+* GaloisField 2 2)
    (RingHom.id (GaloisField 2 2)) 1

theorem stdHermitianFormF4_def (n : ℕ) :
    stdHermitianFormF4 n = Matrix.toLinearMapₛₗ₂' (GaloisField 2 2)
      (iterateFrobeniusEquiv (GaloisField 2 2) 2 1 : GaloisField 2 2 →+* GaloisField 2 2)
      (RingHom.id (GaloisField 2 2)) 1 := rfl

@[simp, grind =] theorem stdHermitianFormF4_apply (n : ℕ) (x y : Fin n → GaloisField 2 2) :
    stdHermitianFormF4 n x y =
      ∑ i : Fin n, (iterateFrobeniusEquiv (GaloisField 2 2) 2 1) (x i) * y i := by
  simp [stdHermitianFormF4, Matrix.toLinearMapₛₗ₂'_apply, Matrix.one_apply]

theorem isSymm_stdHermitianFormF4 (n : ℕ) : (stdHermitianFormF4 n).IsSymm where
  eq x y := by
    simp only [stdHermitianFormF4_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (iterateFrobeniusEquiv (GaloisField 2 2) 2 1 : GaloisField 2 2 →+* GaloisField 2 2)
        ((iterateFrobeniusEquiv (GaloisField 2 2) 2 1) (x i)) = x i from
      involutive_f4Frob_coe (x i), mul_comm]; rfl

theorem nondegenerate_stdHermitianFormF4 (n : ℕ) : (stdHermitianFormF4 n).Nondegenerate := by
  rw [(isSymm_stdHermitianFormF4 n).isRefl.nondegenerate_iff_separatingLeft_sesq]
  intro x hx; ext i; have hi := hx (Pi.single i 1)
  simp only [stdHermitianFormF4_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
  exact (iterateFrobeniusEquiv (GaloisField 2 2) 2 1).injective (hi.trans (map_zero _).symm)

theorem unitaryTransvection_stdHermitianFormF4_mem_specialSesqIsometryGroup {n : ℕ}
    {v : Fin n → GaloisField 2 2} (hv : stdHermitianFormF4 n v v = 0) :
    unitaryTransvection (stdHermitianFormF4 n) v 1 hv ∈
      (stdHermitianFormF4 n).specialSesqIsometryGroup :=
  unitaryTransvection_mem_specialSesqIsometryGroup (isSymm_stdHermitianFormF4 n) hv
    (by simpa [map_one] using f4_one_add_one)

theorem unitaryTransvection_stdHermitianFormF4_smul {n : ℕ}
    {v : Fin n → GaloisField 2 2} (hv : stdHermitianFormF4 n v v = 0)
    {c : GaloisField 2 2} (hc : c ≠ 0)
    (hcv : stdHermitianFormF4 n (c • v) (c • v) = 0 := by simp [map_smulₛₗ, hv]) :
    unitaryTransvection (stdHermitianFormF4 n) (c • v) 1 hcv =
      unitaryTransvection (stdHermitianFormF4 n) v 1 hv := by
  rw [unitaryTransvection_smul_left (stdHermitianFormF4 n) c v 1 hv hcv, one_mul,
    f4Frob_mul_self_of_ne_zero hc]

/-- Every parameter-$1$ unitary transvection along a nonzero isotropic vector has exact order
$2$. -/
theorem orderOf_unitaryTransvection_stdHermitianFormF4 {n : ℕ}
    {v : Fin n → GaloisField 2 2} (hv0 : v ≠ 0) (hv : stdHermitianFormF4 n v v = 0) :
    orderOf (unitaryTransvection (stdHermitianFormF4 n) v 1 hv) = 2 := by
  let t := unitaryTransvection (stdHermitianFormF4 n) v 1 hv
  have ht2 : t ^ 2 = 1 := by rw [sq, unitaryTransvection_f4_sq]
  have ht1 : t ≠ 1 := fun h1 ↦ by
    obtain ⟨x, hx⟩ : ∃ x, stdHermitianFormF4 n v x ≠ 0 := by
      by_contra! hall; exact hv0 ((nondegenerate_stdHermitianFormF4 n).1 v hall)
    have heq := DFunLike.congr_fun h1 x
    simp only [t, unitaryTransvection_apply, one_mul, FunLike.coe_one_eq_id, id_eq, add_eq_left,
      smul_eq_zero] at heq
    exact hv0 (heq.resolve_left hx)
  exact (orderOf_eq_iff (by decide)).mpr ⟨ht2, fun m hm0 hm2 ↦ by
    obtain rfl : m = 1 := by omega
    simpa using ht1⟩

/-- Over $\mathbb{F}_4$, $\tau_{v, 1} = \tau_{u, 1}$ iff $\mathrm{span}\{v\} =
\mathrm{span}\{u\}$ (for nonzero isotropic $v, u$). -/
theorem unitaryTransvection_stdHermitianFormF4_eq_iff {n : ℕ}
    {v u : Fin n → GaloisField 2 2} (hv0 : v ≠ 0) (hu0 : u ≠ 0)
    (hv : stdHermitianFormF4 n v v = 0) (hu : stdHermitianFormF4 n u u = 0) :
    unitaryTransvection (stdHermitianFormF4 n) v 1 hv =
        unitaryTransvection (stdHermitianFormF4 n) u 1 hu ↔
      Submodule.span (GaloisField 2 2) {v} = Submodule.span (GaloisField 2 2) {u} := by
  constructor
  · intro heq
    obtain ⟨x, hx⟩ : ∃ x, stdHermitianFormF4 n u x ≠ 0 := by
      by_contra! hall; exact hu0 ((nondegenerate_stdHermitianFormF4 n).1 u hall)
    have hx_eq := DFunLike.congr_fun heq x
    simp only [unitaryTransvection_apply, one_mul, add_right_inj] at hx_eq
    have huv_span : u ∈ Submodule.span (GaloisField 2 2) {v} := by
      rw [show u = ((stdHermitianFormF4 n u x)⁻¹ * stdHermitianFormF4 n v x) • v by
        rw [mul_smul, hx_eq, smul_smul, inv_mul_cancel₀ hx, one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    exact (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huv_span))
      (by rw [finrank_span_singleton hu0, finrank_span_singleton hv0])).symm
  · intro hspan
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_span_singleton_self u)
    exact (unitaryTransvection_stdHermitianFormF4_smul hv (fun hc0 ↦ hu0 (by simp [hc0])) hu).symm

/-- **Commutator criterion**: $[\tau_{v, 1}, \tau_{u, 1}] = 1 \iff B(v, u) = 0$. -/
theorem commutator_unitaryTransvection_stdHermitianFormF4_eq_one_iff {n : ℕ}
    {v u : Fin n → GaloisField 2 2} (hv : stdHermitianFormF4 n v v = 0)
    (hu : stdHermitianFormF4 n u u = 0) :
    ⁅unitaryTransvection (stdHermitianFormF4 n) v 1 hv,
        unitaryTransvection (stdHermitianFormF4 n) u 1 hu⁆ = 1 ↔
      stdHermitianFormF4 n v u = 0 := by
  let tv := unitaryTransvection (stdHermitianFormF4 n) v 1 hv
  let tu := unitaryTransvection (stdHermitianFormF4 n) u 1 hu
  rw [commutator_eq_one_iff_mul_eq]
  have hdiff (x : Fin n → GaloisField 2 2) :
      (tv * tu) x - (tu * tv) x =
        (stdHermitianFormF4 n u x * stdHermitianFormF4 n v u) • v -
          (stdHermitianFormF4 n v x * stdHermitianFormF4 n u v) • u := by
    simp only [tv, tu, mul_apply_eq_comp, unitaryTransvection_apply, one_mul, map_add, map_smul]
    module
  constructor
  · intro hcomm
    by_cases hv0 : v = 0; · simp [hv0]
    by_cases hu0 : u = 0; · simp [hu0]
    by_cases hdep : u ∈ Submodule.span (GaloisField 2 2) {v}
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hdep; simp [hv]
    have hli : LinearIndependent (GaloisField 2 2) ![v, u] :=
      (LinearIndependent.pair_iff' hv0).mpr fun c hc ↦ hdep <|
        hc ▸ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)
    obtain ⟨x, hx⟩ : ∃ x, stdHermitianFormF4 n u x ≠ 0 := by
      by_contra! hall; exact hu0 ((nondegenerate_stdHermitianFormF4 n).1 u hall)
    have h0 : (stdHermitianFormF4 n u x * stdHermitianFormF4 n v u) • v +
        (-(stdHermitianFormF4 n v x * stdHermitianFormF4 n u v)) • u = 0 := by
      rw [neg_smul, ← sub_eq_add_neg, ← hdiff x, hcomm, sub_self]
    exact (mul_eq_zero.mp (LinearIndependent.pair_iff.mp hli _ _ h0).1).resolve_left hx
  · intro hvu0
    have huv0 : stdHermitianFormF4 n u v = 0 := (isSymm_stdHermitianFormF4 n).isRefl v u hvu0
    ext x; have h := hdiff x
    rw [hvu0, huv0, mul_zero, mul_zero, zero_smul, zero_smul, sub_self, sub_eq_zero] at h
    exact congrFun h _

/-- When isotropic $v, u$ satisfy $B(v, u) \neq 0$, $\tau_{v, 1} \tau_{u, 1}$ has exact order $3$.
-/
theorem orderOf_unitaryTransvection_stdHermitianFormF4_mul_eq_three {n : ℕ}
    {v u : Fin n → GaloisField 2 2} (hv : stdHermitianFormF4 n v v = 0)
    (hu : stdHermitianFormF4 n u u = 0) (hvu : stdHermitianFormF4 n v u ≠ 0) :
    orderOf (unitaryTransvection (stdHermitianFormF4 n) v 1 hv *
      unitaryTransvection (stdHermitianFormF4 n) u 1 hu) = 3 := by
  let tv := unitaryTransvection (stdHermitianFormF4 n) v 1 hv
  let tu := unitaryTransvection (stdHermitianFormF4 n) u 1 hu
  let α := stdHermitianFormF4 n v u
  let σ : GaloisField 2 2 →+* GaloisField 2 2 := iterateFrobeniusEquiv (GaloisField 2 2) 2 1
  have huv : stdHermitianFormF4 n u v = σ α := ((isSymm_stdHermitianFormF4 n).eq v u).symm
  have hα3 : σ α * α = 1 := mul_comm α (σ α) ▸ f4Frob_mul_self_of_ne_zero hvu
  have h2_f4 : (2 : GaloisField 2 2) = 0 := by simpa [one_add_one_eq_two] using f4_one_add_one
  have hpow3 : (tv * tu) ^ 3 = 1 := by
    rw [pow_succ, pow_two]; ext x
    let p := stdHermitianFormF4 n u x; let q := stdHermitianFormF4 n v x
    have hstep (y : Fin n → GaloisField 2 2) : (tv * tu) y = y + stdHermitianFormF4 n u y • u +
        (stdHermitianFormF4 n v y + stdHermitianFormF4 n u y * α) • v := by
      simp only [tv, tu, mul_apply_eq_comp, unitaryTransvection_apply, one_mul, map_add, map_smul]
      module
    have hu_step (y : Fin n → GaloisField 2 2) :
        stdHermitianFormF4 n u ((tv * tu) y) = stdHermitianFormF4 n v y * σ α := by
      rw [hstep y, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hu, mul_zero,
        add_zero, huv]; linear_combination stdHermitianFormF4 n u y * (h2_f4 + hα3)
    have hv_step (y : Fin n → GaloisField 2 2) : stdHermitianFormF4 n v ((tv * tu) y) =
        stdHermitianFormF4 n v y + stdHermitianFormF4 n u y * α := by
      rw [hstep y, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hv, mul_zero,
        add_zero]
    have hu1 := hu_step x; have hv1 := hv_step x
    have hu2 := hu_step ((tv * tu) x); have hv2 := hv_step ((tv * tu) x)
    have h2 : (tv * tu) ((tv * tu) x) = x + (p + q * σ α) • u + q • v := by
      rw [hstep ((tv * tu) x), hu1, hv1, hstep x]
      have hid : (q + p * α) + (q + p * α + q * σ α * α) = q := by
        linear_combination (q + p * α) * h2_f4 + q * hα3
      rw [show x + p • u + (q + p * α) • v + (q * σ α) • u + (q + p * α + q * σ α * α) • v =
        x + (p + q * σ α) • u + ((q + p * α) + (q + p * α + q * σ α * α)) • v by module, hid]
    have h3 : (tv * tu) ((tv * tu) ((tv * tu) x)) = x := by
      rw [hstep ((tv * tu) ((tv * tu) x)), hu2, hv2, hu1, hv1, h2]
      have hid_u : (p + q * σ α) + (q + p * α) * σ α = 0 := by
        linear_combination (p + q * σ α) * h2_f4 + p * hα3
      have hid_v : q + (q + p * α + q * σ α * α + (q + p * α) * σ α * α) = 0 := by
        linear_combination q * hα3 + (q + p * α) * hα3 + (2 * q + p * α) * h2_f4
      rw [show x + (p + q * σ α) • u + q • v + ((q + p * α) * σ α) • u +
          (q + p * α + q * σ α * α + (q + p * α) * σ α * α) • v =
        x + ((p + q * σ α) + (q + p * α) * σ α) • u +
          (q + (q + p * α + q * σ α * α + (q + p * α) * σ α * α)) • v by module,
        hid_u, hid_v, zero_smul, zero_smul, add_zero, add_zero]
    exact congrFun h3 _
  have hne1 : tv * tu ≠ 1 := fun h1 ↦ hvu <|
    (commutator_unitaryTransvection_stdHermitianFormF4_eq_one_iff hv hu).mp <| by
      have hsq : tv = tu := calc
        tv = (tv * tu) * tu := by rw [mul_assoc, unitaryTransvection_f4_sq, mul_one]
        _ = tu := by rw [h1, one_mul]
      change ⁅tv, tu⁆ = 1; rw [commutator_eq_one_iff_mul_eq, hsq]
  have hdiv : orderOf (tv * tu) ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hpow3
  have hne_one : orderOf (tv * tu) ≠ 1 := fun h1 ↦ hne1 (orderOf_eq_one_iff.mp h1)
  have hne_two : orderOf (tv * tu) ≠ 2 := fun h2 ↦ by
    have hd : 2 ∣ 3 := h2 ▸ hdiv; revert hd; decide
  have hpos : 0 < orderOf (tv * tu) := Nat.pos_of_dvd_of_pos hdiv (by decide)
  have hle : orderOf (tv * tu) ≤ 3 := Nat.le_of_dvd (by decide) hdiv
  change orderOf (tv * tu) = 3; omega

/-- **$3$-transposition property over $\mathbb{F}_4$**: for any isotropic $v, u$ in
`stdHermitianFormF4 n`, $0 < \mathrm{orderOf}(\tau_{v, 1} \tau_{u, 1}) \le 3$. -/
theorem orderOf_unitaryTransvection_stdHermitianFormF4_mul_pos_and_le_three {n : ℕ}
    {v u : Fin n → GaloisField 2 2} (hv : stdHermitianFormF4 n v v = 0)
    (hu : stdHermitianFormF4 n u u = 0) :
    0 < orderOf (unitaryTransvection (stdHermitianFormF4 n) v 1 hv *
      unitaryTransvection (stdHermitianFormF4 n) u 1 hu) ∧
    orderOf (unitaryTransvection (stdHermitianFormF4 n) v 1 hv *
      unitaryTransvection (stdHermitianFormF4 n) u 1 hu) ≤ 3 := by
  by_cases hvu : stdHermitianFormF4 n v u = 0
  · let tv := unitaryTransvection (stdHermitianFormF4 n) v 1 hv
    let tu := unitaryTransvection (stdHermitianFormF4 n) u 1 hu
    have hcomm : tv * tu = tu * tv := (commutator_eq_one_iff_mul_eq tv tu).mp
      ((commutator_unitaryTransvection_stdHermitianFormF4_eq_one_iff hv hu).mpr hvu)
    have hpow2 : (tv * tu) ^ 2 = 1 := by
      calc (tv * tu) ^ 2 = tv * (tu * tv) * tu := by rw [sq]; group
        _ = tv * (tv * tu) * tu := by rw [hcomm]
        _ = (tv * tv) * (tu * tu) := by group
        _ = 1 := by rw [unitaryTransvection_f4_sq, unitaryTransvection_f4_sq, mul_one]
    have hdiv : orderOf (tv * tu) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hpow2
    exact ⟨Nat.pos_of_dvd_of_pos hdiv (by decide),
      (Nat.le_of_dvd (by decide) hdiv).trans (by decide)⟩
  · rw [orderOf_unitaryTransvection_stdHermitianFormF4_mul_eq_three hv hu hvu]; decide

/-! ### Concrete `Fin 2`, `Fin 3`, `Fin 4`, and Characteristic-`2` Sharpness Witnesses -/

/-- **Concrete `Fin 2` witness over $\mathbb{F}_4$**: $v = (1, 1)$ and $u = (1, \omega)$ give
order-$2$ unitary transvections with $\tau_{\omega v, 1} = \tau_{v, 1}$, $[\tau_{v, 1}, \tau_{u, 1}]
\neq 1$, and $\mathrm{orderOf}(\tau_{v, 1} \tau_{u, 1}) = 3$. -/
theorem exists_stdHermitianFormF4_fin_two_witness :
    ∃ (v u : Fin 2 → GaloisField 2 2) (hv : stdHermitianFormF4 2 v v = 0)
      (hu : stdHermitianFormF4 2 u u = 0) (ω : GaloisField 2 2),
      ω ≠ 0 ∧ v ≠ 0 ∧ u ≠ 0 ∧
      unitaryTransvection (stdHermitianFormF4 2) v 1 hv ∈
        (stdHermitianFormF4 2).specialSesqIsometryGroup ∧
      unitaryTransvection (stdHermitianFormF4 2) (ω • v) 1 (by simp [map_smulₛₗ, hv]) =
        unitaryTransvection (stdHermitianFormF4 2) v 1 hv ∧
      orderOf (unitaryTransvection (stdHermitianFormF4 2) v 1 hv) = 2 ∧
      ⁅unitaryTransvection (stdHermitianFormF4 2) v 1 hv,
        unitaryTransvection (stdHermitianFormF4 2) u 1 hu⁆ ≠ 1 ∧
      orderOf (unitaryTransvection (stdHermitianFormF4 2) v 1 hv *
        unitaryTransvection (stdHermitianFormF4 2) u 1 hu) = 3 := by
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four f4_card_eq_four
  have ⟨hω0, hω1⟩ :=
    (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four f4_card_eq_four).mp hω
  let v : Fin 2 → GaloisField 2 2 := ![1, 1]; let u : Fin 2 → GaloisField 2 2 := ![1, ω]
  have hv : stdHermitianFormF4 2 v v = 0 := by simp [v, Fin.sum_univ_two, f4_one_add_one]
  have hu : stdHermitianFormF4 2 u u = 0 := by
    simp only [stdHermitianFormF4_apply, Fin.sum_univ_two, u, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_one, one_mul]
    rw [show (iterateFrobeniusEquiv (GaloisField 2 2) 2 1) ω * ω = 1 from by
      rw [mul_comm]; exact f4Frob_mul_self_of_ne_zero hω0]; exact f4_one_add_one
  have hvu : stdHermitianFormF4 2 v u ≠ 0 := by
    simp only [stdHermitianFormF4_apply, Fin.sum_univ_two, v, u, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_one, one_mul]
    exact fun h0 ↦ hω1 (add_left_cancel (h0.trans f4_one_add_one.symm))
  refine ⟨v, u, hv, hu, ω, hω0, fun h0 ↦ one_ne_zero (congrFun h0 0),
    fun h0 ↦ one_ne_zero (congrFun h0 0),
    unitaryTransvection_stdHermitianFormF4_mem_specialSesqIsometryGroup hv,
    unitaryTransvection_stdHermitianFormF4_smul hv hω0,
    orderOf_unitaryTransvection_stdHermitianFormF4 (fun h0 ↦ one_ne_zero (congrFun h0 0)) hv,
    fun hc ↦ hvu ((commutator_unitaryTransvection_stdHermitianFormF4_eq_one_iff hv hu).mp hc),
    orderOf_unitaryTransvection_stdHermitianFormF4_mul_eq_three hv hu hvu⟩

/-- **Concrete `Fin 3` witness over $\mathbb{F}_4$**: $v = (1, 1, 0)$ and $u = (1, 0, 1)$ give
order-$2$ transvections of product order $3$, $\tau_{v, 1}$ fixes $w = (0, 0, 1)$, and Witt
extension sends $v \mapsto u$. -/
theorem exists_stdHermitianFormF4_fin_three_witness :
    ∃ (v u w : Fin 3 → GaloisField 2 2) (hv : stdHermitianFormF4 3 v v = 0)
      (hu : stdHermitianFormF4 3 u u = 0),
      v ≠ 0 ∧ u ≠ 0 ∧ stdHermitianFormF4 3 w w ≠ 0 ∧
      unitaryTransvection (stdHermitianFormF4 3) v 1 hv w = w ∧
      orderOf (unitaryTransvection (stdHermitianFormF4 3) v 1 hv) = 2 ∧
      orderOf (unitaryTransvection (stdHermitianFormF4 3) v 1 hv *
        unitaryTransvection (stdHermitianFormF4 3) u 1 hu) = 3 ∧
      (∃ Φ ∈ (stdHermitianFormF4 3).sesqIsometryGroup, Φ v = u) := by
  let v : Fin 3 → GaloisField 2 2 := ![1, 1, 0]; let u : Fin 3 → GaloisField 2 2 := ![1, 0, 1]
  let w : Fin 3 → GaloisField 2 2 := ![0, 0, 1]
  have hv : stdHermitianFormF4 3 v v = 0 := by simp [v, Fin.sum_univ_three, f4_one_add_one]
  have hu : stdHermitianFormF4 3 u u = 0 := by simp [u, Fin.sum_univ_three, f4_one_add_one]
  have hv0 : v ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hu0 : u ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  exact ⟨v, u, w, hv, hu, hv0, hu0, by simp [w, Fin.sum_univ_three],
    unitaryTransvection_apply_eq_self _ 1 hv (by simp [v, w, Fin.sum_univ_three]),
    orderOf_unitaryTransvection_stdHermitianFormF4 hv0 hv,
    orderOf_unitaryTransvection_stdHermitianFormF4_mul_eq_three hv hu
      (by simp [v, u, Fin.sum_univ_three]),
    (isSymm_stdHermitianFormF4 3).exists_sesqIsometryGroup_apply_eq involutive_f4Frob_coe
      f4Frob_coe_ne_id (nondegenerate_stdHermitianFormF4 3) hv0 hu0 (hv.trans hu.symm)⟩

/-- **Concrete `Fin 4` commuting witness over $\mathbb{F}_4$**: non-collinear orthogonal isotropic
$v_1 = (1, 1, 0, 0)$ and $v_2 = (0, 0, 1, 1)$ give distinct commuting transvections of product
order $2$. -/
theorem exists_stdHermitianFormF4_fin_four_commuting_witness :
    ∃ (v₁ v₂ : Fin 4 → GaloisField 2 2) (hv₁ : stdHermitianFormF4 4 v₁ v₁ = 0)
      (hv₂ : stdHermitianFormF4 4 v₂ v₂ = 0),
      v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
      Submodule.span (GaloisField 2 2) {v₁} ≠ Submodule.span (GaloisField 2 2) {v₂} ∧
      unitaryTransvection (stdHermitianFormF4 4) v₁ 1 hv₁ ≠
        unitaryTransvection (stdHermitianFormF4 4) v₂ 1 hv₂ ∧
      ⁅unitaryTransvection (stdHermitianFormF4 4) v₁ 1 hv₁,
        unitaryTransvection (stdHermitianFormF4 4) v₂ 1 hv₂⁆ = 1 ∧
      orderOf (unitaryTransvection (stdHermitianFormF4 4) v₁ 1 hv₁ *
        unitaryTransvection (stdHermitianFormF4 4) v₂ 1 hv₂) = 2 := by
  let v₁ : Fin 4 → GaloisField 2 2 := ![1, 1, 0, 0]
  let v₂ : Fin 4 → GaloisField 2 2 := ![0, 0, 1, 1]
  have hv₁ : stdHermitianFormF4 4 v₁ v₁ = 0 := by simp [v₁, Fin.sum_univ_four, f4_one_add_one]
  have hv₂ : stdHermitianFormF4 4 v₂ v₂ = 0 := by simp [v₂, Fin.sum_univ_four, f4_one_add_one]
  have hv₁0 : v₁ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hv₂0 : v₂ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 2)
  have hne_span :
      Submodule.span (GaloisField 2 2) {v₁} ≠ Submodule.span (GaloisField 2 2) {v₂} := by
    intro hsp
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsp ▸ Submodule.mem_span_singleton_self v₂)
    have h2 : c * v₁ 2 = v₂ 2 := congrFun hc 2; simp [v₁, v₂] at h2
  have hne_trans : unitaryTransvection (stdHermitianFormF4 4) v₁ 1 hv₁ ≠
      unitaryTransvection (stdHermitianFormF4 4) v₂ 1 hv₂ :=
    mt (unitaryTransvection_stdHermitianFormF4_eq_iff hv₁0 hv₂0 hv₁ hv₂).mp hne_span
  have hcomm := (commutator_unitaryTransvection_stdHermitianFormF4_eq_one_iff hv₁ hv₂).mpr
    (by simp [v₁, v₂, Fin.sum_univ_four])
  let t₁ := unitaryTransvection (stdHermitianFormF4 4) v₁ 1 hv₁
  let t₂ := unitaryTransvection (stdHermitianFormF4 4) v₂ 1 hv₂
  have hcomm' : t₁ * t₂ = t₂ * t₁ := (commutator_eq_one_iff_mul_eq t₁ t₂).mp hcomm
  have hpow2 : (t₁ * t₂) ^ 2 = 1 := by
    calc (t₁ * t₂) ^ 2 = t₁ * (t₂ * t₁) * t₂ := by rw [sq]; group
      _ = t₁ * (t₁ * t₂) * t₂ := by rw [hcomm']
      _ = (t₁ * t₁) * (t₂ * t₂) := by group
      _ = 1 := by rw [unitaryTransvection_f4_sq, unitaryTransvection_f4_sq, mul_one]
  have hne1 : t₁ * t₂ ≠ 1 := fun h1 ↦ hne_trans <| calc
    t₁ = (t₁ * t₂) * t₂ := by rw [mul_assoc, unitaryTransvection_f4_sq, mul_one]
    _ = t₂ := by rw [h1, one_mul]
  have hdiv : orderOf (t₁ * t₂) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hpow2
  have hpos : 0 < orderOf (t₁ * t₂) := Nat.pos_of_dvd_of_pos hdiv (by decide)
  have hle : orderOf (t₁ * t₂) ≤ 2 := Nat.le_of_dvd (by decide) hdiv
  have hne1' : orderOf (t₁ * t₂) ≠ 1 := fun h1 ↦ hne1 (orderOf_eq_one_iff.mp h1)
  exact ⟨v₁, v₂, hv₁, hv₂, hv₁0, hv₂0, hne_span, hne_trans, hcomm,
    by change orderOf (t₁ * t₂) = 2; omega⟩

/-- **Characteristic-$2$ sharpness witness for $\sigma \neq \mathrm{id}_K$**: for the dot-product
bilinear form on $\mathbb{F}_2^3$ ($\sigma = \mathrm{id}_{\mathbb{F}_2}$), $(1, 0, 0)$ and
$(1, 1, 1)$ have equal norm $1$ yet are not conjugate in `sesqIsometryGroup`, contrasting with
`stdHermitianFormF4 3` where Hermitian Witt transitivity holds. -/
theorem exists_char_two_sharpness_witness :
    let B₂ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      Matrix.toLinearMap₂' (ZMod 2) 1
    B₂ ![1, 0, 0] ![1, 0, 0] = B₂ ![1, 1, 1] ![1, 1, 1] ∧
      (¬ ∃ Φ ∈ B₂.sesqIsometryGroup, Φ ![1, 0, 0] = ![1, 1, 1]) ∧
      (stdHermitianFormF4 3 ![1, 0, 0] ![1, 0, 0] =
        stdHermitianFormF4 3 ![1, 1, 1] ![1, 1, 1] ∧
      ∃ Φ ∈ (stdHermitianFormF4 3).sesqIsometryGroup, Φ ![1, 0, 0] = ![1, 1, 1]) := by
  intro B₂
  have hB₂_apply (x y : Fin 3 → ZMod 2) : B₂ x y = ∑ i : Fin 3, x i * y i := by
    simp [B₂, Matrix.toLinearMap₂'_apply, Matrix.one_apply]
  have h3_zmod : (1 + 1 + 1 : ZMod 2) = 1 := by decide
  have h3_f4 : (1 + 1 + 1 : GaloisField 2 2) = 1 := by rw [f4_one_add_one, zero_add]
  refine ⟨by simp [hB₂_apply, Fin.sum_univ_three, h3_zmod], ?_,
    by simp [Fin.sum_univ_three, h3_f4], ?_⟩
  · rintro ⟨Φ, hΦ_mem, hΦ⟩
    have hΦ_iso := isSesqIsometry_iff.mp (mem_sesqIsometryGroup_iff.mp hΦ_mem)
    have h0 : B₂ (Φ ![1, 0, 0]) (Φ ![0, 1, 0]) = 0 :=
      (hΦ_iso ![1, 0, 0] ![0, 1, 0]).trans (by simp [hB₂_apply, Fin.sum_univ_three])
    have h1 : B₂ (Φ ![0, 1, 0]) (Φ ![0, 1, 0]) = 1 :=
      (hΦ_iso ![0, 1, 0] ![0, 1, 0]).trans (by simp [hB₂_apply, Fin.sum_univ_three])
    rw [hΦ] at h0
    simp only [hB₂_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, one_mul] at h0 h1
    have hsq (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl
    rw [hsq, hsq, hsq, h0] at h1; exact zero_ne_one h1
  · exact (isSymm_stdHermitianFormF4 3).exists_sesqIsometryGroup_apply_eq involutive_f4Frob_coe
      f4Frob_coe_ne_id (nondegenerate_stdHermitianFormF4 3)
      (fun h ↦ one_ne_zero (congrFun h 0)) (fun h ↦ one_ne_zero (congrFun h 0))
      (by simp [Fin.sum_univ_three, h3_f4])

end CanonicalF4

end LinearMap

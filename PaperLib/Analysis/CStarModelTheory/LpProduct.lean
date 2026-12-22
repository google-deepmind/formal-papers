module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.RealImaginaryPart

/-!
# Bounded $\ell^\infty$-Products of Unital C*-Algebras

This module defines `CStarAlgebra.CStarLpProduct`, a diamond-free type synonym for the
$\ell^\infty$-product $\prod_{i \in I}^{\ell^\infty} A_i$ of an arbitrary indexed family of unital
C*-algebras $A : I \to \mathrm{Type}^*$. Unlike Mathlib's `NormedRing (lp A ∞)` instance in
`Mathlib.Analysis.CStarAlgebra.lpSpace`, which requires `[∀ i, Nontrivial (A i)]` via
`NormOneClass`, `CStarLpProduct A` carries a full unital `CStarAlgebra` (and `CommCStarAlgebra`
when each $A_i$ is commutative) structure for every family of unital C*-algebras, including
families with trivial factors.

## Main declarations

- `CStarAlgebra.CStarLpProduct`: diamond-free type synonym for `lp A ∞` for any family of unital
  C*-algebras.
- `CStarAlgebra.CStarLpProduct.toLp`, `CStarAlgebra.CStarLpProduct.ofLp`,
  `CStarAlgebra.CStarLpProduct.toLpLi`: canonical equivalences and $\mathbb{C}$-linear isometry
  equivalence with `lp A ∞`.
- `CStarAlgebra.CStarLpProduct.instCStarAlgebra`,
  `CStarAlgebra.CStarLpProduct.instCommCStarAlgebra`: unital (commutative) C*-algebra structures
  on `CStarLpProduct A` without nontriviality hypotheses.
- `CStarAlgebra.CStarLpProduct.ofFun`: constructor from uniformly bounded dependent families.
- `CStarAlgebra.CStarLpProduct.projStarAlgHom`: coordinate projection
  $\prod_{i \in I}^{\ell^\infty} A_i \to A_i$, proved surjective in
  `CStarAlgebra.CStarLpProduct.projStarAlgHom_surjective`.
- `CStarAlgebra.CStarLpProduct.diagStarAlgHom`: diagonal embedding
  $A \to \prod_{i \in I}^{\ell^\infty} A$, proved isometric for nonempty $I$ in
  `CStarAlgebra.CStarLpProduct.diagStarAlgHom_isometry`.
- `CStarAlgebra.CStarLpProduct.prodStarAlgHom`: universal product unital $*$-homomorphism
  $B \to \prod_{i \in I}^{\ell^\infty} A_i$ induced by a family $\varphi_i : B \to A_i$.
- `CStarAlgebra.CStarLpProduct.mapStarAlgHom`: functorial product unital $*$-homomorphism
  $\prod_{i \in I}^{\ell^\infty} A_i \to \prod_{i \in I}^{\ell^\infty} B_i$, proved surjective for
  families of surjective unital $*$-homomorphisms in
  `CStarAlgebra.CStarLpProduct.mapStarAlgHom_surjective`.
-/

@[expose] public section

open scoped ENNReal ComplexStarModule

namespace CStarAlgebra

/-- The $\ell^\infty$-product $\prod_{i \in I}^{\ell^\infty} A_i$ of an indexed family of unital
C*-algebras $A : I \to \mathrm{Type}^*$, defined as a diamond-free type synonym for `lp A ∞` so
that it admits a unital `CStarAlgebra` structure without requiring `[∀ i, Nontrivial (A i)]`. -/
def CStarLpProduct {I : Type*} (A : I → Type*) [∀ i, CStarAlgebra (A i)] : Type _ :=
  lp A ∞

namespace CStarLpProduct

section Basic

variable {I : Type*} {A : I → Type*} [∀ i, CStarAlgebra (A i)]

/-- The canonical equivalence identifying `CStarLpProduct A` with `lp A ∞`. -/
def toLp : CStarLpProduct A ≃ lp A ∞ :=
  Equiv.refl _

/-- The canonical equivalence identifying `lp A ∞` with `CStarLpProduct A`. -/
def ofLp : lp A ∞ ≃ CStarLpProduct A :=
  Equiv.refl _

@[simp]
lemma toLp_ofLp (x : lp A ∞) : toLp (ofLp x) = x :=
  rfl

@[simp]
lemma ofLp_toLp (x : CStarLpProduct A) : ofLp (toLp x) = x :=
  rfl

lemma toLp_symm : (toLp (A := A)).symm = ofLp :=
  rfl

lemma ofLp_symm : (ofLp (A := A)).symm = toLp :=
  rfl

/-- Function coercion evaluating an element of `CStarLpProduct A` at each coordinate $i \in I$. -/
noncomputable instance instCoeFun : CoeFun (CStarLpProduct A) (fun _ ↦ ∀ i, A i) where
  coe x := ⇑(toLp x)

@[simp]
lemma ofLp_apply (x : lp A ∞) (i : I) : ofLp x i = x i :=
  rfl

/-- Extensionality for `CStarLpProduct A`: two elements are equal if all coordinates agree. -/
@[ext]
theorem ext {x y : CStarLpProduct A} (h : ∀ i, x i = y i) : x = y :=
  toLp.injective (lp.ext (funext h))

private lemma norm_one_le_one (A₀ : Type*) [CStarAlgebra A₀] : ‖(1 : A₀)‖ ≤ 1 := by
  obtain (_ | _) := subsingleton_or_nontrivial A₀
  · simp [Subsingleton.elim (1 : A₀) 0]
  · exact norm_one.le

private lemma one_memℓp : Memℓp (1 : ∀ i, A i) ∞ :=
  ⟨1, by rintro _ ⟨i, rfl⟩; exact norm_one_le_one (A i)⟩

private lemma algebraMap_memℓp (c : ℂ) : Memℓp (fun i ↦ algebraMap ℂ (A i) c) ∞ := by
  have h : (fun i ↦ algebraMap ℂ (A i) c) = c • (1 : ∀ i, A i) := by
    ext i
    simp [Algebra.algebraMap_eq_smul_one]
  rw [h]
  exact (one_memℓp (A := A)).const_smul c

/-- Normed additive commutative group structure on `CStarLpProduct A`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (CStarLpProduct A) :=
  inferInstanceAs <| NormedAddCommGroup (lp A ∞)

/-- Completeness of `CStarLpProduct A`. -/
noncomputable instance instCompleteSpace : CompleteSpace (CStarLpProduct A) :=
  inferInstanceAs <| CompleteSpace (lp A ∞)

/-- Complex normed vector space structure on `CStarLpProduct A`. -/
noncomputable instance instNormedSpace : NormedSpace ℂ (CStarLpProduct A) :=
  inferInstanceAs <| NormedSpace ℂ (lp A ∞)

/-- Unital ring structure on `CStarLpProduct A` without requiring nontrivial factors. -/
noncomputable instance instRing : Ring (CStarLpProduct A) :=
  let nr : NonUnitalRing (CStarLpProduct A) := inferInstanceAs <| NonUnitalRing (lp A ∞)
  { nr with
    one := ofLp ⟨1, by exact one_memℓp⟩
    one_mul := fun x ↦ ext fun i ↦ one_mul (x i)
    mul_one := fun x ↦ ext fun i ↦ mul_one (x i) }

/-- Unital normed ring structure on `CStarLpProduct A` without requiring nontrivial factors. -/
noncomputable instance instNormedRing : NormedRing (CStarLpProduct A) where
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le x y := (lp.nonUnitalNormedRing (B := A)).norm_mul_le (toLp x) (toLp y)

/-- Complex algebra structure on `CStarLpProduct A`. -/
noncomputable instance instAlgebra : Algebra ℂ (CStarLpProduct A) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun c ↦ ofLp ⟨fun i ↦ algebraMap ℂ (A i) c, by exact algebraMap_memℓp c⟩
      map_one' := ext fun i ↦ map_one (algebraMap ℂ (A i))
      map_mul' := fun c d ↦ ext fun i ↦ map_mul (algebraMap ℂ (A i)) c d
      map_zero' := ext fun i ↦ map_zero (algebraMap ℂ (A i))
      map_add' := fun c d ↦ ext fun i ↦ map_add (algebraMap ℂ (A i)) c d }
  commutes' c x := ext fun i ↦ Algebra.commutes c (x i)
  smul_def' c x := ext fun i ↦ Algebra.smul_def c (x i)

/-- Complex normed algebra structure on `CStarLpProduct A`. -/
noncomputable instance instNormedAlgebra : NormedAlgebra ℂ (CStarLpProduct A) where
  norm_smul_le := norm_smul_le

/-- Involutive ring structure on `CStarLpProduct A`. -/
noncomputable instance instStarRing : StarRing (CStarLpProduct A) :=
  inferInstanceAs <| StarRing (lp A ∞)

/-- Complex star module structure on `CStarLpProduct A`. -/
noncomputable instance instStarModule : StarModule ℂ (CStarLpProduct A) :=
  inferInstanceAs <| StarModule ℂ (lp A ∞)

/-- C*-ring identity on `CStarLpProduct A`. -/
noncomputable instance instCStarRing : CStarRing (CStarLpProduct A) :=
  inferInstanceAs <| CStarRing (lp A ∞)

/-- Unital C*-algebra structure on `CStarLpProduct A` for any family of unital C*-algebras. -/
noncomputable instance instCStarAlgebra : CStarAlgebra (CStarLpProduct A) where

/-- Unital commutative C*-algebra structure on `CStarLpProduct B` for any family of unital
commutative C*-algebras. -/
noncomputable instance instCommCStarAlgebra {B : I → Type*} [∀ i, CommCStarAlgebra (B i)] :
    CommCStarAlgebra (CStarLpProduct B) where
  mul_comm _ _ := ext fun _ ↦ mul_comm _ _

/-- The canonical $\mathbb{C}$-linear isometry equivalence identifying `CStarLpProduct A` with
`lp A ∞`. -/
noncomputable def toLpLi : CStarLpProduct A ≃ₗᵢ[ℂ] lp A ∞ where
  toEquiv := toLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
lemma toLpLi_apply (x : CStarLpProduct A) : toLpLi x = toLp x :=
  rfl

@[simp]
lemma toLpLi_symm_apply (x : lp A ∞) : toLpLi.symm x = ofLp x :=
  rfl

@[simp]
lemma norm_toLp (x : CStarLpProduct A) : ‖toLp x‖ = ‖x‖ :=
  rfl

@[simp]
lemma norm_ofLp (x : lp A ∞) : ‖ofLp x‖ = ‖x‖ :=
  rfl

@[simp]
lemma zero_apply (i : I) : (0 : CStarLpProduct A) i = 0 :=
  rfl

@[simp]
lemma one_apply (i : I) : (1 : CStarLpProduct A) i = 1 :=
  rfl

@[simp]
lemma add_apply (x y : CStarLpProduct A) (i : I) : (x + y) i = x i + y i :=
  rfl

@[simp]
lemma neg_apply (x : CStarLpProduct A) (i : I) : (-x) i = -x i :=
  rfl

@[simp]
lemma sub_apply (x y : CStarLpProduct A) (i : I) : (x - y) i = x i - y i :=
  rfl

@[simp]
lemma mul_apply (x y : CStarLpProduct A) (i : I) : (x * y) i = x i * y i :=
  rfl

@[simp]
lemma smul_apply (c : ℂ) (x : CStarLpProduct A) (i : I) : (c • x) i = c • x i :=
  rfl

@[simp]
lemma star_apply (x : CStarLpProduct A) (i : I) : (star x) i = star (x i) :=
  rfl

@[simp]
lemma algebraMap_apply (c : ℂ) (i : I) :
    algebraMap ℂ (CStarLpProduct A) c i = algebraMap ℂ (A i) c :=
  rfl

@[simp]
lemma pow_apply (x : CStarLpProduct A) (n : ℕ) (i : I) : (x ^ n) i = x i ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

@[simp]
lemma natCast_apply (n : ℕ) (i : I) : (n : CStarLpProduct A) i = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[simp]
lemma intCast_apply (z : ℤ) (i : I) : (z : CStarLpProduct A) i = z := by
  cases z <;> simp

/-- Construct an element of `CStarLpProduct A` from a dependent family `f : ∀ i, A i` with a
uniform norm bound. -/
noncomputable def ofFun (f : ∀ i, A i) (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C) : CStarLpProduct A :=
  ofLp ⟨f, by
    obtain ⟨C, hC⟩ := hf
    exact ⟨C, by rintro _ ⟨i, rfl⟩; exact hC i⟩⟩

@[simp]
lemma ofFun_apply (f : ∀ i, A i) (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C) (i : I) :
    ofFun f hf i = f i :=
  rfl

/-- Every coordinate norm $\|x(i)\|$ is bounded above by $\|x\|$. -/
lemma norm_apply_le (x : CStarLpProduct A) (i : I) : ‖x i‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero (toLp x) i

/-- If $C \ge 0$ bounds every coordinate norm $\|x(i)\|$, then $\|x\| \le C$. -/
lemma norm_le_of_forall_le {x : CStarLpProduct A} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖x i‖ ≤ C) : ‖x‖ ≤ C :=
  lp.norm_le_of_forall_le (f := toLp x) hC h

/-- The norm on `CStarLpProduct A` is the supremum of the coordinate norms. -/
lemma norm_eq_ciSup (x : CStarLpProduct A) : ‖x‖ = ⨆ i, ‖x i‖ :=
  lp.norm_eq_ciSup (toLp x)

/-- The set of coordinate norms of an element of `CStarLpProduct A` is bounded above. -/
lemma bddAbove_range_norm (x : CStarLpProduct A) : BddAbove (Set.range fun i ↦ ‖x i‖) :=
  (lp.memℓp (toLp x)).bddAbove

/-- The norm of the multiplicative identity in `CStarLpProduct A` is at most $1$. -/
lemma norm_one_le : ‖(1 : CStarLpProduct A)‖ ≤ 1 :=
  norm_le_of_forall_le zero_le_one fun i ↦ norm_one_le_one (A i)

end Basic

section Homomorphisms

variable {I : Type*} {A : I → Type*} [∀ i, CStarAlgebra (A i)]

/-- Coordinate projection $\prod_{i \in I}^{\ell^\infty} A_i \to A_i$ as a unital $*$-algebra
homomorphism. -/
noncomputable def projStarAlgHom (i : I) : CStarLpProduct A →⋆ₐ[ℂ] A i where
  toFun x := x i
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

@[simp]
lemma projStarAlgHom_apply (i : I) (x : CStarLpProduct A) : projStarAlgHom i x = x i :=
  rfl

/-- Every coordinate projection `projStarAlgHom i : CStarLpProduct A →⋆ₐ[ℂ] A i` is surjective. -/
theorem projStarAlgHom_surjective (i : I) :
    Function.Surjective (projStarAlgHom (A := A) i) := by
  classical
  intro a
  exact ⟨ofLp (lp.single ∞ i a), lp.single_apply_self ∞ i a⟩

end Homomorphisms

section Diagonal

/-- The diagonal embedding $A \to \prod_{i \in I}^{\ell^\infty} A$ sending $a \in A$ to the
constant family $i \mapsto a$, as a unital $*$-algebra homomorphism. -/
noncomputable def diagStarAlgHom (I : Type*) (A : Type*) [CStarAlgebra A] :
    A →⋆ₐ[ℂ] CStarLpProduct (fun _ : I ↦ A) where
  toFun a := ofFun (fun _ ↦ a) ⟨‖a‖, fun _ ↦ le_rfl⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  commutes' _ := by ext; rfl
  map_star' _ := by ext; rfl

@[simp]
lemma diagStarAlgHom_apply {I : Type*} {A : Type*} [CStarAlgebra A] (a : A) (i : I) :
    diagStarAlgHom I A a i = a :=
  rfl

@[simp]
lemma projStarAlgHom_comp_diagStarAlgHom {I : Type*} (i : I) (A : Type*) [CStarAlgebra A] :
    (projStarAlgHom i).comp (diagStarAlgHom I A) = StarAlgHom.id ℂ A := by
  ext; rfl

@[simp]
lemma norm_diagStarAlgHom {I : Type*} [Nonempty I] {A : Type*} [CStarAlgebra A] (a : A) :
    ‖diagStarAlgHom I A a‖ = ‖a‖ := by
  apply le_antisymm
  · exact norm_le_of_forall_le (norm_nonneg a) fun _ ↦ le_rfl
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact norm_apply_le (diagStarAlgHom I A a) i

/-- When the index type $I$ is nonempty, the diagonal embedding
`diagStarAlgHom I A : A →⋆ₐ[ℂ] CStarLpProduct (fun _ : I ↦ A)` is an isometry. -/
theorem diagStarAlgHom_isometry (I : Type*) (A : Type*) [CStarAlgebra A] [Nonempty I] :
    Isometry (diagStarAlgHom I A) :=
  AddMonoidHomClass.isometry_of_norm (diagStarAlgHom I A) fun a ↦ norm_diagStarAlgHom a

end Diagonal

section ProductHomomorphisms

variable {I : Type*} {A : I → Type*} [∀ i, CStarAlgebra (A i)]

/-- The universal product unital $*$-algebra homomorphism $B \to \prod_{i \in I}^{\ell^\infty} A_i$
induced by a family of unital $*$-algebra homomorphisms $\varphi_i : B \to A_i$. -/
noncomputable def prodStarAlgHom {B : Type*} [CStarAlgebra B] (φ : ∀ i, B →⋆ₐ[ℂ] A i) :
    B →⋆ₐ[ℂ] CStarLpProduct A where
  toFun b := ofFun (fun i ↦ φ i b) ⟨‖b‖, fun i ↦ NonUnitalStarAlgHom.norm_apply_le (φ i) b⟩
  map_one' := by ext i; exact map_one (φ i)
  map_mul' x y := by ext i; exact map_mul (φ i) x y
  map_zero' := by ext i; exact map_zero (φ i)
  map_add' x y := by ext i; exact map_add (φ i) x y
  commutes' c := by ext i; exact (φ i).commutes c
  map_star' x := by ext i; exact map_star (φ i) x

@[simp]
lemma prodStarAlgHom_apply {B : Type*} [CStarAlgebra B] (φ : ∀ i, B →⋆ₐ[ℂ] A i)
    (b : B) (i : I) : prodStarAlgHom φ b i = φ i b :=
  rfl

@[simp]
lemma projStarAlgHom_comp_prodStarAlgHom {B : Type*} [CStarAlgebra B]
    (φ : ∀ i, B →⋆ₐ[ℂ] A i) (i : I) :
    (projStarAlgHom i).comp (prodStarAlgHom φ) = φ i := by
  ext; rfl

/-- The functorial product unital $*$-algebra homomorphism
$\prod_{i \in I}^{\ell^\infty} A_i \to \prod_{i \in I}^{\ell^\infty} B_i$ induced by a family of
unital $*$-algebra homomorphisms $\varphi_i : A_i \to B_i$. -/
noncomputable def mapStarAlgHom {B : I → Type*} [∀ i, CStarAlgebra (B i)]
    (φ : ∀ i, A i →⋆ₐ[ℂ] B i) : CStarLpProduct A →⋆ₐ[ℂ] CStarLpProduct B where
  toFun x := ofFun (fun i ↦ φ i (x i))
    ⟨‖x‖, fun i ↦ (NonUnitalStarAlgHom.norm_apply_le (φ i) (x i)).trans (norm_apply_le x i)⟩
  map_one' := by ext i; exact map_one (φ i)
  map_mul' x y := by ext i; exact map_mul (φ i) (x i) (y i)
  map_zero' := by ext i; exact map_zero (φ i)
  map_add' x y := by ext i; exact map_add (φ i) (x i) (y i)
  commutes' c := by ext i; exact (φ i).commutes c
  map_star' x := by ext i; exact map_star (φ i) (x i)

@[simp]
lemma mapStarAlgHom_apply {B : I → Type*} [∀ i, CStarAlgebra (B i)]
    (φ : ∀ i, A i →⋆ₐ[ℂ] B i) (x : CStarLpProduct A) (i : I) :
    mapStarAlgHom φ x i = φ i (x i) :=
  rfl

@[simp]
lemma mapStarAlgHom_id :
    mapStarAlgHom (fun i : I ↦ StarAlgHom.id ℂ (A i)) = StarAlgHom.id ℂ (CStarLpProduct A) := by
  ext; rfl

@[simp]
lemma mapStarAlgHom_comp {B C : I → Type*} [∀ i, CStarAlgebra (B i)] [∀ i, CStarAlgebra (C i)]
    (ψ : ∀ i, B i →⋆ₐ[ℂ] C i) (φ : ∀ i, A i →⋆ₐ[ℂ] B i) :
    (mapStarAlgHom ψ).comp (mapStarAlgHom φ) =
      mapStarAlgHom (fun i ↦ (ψ i).comp (φ i)) := by
  ext; rfl

@[simp]
lemma projStarAlgHom_comp_mapStarAlgHom {B : I → Type*} [∀ i, CStarAlgebra (B i)]
    (φ : ∀ i, A i →⋆ₐ[ℂ] B i) (i : I) :
    (projStarAlgHom i).comp (mapStarAlgHom φ) = (φ i).comp (projStarAlgHom i) := by
  ext; rfl

private lemma norm_clamp_le {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖max (-r) (min t r)‖ ≤ r := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left (-r) (min t r), max_le (neg_le_self hr) (min_le_right t r)⟩

private lemma clamp_eq_self_of_mem_spectrum {A₀ : Type*} [CStarAlgebra A₀] {y : A₀}
    (hy : IsSelfAdjoint y) {t : ℝ} (ht : t ∈ spectrum ℝ y) :
    max (-‖y‖) (min t ‖y‖) = t := by
  have h_norm : |t| ≤ ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact IsometricContinuousFunctionalCalculus.norm_spectrum_le y ht hy
  rw [abs_le] at h_norm
  rw [min_eq_left h_norm.2, max_eq_right h_norm.1]

private lemma exists_isSelfAdjoint_lift_norm_le {A₀ B₀ : Type*} [CStarAlgebra A₀]
    [CStarAlgebra B₀] {f : A₀ →⋆ₐ[ℂ] B₀} (hf : Function.Surjective f) {y : B₀}
    (hy : IsSelfAdjoint y) : ∃ w : A₀, IsSelfAdjoint w ∧ f w = y ∧ ‖w‖ ≤ ‖y‖ := by
  obtain ⟨z, rfl⟩ := hf y
  let s : A₀ := ℜ z
  have hfs : f s = f z := by
    change f (ℜ z) = f z
    rw [realPart_apply_coe, ← Complex.coe_smul, map_smul, map_add, map_star, hy.star_eq,
      Complex.coe_smul, ← two_smul ℝ (f z), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  let g : ℝ → ℝ := fun t ↦ max (-‖f z‖) (min t ‖f z‖)
  have hg_cont : Continuous g := by fun_prop
  refine ⟨cfc g s, IsSelfAdjoint.cfc, ?_, ?_⟩
  · rw [f.map_cfc g s, hfs]
    have h_eqOn : (spectrum ℝ (f z)).EqOn g id :=
      fun t ht ↦ clamp_eq_self_of_mem_spectrum hy ht
    rw [cfc_congr h_eqOn, cfc_id ℝ (f z)]
  · exact norm_cfc_le (norm_nonneg (f z)) fun t _ ↦ norm_clamp_le (norm_nonneg (f z)) t

private lemma exists_lift_norm_le_two_mul {A₀ B₀ : Type*} [CStarAlgebra A₀] [CStarAlgebra B₀]
    {f : A₀ →⋆ₐ[ℂ] B₀} (hf : Function.Surjective f) (b : B₀) :
    ∃ a : A₀, f a = b ∧ ‖a‖ ≤ 2 * ‖b‖ := by
  obtain ⟨w₁, -, hw₁_eq, hw₁_norm⟩ := exists_isSelfAdjoint_lift_norm_le hf (ℜ b).prop
  obtain ⟨w₂, -, hw₂_eq, hw₂_norm⟩ := exists_isSelfAdjoint_lift_norm_le hf (ℑ b).prop
  refine ⟨w₁ + Complex.I • w₂, ?_, ?_⟩
  · rw [map_add, map_smul, hw₁_eq, hw₂_eq, realPart_add_I_smul_imaginaryPart]
  · calc
      ‖w₁ + Complex.I • w₂‖ ≤ ‖w₁‖ + ‖Complex.I • w₂‖ := norm_add_le w₁ (Complex.I • w₂)
      _ = ‖w₁‖ + ‖w₂‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      _ ≤ ‖(ℜ b : B₀)‖ + ‖(ℑ b : B₀)‖ := add_le_add hw₁_norm hw₂_norm
      _ ≤ ‖b‖ + ‖b‖ := add_le_add (realPart.norm_le b) (imaginaryPart.norm_le b)
      _ = 2 * ‖b‖ := (two_mul ‖b‖).symm

/-- If $\varphi_i : A_i \to B_i$ is a family of surjective unital $*$-algebra homomorphisms
between unital C*-algebras, then `mapStarAlgHom φ : CStarLpProduct A →⋆ₐ[ℂ] CStarLpProduct B` is
surjective. -/
theorem mapStarAlgHom_surjective {B : I → Type*} [∀ i, CStarAlgebra (B i)]
    {φ : ∀ i, A i →⋆ₐ[ℂ] B i} (hφ : ∀ i, Function.Surjective (φ i)) :
    Function.Surjective (mapStarAlgHom φ) := by
  intro y
  have h_lift : ∀ i, ∃ a : A i, φ i a = y i ∧ ‖a‖ ≤ 2 * ‖y i‖ :=
    fun i ↦ exists_lift_norm_le_two_mul (hφ i) (y i)
  choose a ha_eq ha_norm using h_lift
  refine ⟨ofFun a ⟨2 * ‖y‖, fun i ↦ (ha_norm i).trans
    (mul_le_mul_of_nonneg_left (norm_apply_le y i) zero_le_two)⟩, ?_⟩
  ext i
  exact ha_eq i

end ProductHomomorphisms

section NonVacuity

/-- Non-vacuity witness: the $\ell^\infty$-product of countably many copies of $\mathbb{C}$ is
nontrivial. -/
theorem nontrivial_nat_complex : Nontrivial (CStarLpProduct (fun _ : ℕ ↦ ℂ)) :=
  ⟨0, 1, fun h ↦ zero_ne_one <| congr_arg (fun x : CStarLpProduct (fun _ : ℕ ↦ ℂ) ↦ x 0) h⟩

/-- Any $\ell^\infty$-product of subsingleton unital C*-algebras is a subsingleton. -/
theorem subsingleton_of_subsingleton {I : Type*} (A : I → Type*) [∀ i, CStarAlgebra (A i)]
    [∀ i, Subsingleton (A i)] : Subsingleton (CStarLpProduct A) :=
  ⟨fun x y ↦ ext fun i ↦ Subsingleton.elim (x i) (y i)⟩

/-- Trivial-factor witness: `PUnit` admits a unital commutative C*-algebra structure for which the
$\ell^\infty$-product `CStarLpProduct (fun _ : ℕ ↦ PUnit)` is well-formed and a subsingleton,
confirming that no nontriviality hypothesis is required on the factors. -/
theorem exists_cstarAlgebra_punit_subsingleton :
    ∃ inst : CommCStarAlgebra PUnit,
      Subsingleton (@CStarLpProduct ℕ (fun _ ↦ PUnit) (fun _ ↦ inst.toCStarAlgebra)) := by
  have hStar : StarRing PUnit :=
    { star := id
      star_involutive := fun _ ↦ rfl
      star_mul := fun _ _ ↦ rfl
      star_add := fun _ _ ↦ rfl }
  have hStarMod : StarModule ℂ PUnit :=
    { star_smul := fun _ _ ↦ rfl }
  have hCStarRing : CStarRing PUnit :=
    { norm_mul_self_le := fun _ ↦ by simp }
  have inst : CommCStarAlgebra PUnit := {}
  exact ⟨inst, @subsingleton_of_subsingleton ℕ (fun _ ↦ PUnit) (fun _ ↦ inst.toCStarAlgebra) _⟩

end NonVacuity

end CStarLpProduct

end CStarAlgebra

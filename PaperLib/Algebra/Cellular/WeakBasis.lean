module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Algebra.Cellular.Basic

/-!
# Weakened Cellular Bases, Bilinear Scalars, and Symmetrization

Goodman (*Cellularity of cyclotomic Birman–Wenzl–Murakami algebras*, J. Algebra 321 (2009))
observed that Graham and Lehrer's anti-involution axiom $(C_{s,t}^\mu)^* = C_{t,s}^\mu$ may be
weakened to the congruence $i(C_{s,t}^\mu) \equiv C_{t,s}^\mu \pmod{A(< \mu)}$ provided $i$ is an
involutive $R$-algebra anti-automorphism ($i^2 = \mathrm{id}_A$). Every strict Graham–Lehrer
`TauCeti.CellularBasis` defines an `Algebra.WeakCellularBasis`, and whenever $2 \in R^\times$ over
a well-founded partial order $\Lambda$, symmetrizing via
$C'_{s,t}{}^\mu = 2^{-1}(C_{s,t}^\mu + i(C_{t,s}^\mu))$ recovers a strict `TauCeti.CellularBasis`
sharing the same open cell ideals, cell representations, and Gram matrices.

This module develops the ring-general structural calculus of `Algebra.WeakCellularBasis`:

1. **Weakened cellular bases and open/closed cell ideals** (`Algebra.WeakCellularBasis`,
   `Algebra.WeakCellularBasis.lowerSpan`, `Algebra.WeakCellularBasis.upperSpan`): two-sided ideal
   stability and $i$-invariance of $A(< \mu)$ and $A(\le \mu)$ over any commutative ring $R$ and
   preorder $\Lambda$.
2. **Cell representations, symmetric Gram matrices, and sandwich bilinear scalars**
   (`Algebra.WeakCellularBasis.cellRep`, `Algebra.WeakCellularBasis.gramMatrix`,
   `Algebra.WeakCellularBasis.bilinearScalar`): symmetry of the Gram matrix $G(\mu)$, twisted
   intertwining $\rho_\mu(i(a))^{\mathsf{T}} G(\mu) = G(\mu) \rho_\mu(a)$, ordering-independence
   of $\det G(\mu)$, and the sandwich congruence
   $C_{s,t}^\mu \, a \, C_{u,v}^\mu \equiv \Phi_a(t, u) \, C_{s,v}^\mu \pmod{A(< \mu)}$.
3. **Conversions to and from strict Graham–Lehrer cellular bases**
   (`Algebra.WeakCellularBasis.ofCellularBasis`, `Algebra.WeakCellularBasis.toCellularBasis`).

## Main declarations

* `Algebra.WeakCellularBasis`, `Algebra.WeakCellularBasis.ext`
* `Algebra.WeakCellularBasis.lowerSpan`, `Algebra.WeakCellularBasis.upperSpan`
* `Algebra.WeakCellularBasis.mul_mem_lowerSpan`, `Algebra.WeakCellularBasis.mem_lowerSpan_mul`,
  `Algebra.WeakCellularBasis.unop_antiInvolution_mem_lowerSpan`
* `Algebra.WeakCellularBasis.mul_mem_upperSpan`, `Algebra.WeakCellularBasis.mem_upperSpan_mul`,
  `Algebra.WeakCellularBasis.unop_antiInvolution_mem_upperSpan`
* `Algebra.WeakCellularBasis.cellRep`, `Algebra.WeakCellularBasis.gramMatrix`,
  `Algebra.WeakCellularBasis.isSymm_gramMatrix`,
  `Algebra.WeakCellularBasis.cellRep_transpose_mul_gramMatrix`,
  `Algebra.WeakCellularBasis.det_gramMatrix_reindex_self`
* `Algebra.WeakCellularBasis.bilinearScalar`,
  `Algebra.WeakCellularBasis.basis_mul_mul_basis_sub_mem`
* `Algebra.WeakCellularBasis.ofCellularBasis`, `Algebra.WeakCellularBasis.toCellularBasis`

## References

* Yanbo Li, *Radicals of symmetric cellular algebras*, arXiv:0911.3524 (2009) (source licensed
  under CC BY 3.0).
-/

public section

open Module Submodule
open scoped Matrix

namespace Algebra

section Basic

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)]

variable (R A M) in
/-- A weakened (Goodman) cellular basis of an `R`-algebra `A`: an `R`-basis `C_{s,t}^μ` indexed by
cells `μ : Λ` and pairs `(s, t) : M μ × M μ`, together with an involutive `R`-algebra
anti-automorphism `i : A ≃ₐ[R] Aᵐᵒᵖ` satisfying `i(C_{s,t}^μ) ≡ C_{t,s}^μ (mod A(< μ))` and left
multiplication cellularity modulo `A(< μ)`. -/
structure WeakCellularBasis where
  /-- The cellular basis `C_{s,t}^μ` of `A` indexed by `Σ μ, M μ × M μ`. -/
  basis : Basis (Σ μ, M μ × M μ) R A
  /-- The `R`-linear algebra anti-involution `i : A ≃ₐ[R] Aᵐᵒᵖ`. -/
  antiInvolution : A ≃ₐ[R] Aᵐᵒᵖ
  /-- Involutivity `i(i(a)) = a` of the anti-automorphism. -/
  antiInvolution_involutive : ∀ a : A, (antiInvolution (antiInvolution a).unop).unop = a
  /-- Weakened anti-involution congruence `i(C_{s,t}^μ) - C_{t,s}^μ ∈ A(< μ)`. -/
  unop_antiInvolution_basis_sub_mem (μ : Λ) (s t : M μ) :
    (antiInvolution (basis ⟨μ, s, t⟩)).unop - basis ⟨μ, t, s⟩ ∈ span R (basis '' {i | i.1 < μ})
  /-- Left cellular multiplication congruence: for every `a : A`, `μ : Λ`, and `s : M μ`, there
  exist scalars `r : M μ → R` independent of `t` such that
  `a * C_{s,t}^μ - ∑ u, r u • C_{u,t}^μ ∈ A(< μ)` for all `t : M μ`. -/
  exists_mul_basis (a : A) (μ : Λ) (s : M μ) : ∃ r : M μ → R, ∀ t : M μ,
    a * basis ⟨μ, s, t⟩ - ∑ u, r u • basis ⟨μ, u, t⟩ ∈ span R (basis '' {i | i.1 < μ})

namespace WeakCellularBasis

/-- Two weakened cellular bases are equal when their underlying bases and anti-involutions
coincide. -/
@[ext]
theorem ext {c c' : WeakCellularBasis R A M} (hb : c.basis = c'.basis)
    (hi : c.antiInvolution = c'.antiInvolution) : c = c' := by
  cases c; cases c'
  simp only at hb hi
  subst hb hi
  rfl

variable (c : WeakCellularBasis R A M)

@[simp, grind =]
theorem unop_antiInvolution_unop_antiInvolution (a : A) :
    (c.antiInvolution (c.antiInvolution a).unop).unop = a :=
  c.antiInvolution_involutive a

/-- The open cell ideal `A(< μ)` spanned by basis elements in cells strictly below `μ`. -/
noncomputable def lowerSpan (μ : Λ) : Submodule R A :=
  span R (c.basis '' {i | i.1 < μ})

/-- Definitional expansion of `Algebra.WeakCellularBasis.lowerSpan`. -/
theorem lowerSpan_def (μ : Λ) : c.lowerSpan μ = span R (c.basis '' {i | i.1 < μ}) := (rfl)

/-- Coordinate characterization of membership in `c.lowerSpan μ`. -/
theorem mem_lowerSpan_iff {μ : Λ} {x : A} :
    x ∈ c.lowerSpan μ ↔ ∀ i : Σ ν, M ν × M ν, ¬ i.1 < μ → c.basis.repr x i = 0 := by
  rw [lowerSpan_def, c.basis.mem_span_image]
  exact ⟨fun h i hi ↦ by_contra fun hx ↦ hi (h (Finsupp.mem_support_iff.2 hx)),
    fun h i hi ↦ by_contra fun hx ↦ Finsupp.mem_support_iff.1 hi (h i hx)⟩

/-- Any cellular basis vector in a cell `ν < μ` belongs to `c.lowerSpan μ`. -/
theorem basis_mem_lowerSpan {ν μ : Λ} (h : ν < μ) (s t : M ν) :
    c.basis ⟨ν, s, t⟩ ∈ c.lowerSpan μ := by
  rw [lowerSpan_def]
  exact subset_span ⟨_, h, rfl⟩

/-- Rewriting `unop_antiInvolution_basis_sub_mem` directly in terms of `c.lowerSpan μ`. -/
theorem unop_antiInvolution_basis_sub_mem_lowerSpan (μ : Λ) (s t : M μ) :
    (c.antiInvolution (c.basis ⟨μ, s, t⟩)).unop - c.basis ⟨μ, t, s⟩ ∈ c.lowerSpan μ := by
  rw [lowerSpan_def]
  exact c.unop_antiInvolution_basis_sub_mem μ s t

/-- Monotonicity of `c.lowerSpan` with respect to the cell preorder. -/
theorem lowerSpan_mono : Monotone c.lowerSpan := fun _ _ h ↦ by
  rw [lowerSpan_def, lowerSpan_def]
  exact span_mono <| Set.image_mono fun _ hi ↦ lt_of_lt_of_le hi h

/-- Elements congruent modulo `c.lowerSpan μ` have identical coordinates in cell `μ`. -/
theorem repr_eq_of_sub_mem_lowerSpan {μ : Λ} {x y : A} (h : x - y ∈ c.lowerSpan μ)
    (s t : M μ) : c.basis.repr x ⟨μ, s, t⟩ = c.basis.repr y ⟨μ, s, t⟩ := by
  rw [← sub_eq_zero, ← sub_apply, ← map_sub]
  exact c.mem_lowerSpan_iff.1 h _ (lt_irrefl μ)

/-- The closed cell ideal `A(≤ μ)` spanned by basis elements in cells `ν ≤ μ`. -/
noncomputable def upperSpan (μ : Λ) : Submodule R A :=
  span R (c.basis '' {i : Σ ν, M ν × M ν | i.1 ≤ μ})

/-- Definitional expansion of `Algebra.WeakCellularBasis.upperSpan`. -/
theorem upperSpan_def (μ : Λ) :
    c.upperSpan μ = span R (c.basis '' {i : Σ ν, M ν × M ν | i.1 ≤ μ}) := (rfl)

/-- Coordinate characterization of membership in `c.upperSpan μ`. -/
theorem mem_upperSpan_iff {μ : Λ} {x : A} :
    x ∈ c.upperSpan μ ↔ ∀ i : Σ ν, M ν × M ν, ¬ i.1 ≤ μ → c.basis.repr x i = 0 := by
  rw [upperSpan_def, c.basis.mem_span_image]
  exact ⟨fun h i hi ↦ by_contra fun hx ↦ hi (h (Finsupp.mem_support_iff.2 hx)),
    fun h i hi ↦ by_contra fun hx ↦ Finsupp.mem_support_iff.1 hi (h i hx)⟩

/-- Any cellular basis vector in a cell `ν ≤ μ` belongs to `c.upperSpan μ`. -/
theorem basis_mem_upperSpan {ν μ : Λ} (h : ν ≤ μ) (s t : M ν) :
    c.basis ⟨ν, s, t⟩ ∈ c.upperSpan μ := by
  rw [upperSpan_def]
  exact subset_span ⟨⟨ν, s, t⟩, h, rfl⟩

@[simp]
theorem basis_mem_upperSpan_self (μ : Λ) (s t : M μ) :
    c.basis ⟨μ, s, t⟩ ∈ c.upperSpan μ :=
  c.basis_mem_upperSpan le_rfl s t

/-- Monotonicity of `c.upperSpan` with respect to the cell preorder. -/
theorem upperSpan_mono : Monotone c.upperSpan := fun _ _ h ↦ by
  rw [upperSpan_def, upperSpan_def]
  exact span_mono <| Set.image_mono fun _ hi ↦ le_trans hi h

/-- The open cell span `c.lowerSpan μ` is contained in the closed cell span `c.upperSpan μ`. -/
theorem lowerSpan_le_upperSpan (μ : Λ) : c.lowerSpan μ ≤ c.upperSpan μ := by
  rw [lowerSpan_def, upperSpan_def]
  exact span_mono <| Set.image_mono fun _ hi ↦ le_of_lt hi

/-- For `ν < μ`, the closed cell span `c.upperSpan ν` is contained in `c.lowerSpan μ`. -/
theorem upperSpan_le_lowerSpan_of_lt {ν μ : Λ} (h : ν < μ) : c.upperSpan ν ≤ c.lowerSpan μ := by
  rw [upperSpan_def, lowerSpan_def]
  exact span_mono <| Set.image_mono fun _ hi ↦ lt_of_le_of_lt hi h

private theorem repr_sum_smul_basis (μ : Λ) [DecidableEq (M μ)] (r : M μ → R) (t u v : M μ) :
    c.basis.repr (∑ w, r w • c.basis ⟨μ, w, t⟩) ⟨μ, u, v⟩ = if v = t then r u else 0 := by
  classical
  simp [Finsupp.single_apply, ite_and, eq_comm]

private theorem repr_sum_smul_basis' (μ : Λ) [DecidableEq (M μ)] (r : M μ → R) (s u v : M μ) :
    c.basis.repr (∑ w, r w • c.basis ⟨μ, s, w⟩) ⟨μ, u, v⟩ = if u = s then r v else 0 := by
  classical
  simp [Finsupp.single_apply, ite_and, eq_comm]

private theorem mul_basis_sub_sum_mem' (a : A) (μ : Λ) (s t : M μ) :
    a * c.basis ⟨μ, s, t⟩ -
        ∑ u, c.basis.repr (a * c.basis ⟨μ, s, s⟩) ⟨μ, u, s⟩ • c.basis ⟨μ, u, t⟩ ∈
      c.lowerSpan μ := by
  classical
  obtain ⟨r, hr⟩ := c.exists_mul_basis a μ s
  have hr' : ∀ t' : M μ,
      a * c.basis ⟨μ, s, t'⟩ - ∑ u, r u • c.basis ⟨μ, u, t'⟩ ∈ c.lowerSpan μ := by
    intro t'
    rw [lowerSpan_def]
    exact hr t'
  have key (t' u : M μ) : c.basis.repr (a * c.basis ⟨μ, s, t'⟩) ⟨μ, u, t'⟩ = r u := by
    rw [c.repr_eq_of_sub_mem_lowerSpan (hr' t'), repr_sum_smul_basis]
    simp
  simp only [key]
  exact hr' t

/-- The open cell span `c.lowerSpan μ` is stable under left multiplication in `A`. -/
theorem mul_mem_lowerSpan (a : A) {μ : Λ} {x : A} (hx : x ∈ c.lowerSpan μ) :
    a * x ∈ c.lowerSpan μ := by
  rw [lowerSpan_def] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨ν, s, t⟩, hν : ν < μ, rfl⟩ := hy
    have h := add_mem (c.lowerSpan_mono hν.le (c.mul_basis_sub_sum_mem' a ν s t))
      (sum_mem (t := Finset.univ) fun u _ ↦
        smul_mem _ (c.basis.repr (a * c.basis ⟨ν, s, s⟩) ⟨ν, u, s⟩) (c.basis_mem_lowerSpan hν u t))
    rwa [sub_add_cancel] at h
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact smul_mem _ r hx

/-- The anti-involution preserves `c.lowerSpan μ`. -/
theorem unop_antiInvolution_mem_lowerSpan {μ : Λ} {x : A} (hx : x ∈ c.lowerSpan μ) :
    (c.antiInvolution x).unop ∈ c.lowerSpan μ := by
  rw [lowerSpan_def] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨ν, s, t⟩, hν : ν < μ, rfl⟩ := hy
    have hsub := c.lowerSpan_mono hν.le (c.unop_antiInvolution_basis_sub_mem_lowerSpan ν s t)
    have h := add_mem hsub (c.basis_mem_lowerSpan hν t s)
    rwa [sub_add_cancel] at h
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul r x _ hx => simpa using smul_mem _ r hx

/-- The open cell span `c.lowerSpan μ` is stable under right multiplication in `A`. -/
theorem mem_lowerSpan_mul (a : A) {μ : Λ} {x : A} (hx : x ∈ c.lowerSpan μ) :
    x * a ∈ c.lowerSpan μ := by
  simpa using c.unop_antiInvolution_mem_lowerSpan
    (c.mul_mem_lowerSpan (c.antiInvolution a).unop (c.unop_antiInvolution_mem_lowerSpan hx))

/-- The closed cell span `c.upperSpan μ` is stable under left multiplication in `A`. -/
theorem mul_mem_upperSpan (a : A) {μ : Λ} {x : A} (hx : x ∈ c.upperSpan μ) :
    a * x ∈ c.upperSpan μ := by
  classical
  rw [upperSpan_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨⟨ν, s, t⟩, hν : ν ≤ μ, rfl⟩ := hy
    have h := add_mem
      (c.lowerSpan_le_upperSpan μ (c.lowerSpan_mono hν (c.mul_basis_sub_sum_mem' a ν s t)))
      (sum_mem (t := Finset.univ) fun u _ ↦
        smul_mem _ (c.basis.repr (a * c.basis ⟨ν, s, s⟩) ⟨ν, u, s⟩) (c.basis_mem_upperSpan hν u t))
    rwa [sub_add_cancel] at h
  | zero => simp
  | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r _ _ hx => rw [mul_smul_comm]; exact smul_mem _ r hx

/-- The anti-involution preserves `c.upperSpan μ`. -/
theorem unop_antiInvolution_mem_upperSpan {μ : Λ} {x : A} (hx : x ∈ c.upperSpan μ) :
    (c.antiInvolution x).unop ∈ c.upperSpan μ := by
  rw [upperSpan_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨⟨ν, s, t⟩, hν : ν ≤ μ, rfl⟩ := hy
    have hsub := c.lowerSpan_le_upperSpan μ
      (c.lowerSpan_mono hν (c.unop_antiInvolution_basis_sub_mem_lowerSpan ν s t))
    have h := add_mem hsub (c.basis_mem_upperSpan hν t s)
    rwa [sub_add_cancel] at h
  | zero => simp
  | add _ _ _ _ hx hy => simpa using add_mem hx hy
  | smul r _ _ hx => simpa using smul_mem _ r hx

/-- The closed cell span `c.upperSpan μ` is stable under right multiplication in `A`. -/
theorem mem_upperSpan_mul (a : A) {μ : Λ} {x : A} (hx : x ∈ c.upperSpan μ) :
    x * a ∈ c.upperSpan μ := by
  simpa using c.unop_antiInvolution_mem_upperSpan
    (c.mul_mem_upperSpan (c.antiInvolution a).unop (c.unop_antiInvolution_mem_upperSpan hx))

variable [∀ μ, DecidableEq (M μ)]

private theorem repr_mul_basis' (a : A) (μ : Λ) (s t u v : M μ) :
    c.basis.repr (a * c.basis ⟨μ, s, t⟩) ⟨μ, u, v⟩ =
      if v = t then c.basis.repr (a * c.basis ⟨μ, s, s⟩) ⟨μ, u, s⟩ else 0 := by
  rw [c.repr_eq_of_sub_mem_lowerSpan (c.mul_basis_sub_sum_mem' a μ s t), repr_sum_smul_basis]

/-- The matrix cell representation `A →ₐ[R] Matrix (M μ) (M μ) R` associated with cell `μ`. -/
noncomputable def cellRep (μ : Λ) : A →ₐ[R] Matrix (M μ) (M μ) R where
  toFun a := Matrix.of fun u s ↦ c.basis.repr (a * c.basis ⟨μ, s, s⟩) ⟨μ, u, s⟩
  map_one' := by
    classical
    ext u s
    simp [Matrix.one_apply, Finsupp.single_apply]
  map_mul' a b := by
    ext w s
    have h := c.mul_mem_lowerSpan a (c.mul_basis_sub_sum_mem' b μ s s)
    rw [mul_sub, ← mul_assoc] at h
    have key (u : M μ) : c.basis.repr (a * c.basis ⟨μ, u, s⟩) ⟨μ, w, s⟩ =
        c.basis.repr (a * c.basis ⟨μ, u, u⟩) ⟨μ, w, u⟩ := by
      simp [repr_mul_basis' _ a μ u s]
    simp [c.repr_eq_of_sub_mem_lowerSpan h, Finset.mul_sum, key, mul_comm, Matrix.mul_apply]
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [add_mul]
  commutes' r := by
    classical
    ext u s
    simp [Algebra.algebraMap_eq_smul_one, Matrix.algebraMap_matrix_apply, Finsupp.single_apply]

/-- Matrix expansion of `c.cellRep μ a`. -/
theorem cellRep_def (μ : Λ) (a : A) :
    c.cellRep μ a = Matrix.of fun u s ↦ c.basis.repr (a * c.basis ⟨μ, s, s⟩) ⟨μ, u, s⟩ := (rfl)

/-- Entrywise formula for `c.cellRep μ a u s`. -/
theorem cellRep_apply (μ : Λ) (a : A) (u s : M μ) :
    c.cellRep μ a u s = c.basis.repr (a * c.basis ⟨μ, s, s⟩) ⟨μ, u, s⟩ := (rfl)

@[simp]
theorem repr_mul_basis (a : A) (μ : Λ) (s t u v : M μ) :
    c.basis.repr (a * c.basis ⟨μ, s, t⟩) ⟨μ, u, v⟩ = if v = t then c.cellRep μ a u s else 0 :=
  c.repr_mul_basis' a μ s t u v

/-- Left cellular multiplication congruence in terms of `c.cellRep`:
`a * C_{s,t}^μ - ∑ u, cellRep μ a u s • C_{u,t}^μ ∈ A(< μ)`. -/
theorem mul_basis_sub_sum_mem (a : A) (μ : Λ) (s t : M μ) :
    a * c.basis ⟨μ, s, t⟩ - ∑ u, c.cellRep μ a u s • c.basis ⟨μ, u, t⟩ ∈ c.lowerSpan μ :=
  c.mul_basis_sub_sum_mem' a μ s t

/-- Right cellular multiplication congruence in terms of `c.cellRep`:
`C_{s,t}^μ * a - ∑ v, cellRep μ i(a) v t • C_{s,v}^μ ∈ A(< μ)`. -/
theorem basis_mul_sub_sum_mem (a : A) (μ : Λ) (s t : M μ) :
    c.basis ⟨μ, s, t⟩ * a -
        ∑ v, c.cellRep μ (c.antiInvolution a).unop v t • c.basis ⟨μ, s, v⟩ ∈ c.lowerSpan μ := by
  let invL : A →ₗ[R] A :=
    (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ c.antiInvolution.toLinearMap
  have hinvL (x : A) : invL x = (c.antiInvolution x).unop := rfl
  have h1 : invL ((c.antiInvolution a).unop * c.basis ⟨μ, t, s⟩) -
      invL (∑ v, c.cellRep μ (c.antiInvolution a).unop v t • c.basis ⟨μ, v, s⟩) ∈
      c.lowerSpan μ := by
    rw [← map_sub]
    exact c.unop_antiInvolution_mem_lowerSpan
      (c.mul_basis_sub_sum_mem (c.antiInvolution a).unop μ t s)
  have h2 : invL ((c.antiInvolution a).unop * c.basis ⟨μ, t, s⟩) =
      (c.antiInvolution (c.basis ⟨μ, t, s⟩)).unop * a := by
    simp [hinvL]
  have h3 : (c.antiInvolution (c.basis ⟨μ, t, s⟩)).unop * a - c.basis ⟨μ, s, t⟩ * a ∈
      c.lowerSpan μ := by
    rw [← sub_mul]
    exact c.mem_lowerSpan_mul a (c.unop_antiInvolution_basis_sub_mem_lowerSpan μ t s)
  have h4 : invL (∑ v, c.cellRep μ (c.antiInvolution a).unop v t • c.basis ⟨μ, v, s⟩) -
      ∑ v, c.cellRep μ (c.antiInvolution a).unop v t • c.basis ⟨μ, s, v⟩ ∈ c.lowerSpan μ := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun v _ ↦ ?_
    rw [map_smul, hinvL, ← smul_sub]
    exact smul_mem _ _ (c.unop_antiInvolution_basis_sub_mem_lowerSpan μ v s)
  have htot := add_mem (sub_mem h1 h3) h4
  rw [h2] at htot
  have heq : (c.antiInvolution (c.basis ⟨μ, t, s⟩)).unop * a -
      invL (∑ v, c.cellRep μ (c.antiInvolution a).unop v t • c.basis ⟨μ, v, s⟩) -
      ((c.antiInvolution (c.basis ⟨μ, t, s⟩)).unop * a - c.basis ⟨μ, s, t⟩ * a) +
      (invL (∑ v, c.cellRep μ (c.antiInvolution a).unop v t • c.basis ⟨μ, v, s⟩) -
        ∑ v, c.cellRep μ (c.antiInvolution a).unop v t • c.basis ⟨μ, s, v⟩) =
      c.basis ⟨μ, s, t⟩ * a -
        ∑ v, c.cellRep μ (c.antiInvolution a).unop v t • c.basis ⟨μ, s, v⟩ := by
    abel
  rwa [heq] at htot

/-- The cell representation of `μ` vanishes on `c.lowerSpan μ`. -/
theorem cellRep_eq_zero_of_mem_lowerSpan {μ : Λ} {x : A} (hx : x ∈ c.lowerSpan μ) :
    c.cellRep μ x = 0 := by
  ext u s
  rw [cellRep_apply, Matrix.zero_apply]
  exact c.mem_lowerSpan_iff.1 (c.mem_lowerSpan_mul _ hx) _ (lt_irrefl μ)

/-- Elements congruent modulo `c.lowerSpan μ` act by the same matrix under `c.cellRep μ`. -/
theorem cellRep_eq_of_sub_mem_lowerSpan {μ : Λ} {x y : A} (h : x - y ∈ c.lowerSpan μ) :
    c.cellRep μ x = c.cellRep μ y := by
  rw [← sub_eq_zero, ← map_sub, c.cellRep_eq_zero_of_mem_lowerSpan h]

/-- The Gram matrix `G(μ)` of cell `μ`, with `(t, u)`-entry `cellRep μ (C_{t,t}^μ) t u`. -/
noncomputable def gramMatrix (μ : Λ) : Matrix (M μ) (M μ) R :=
  Matrix.of fun t u ↦ c.cellRep μ (c.basis ⟨μ, t, t⟩) t u

/-- Definitional expansion of `Algebra.WeakCellularBasis.gramMatrix`. -/
theorem gramMatrix_def (μ : Λ) :
    c.gramMatrix μ = Matrix.of fun t u ↦ c.cellRep μ (c.basis ⟨μ, t, t⟩) t u := (rfl)

/-- Entrywise expansion of `Algebra.WeakCellularBasis.gramMatrix`. -/
theorem gramMatrix_apply (μ : Λ) (t u : M μ) :
    c.gramMatrix μ t u = c.cellRep μ (c.basis ⟨μ, t, t⟩) t u := (rfl)

private theorem cellRep_basis' (μ : Λ) (s t u v w : M μ) :
    c.cellRep μ (c.basis ⟨μ, s, t⟩) w u =
      if w = s then c.cellRep μ (c.basis ⟨μ, v, u⟩) v t else 0 := by
  have h := c.repr_eq_of_sub_mem_lowerSpan
    (c.basis_mul_sub_sum_mem (c.basis ⟨μ, u, v⟩) μ s t) w v
  have hr : c.cellRep μ (c.antiInvolution (c.basis ⟨μ, u, v⟩)).unop =
      c.cellRep μ (c.basis ⟨μ, v, u⟩) :=
    c.cellRep_eq_of_sub_mem_lowerSpan (c.unop_antiInvolution_basis_sub_mem_lowerSpan μ u v)
  rw [repr_mul_basis, repr_sum_smul_basis', hr] at h
  simpa using h

@[simp]
theorem cellRep_basis (μ : Λ) (s t u w : M μ) :
    c.cellRep μ (c.basis ⟨μ, s, t⟩) w u = if w = s then c.gramMatrix μ t u else 0 := by
  rw [c.cellRep_basis' μ s t u u, gramMatrix_apply, c.cellRep_basis' μ t t u u]
  simp

/-- Product congruence of two basis vectors in cell `μ`:
`C_{s,t}^μ * C_{u,v}^μ - G(μ)_{t, u} • C_{s,v}^μ ∈ A(< μ)`. -/
theorem basis_mul_basis_sub_mem (μ : Λ) (s t u v : M μ) :
    c.basis ⟨μ, s, t⟩ * c.basis ⟨μ, u, v⟩ - c.gramMatrix μ t u • c.basis ⟨μ, s, v⟩ ∈
      c.lowerSpan μ := by
  simpa [cellRep_basis, ite_smul] using c.mul_basis_sub_sum_mem (c.basis ⟨μ, s, t⟩) μ u v

/-- The Gram matrix `c.gramMatrix μ` of any weakened cellular basis is symmetric. -/
theorem isSymm_gramMatrix (μ : Λ) : (c.gramMatrix μ).IsSymm := by
  ext t u
  have h0 := c.unop_antiInvolution_mem_lowerSpan (c.basis_mul_basis_sub_mem μ u u t t)
  simp only [map_sub, MulOpposite.unop_sub, map_mul, MulOpposite.unop_mul, map_smul,
    MulOpposite.unop_smul] at h0
  have h1 : (c.antiInvolution (c.basis ⟨μ, t, t⟩)).unop *
      (c.antiInvolution (c.basis ⟨μ, u, u⟩)).unop -
      c.basis ⟨μ, t, t⟩ * c.basis ⟨μ, u, u⟩ ∈ c.lowerSpan μ := by
    have hL := c.mem_lowerSpan_mul (c.antiInvolution (c.basis ⟨μ, u, u⟩)).unop
      (c.unop_antiInvolution_basis_sub_mem_lowerSpan μ t t)
    have hR := c.mul_mem_lowerSpan (c.basis ⟨μ, t, t⟩)
      (c.unop_antiInvolution_basis_sub_mem_lowerSpan μ u u)
    have heq : (c.antiInvolution (c.basis ⟨μ, t, t⟩)).unop *
        (c.antiInvolution (c.basis ⟨μ, u, u⟩)).unop -
        c.basis ⟨μ, t, t⟩ * c.basis ⟨μ, u, u⟩ =
        ((c.antiInvolution (c.basis ⟨μ, t, t⟩)).unop - c.basis ⟨μ, t, t⟩) *
          (c.antiInvolution (c.basis ⟨μ, u, u⟩)).unop +
        c.basis ⟨μ, t, t⟩ *
          ((c.antiInvolution (c.basis ⟨μ, u, u⟩)).unop - c.basis ⟨μ, u, u⟩) := by
      simp only [sub_mul, mul_sub]; abel_nf
    rw [heq]
    exact add_mem hL hR
  have h2 : c.gramMatrix μ u t • (c.antiInvolution (c.basis ⟨μ, u, t⟩)).unop -
      c.gramMatrix μ u t • c.basis ⟨μ, t, u⟩ ∈ c.lowerSpan μ := by
    rw [← smul_sub]
    exact smul_mem _ _ (c.unop_antiInvolution_basis_sub_mem_lowerSpan μ u t)
  have h3 := add_mem (sub_mem h0 h1) h2
  have h4 : (c.antiInvolution (c.basis ⟨μ, t, t⟩)).unop *
      (c.antiInvolution (c.basis ⟨μ, u, u⟩)).unop -
      c.gramMatrix μ u t • (c.antiInvolution (c.basis ⟨μ, u, t⟩)).unop -
      ((c.antiInvolution (c.basis ⟨μ, t, t⟩)).unop *
        (c.antiInvolution (c.basis ⟨μ, u, u⟩)).unop -
        c.basis ⟨μ, t, t⟩ * c.basis ⟨μ, u, u⟩) +
      (c.gramMatrix μ u t • (c.antiInvolution (c.basis ⟨μ, u, t⟩)).unop -
        c.gramMatrix μ u t • c.basis ⟨μ, t, u⟩) =
      c.basis ⟨μ, t, t⟩ * c.basis ⟨μ, u, u⟩ - c.gramMatrix μ u t • c.basis ⟨μ, t, u⟩ := by
    abel_nf
  rw [h4] at h3
  have h5 := c.repr_eq_of_sub_mem_lowerSpan h3 t u
  have h6 := c.repr_eq_of_sub_mem_lowerSpan (c.basis_mul_basis_sub_mem μ t t u u) t u
  simp only [map_smul, Basis.repr_self, Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul,
    mul_one] at h5 h6
  rw [Matrix.transpose_apply, ← h5, h6]

/-- Entrywise symmetry of `c.gramMatrix μ`. -/
theorem gramMatrix_symm (μ : Λ) (t u : M μ) : c.gramMatrix μ t u = c.gramMatrix μ u t :=
  congrFun (congrFun (c.isSymm_gramMatrix μ).eq u) t

/-- Twisted `A`-invariance of the Gram matrix:
`(cellRep μ i(a))ᵀ * gramMatrix μ = gramMatrix μ * cellRep μ a`. -/
theorem cellRep_transpose_mul_gramMatrix (a : A) (μ : Λ) :
    (c.cellRep μ (c.antiInvolution a).unop)ᵀ * c.gramMatrix μ = c.gramMatrix μ * c.cellRep μ a := by
  ext t u
  have h := congrFun (congrFun
    (c.cellRep_eq_of_sub_mem_lowerSpan (c.basis_mul_sub_sum_mem a μ t t)) t) u
  simpa [Matrix.mul_apply, Matrix.sum_apply, cellRep_basis, mul_comm] using h.symm

/-- The determinant of the Gram matrix `c.gramMatrix μ` is invariant under simultaneous row and
column reindexing by any bijection `e : M μ ≃ ι`. -/
theorem det_gramMatrix_reindex_self (μ : Λ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : M μ ≃ ι) : ((c.gramMatrix μ).reindex e e).det = (c.gramMatrix μ).det :=
  Matrix.det_reindex_self e (c.gramMatrix μ)

/-- The sandwich bilinear scalar `Φ_a(t, u) = ∑ w, cellRep μ a w u * gramMatrix μ t w` governing
`C_{s,t}^μ * a * C_{u,v}^μ` modulo `A(< μ)`. -/
noncomputable def bilinearScalar (μ : Λ) (a : A) (t u : M μ) : R :=
  ∑ w, c.cellRep μ a w u * c.gramMatrix μ t w

/-- Definitional expansion of `Algebra.WeakCellularBasis.bilinearScalar`. -/
theorem bilinearScalar_def (μ : Λ) (a : A) (t u : M μ) :
    c.bilinearScalar μ a t u = ∑ w, c.cellRep μ a w u * c.gramMatrix μ t w := (rfl)

/-- At `a = 1`, `c.bilinearScalar μ 1 t u` recovers the Gram matrix entry `c.gramMatrix μ t u`. -/
@[simp]
theorem bilinearScalar_one (μ : Λ) (t u : M μ) :
    c.bilinearScalar μ 1 t u = c.gramMatrix μ t u := by
  rw [bilinearScalar_def, map_one]
  simp [Matrix.one_apply]

/-- Anti-involution symmetry of the sandwich scalar:
`Φ_{i(a)}(t, u) = Φ_a(u, t)` for all `a : A` and `t, u : M μ`. -/
theorem bilinearScalar_antiInvolution (μ : Λ) (a : A) (t u : M μ) :
    c.bilinearScalar μ (c.antiInvolution a).unop t u = c.bilinearScalar μ a u t := by
  have h := congrFun (congrFun (c.cellRep_transpose_mul_gramMatrix a μ) u) t
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
  calc
    c.bilinearScalar μ (c.antiInvolution a).unop t u
        = ∑ w, c.cellRep μ (c.antiInvolution a).unop w u * c.gramMatrix μ w t := by
          rw [bilinearScalar_def]
          exact Finset.sum_congr rfl fun w _ ↦ by rw [c.gramMatrix_symm μ t w]
    _ = ∑ w, c.gramMatrix μ u w * c.cellRep μ a w t := h
    _ = c.bilinearScalar μ a u t := by
          rw [bilinearScalar_def]
          exact Finset.sum_congr rfl fun w _ ↦ mul_comm _ _

/-- Sandwich cellular multiplication congruence:
`C_{s,t}^μ * a * C_{u,v}^μ - bilinearScalar μ a t u • C_{s,v}^μ ∈ A(< μ)`. -/
theorem basis_mul_mul_basis_sub_mem (μ : Λ) (a : A) (s t u v : M μ) :
    c.basis ⟨μ, s, t⟩ * a * c.basis ⟨μ, u, v⟩ -
        c.bilinearScalar μ a t u • c.basis ⟨μ, s, v⟩ ∈ c.lowerSpan μ := by
  have h1 : c.basis ⟨μ, s, t⟩ * (a * c.basis ⟨μ, u, v⟩ -
      ∑ w, c.cellRep μ a w u • c.basis ⟨μ, w, v⟩) ∈ c.lowerSpan μ :=
    c.mul_mem_lowerSpan (c.basis ⟨μ, s, t⟩) (c.mul_basis_sub_sum_mem a μ u v)
  have h2 : ∑ w, c.cellRep μ a w u •
      (c.basis ⟨μ, s, t⟩ * c.basis ⟨μ, w, v⟩ - c.gramMatrix μ t w • c.basis ⟨μ, s, v⟩) ∈
      c.lowerSpan μ :=
    sum_mem fun w _ ↦ smul_mem _ _ (c.basis_mul_basis_sub_mem μ s t w v)
  have htot := add_mem h1 h2
  have heq : c.basis ⟨μ, s, t⟩ * (a * c.basis ⟨μ, u, v⟩ -
      ∑ w, c.cellRep μ a w u • c.basis ⟨μ, w, v⟩) +
      ∑ w, c.cellRep μ a w u •
        (c.basis ⟨μ, s, t⟩ * c.basis ⟨μ, w, v⟩ - c.gramMatrix μ t w • c.basis ⟨μ, s, v⟩) =
      c.basis ⟨μ, s, t⟩ * a * c.basis ⟨μ, u, v⟩ -
        c.bilinearScalar μ a t u • c.basis ⟨μ, s, v⟩ := by
    rw [bilinearScalar_def, Finset.sum_smul, mul_sub, mul_assoc, Finset.mul_sum]
    simp only [mul_smul_comm, smul_sub, Finset.sum_sub_distrib, smul_smul]
    abel
  rwa [heq] at htot

end WeakCellularBasis

end Basic

namespace WeakCellularBasis

section Conversions

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)]

/-- Every strict Graham–Lehrer `TauCeti.CellularBasis` induces an `Algebra.WeakCellularBasis`. -/
noncomputable def ofCellularBasis (c : TauCeti.CellularBasis R A M) :
    WeakCellularBasis R A M where
  basis := c.basis
  antiInvolution := c.antiInvolution
  antiInvolution_involutive := c.unop_antiInvolution_unop_antiInvolution
  unop_antiInvolution_basis_sub_mem μ s t := by
    simp only [TauCeti.CellularBasis.unop_antiInvolution_basis, sub_self, zero_mem]
  exists_mul_basis := c.exists_mul_basis

@[simp]
theorem ofCellularBasis_basis (c : TauCeti.CellularBasis R A M) :
    (ofCellularBasis c).basis = c.basis := (rfl)

@[simp]
theorem ofCellularBasis_antiInvolution (c : TauCeti.CellularBasis R A M) :
    (ofCellularBasis c).antiInvolution = c.antiInvolution := (rfl)

@[simp]
theorem ofCellularBasis_lowerSpan (c : TauCeti.CellularBasis R A M) (μ : Λ) :
    (ofCellularBasis c).lowerSpan μ = c.lowerSpan μ := by
  rw [lowerSpan_def, c.lowerSpan_def, ofCellularBasis_basis]

@[simp]
theorem ofCellularBasis_cellRep [∀ μ, DecidableEq (M μ)] (c : TauCeti.CellularBasis R A M)
    (μ : Λ) : (ofCellularBasis c).cellRep μ = c.cellRep μ := by
  ext a u s
  rw [cellRep_apply, c.cellRep_apply, ofCellularBasis_basis]

@[simp]
theorem ofCellularBasis_gramMatrix [∀ μ, DecidableEq (M μ)] (c : TauCeti.CellularBasis R A M)
    (μ : Λ) : (ofCellularBasis c).gramMatrix μ = c.gramMatrix μ := by
  ext t u
  rw [gramMatrix_apply, ofCellularBasis_cellRep, ofCellularBasis_basis]
  simp

end Conversions

section Symmetrization

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [PartialOrder Λ] [WellFoundedLT Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)]

private noncomputable def symmetrizedVec (c : WeakCellularBasis R A M) (u : Rˣ)
    (i : Σ μ, M μ × M μ) : A :=
  ((u⁻¹ : Rˣ) : R) • (c.basis i + (c.antiInvolution (c.basis ⟨i.1, i.2.2, i.2.1⟩)).unop)

omit [WellFoundedLT Λ] in
private theorem symmetrizedVec_sub_basis_mem (c : WeakCellularBasis R A M) (u : Rˣ)
    (hu : (u : R) = 2) (μ : Λ) (s t : M μ) :
    symmetrizedVec c u ⟨μ, s, t⟩ - c.basis ⟨μ, s, t⟩ ∈ c.lowerSpan μ := by
  have heq : symmetrizedVec c u ⟨μ, s, t⟩ - c.basis ⟨μ, s, t⟩ =
      ((u⁻¹ : Rˣ) : R) • ((c.antiInvolution (c.basis ⟨μ, t, s⟩)).unop - c.basis ⟨μ, s, t⟩) := by
    have h2 : ((u⁻¹ : Rˣ) : R) * (2 : R) = 1 := by rw [← hu, Units.inv_mul]
    calc
      ((u⁻¹ : Rˣ) : R) • (c.basis ⟨μ, s, t⟩ + (c.antiInvolution (c.basis ⟨μ, t, s⟩)).unop) -
          c.basis ⟨μ, s, t⟩
          = ((u⁻¹ : Rˣ) : R) •
              (c.basis ⟨μ, s, t⟩ + (c.antiInvolution (c.basis ⟨μ, t, s⟩)).unop) -
              (((u⁻¹ : Rˣ) : R) * (2 : R)) • c.basis ⟨μ, s, t⟩ := by rw [h2, one_smul]
      _ = ((u⁻¹ : Rˣ) : R) •
            ((c.antiInvolution (c.basis ⟨μ, t, s⟩)).unop - c.basis ⟨μ, s, t⟩) := by
            rw [mul_smul, ← smul_sub, two_smul]
            congr 1
            abel
  rw [heq]
  exact smul_mem _ _ (c.unop_antiInvolution_basis_sub_mem_lowerSpan μ t s)

private theorem span_symmetrizedVec_below (c : WeakCellularBasis R A M) (u : Rˣ)
    (hu : (u : R) = 2) (μ : Λ) :
    span R (symmetrizedVec c u '' {i : Σ ν, M ν × M ν | i.1 < μ}) = c.lowerSpan μ := by
  have hmem_le : ∀ ν : Λ, ∀ s t : M ν,
      c.basis ⟨ν, s, t⟩ ∈ span R (symmetrizedVec c u '' {i : Σ κ, M κ × M κ | i.1 ≤ ν}) := by
    intro ν
    induction ν using WellFoundedLT.induction with
    | ind ν ih =>
      intro s t
      have hsub := symmetrizedVec_sub_basis_mem c u hu ν s t
      have hsub' : symmetrizedVec c u ⟨ν, s, t⟩ - c.basis ⟨ν, s, t⟩ ∈
          span R (symmetrizedVec c u '' {i : Σ κ, M κ × M κ | i.1 ≤ ν}) := by
        rw [c.lowerSpan_def] at hsub
        refine Submodule.span_induction (fun y hy ↦ ?_) (zero_mem _)
          (fun _ _ _ _ ↦ add_mem) (fun r _ _ ↦ smul_mem _ r) hsub
        obtain ⟨⟨κ, a, b⟩, hκ : κ < ν, rfl⟩ := hy
        exact span_mono (Set.image_mono fun _ h ↦ le_trans h hκ.le) (ih κ hκ a b)
      have hmem0 : symmetrizedVec c u ⟨ν, s, t⟩ ∈
          span R (symmetrizedVec c u '' {i : Σ κ, M κ × M κ | i.1 ≤ ν}) :=
        subset_span ⟨⟨ν, s, t⟩, le_rfl, rfl⟩
      have hdiff := sub_mem hmem0 hsub'
      rwa [sub_sub_cancel] at hdiff
  refine le_antisymm ?_ ?_
  · refine span_le.mpr ?_
    rintro _ ⟨⟨ν, s, t⟩, hν : ν < μ, rfl⟩
    have hsub := c.lowerSpan_mono hν.le (symmetrizedVec_sub_basis_mem c u hu ν s t)
    have h := add_mem hsub (c.basis_mem_lowerSpan hν s t)
    rwa [sub_add_cancel] at h
  · rw [c.lowerSpan_def, span_le]
    rintro _ ⟨⟨ν, s, t⟩, hν : ν < μ, rfl⟩
    exact span_mono (Set.image_mono fun _ h ↦ lt_of_le_of_lt h hν) (hmem_le ν s t)

private theorem span_symmetrizedVec_eq_top (c : WeakCellularBasis R A M) (u : Rˣ)
    (hu : (u : R) = 2) :
    span R (Set.range (symmetrizedVec c u)) = ⊤ := by
  apply top_unique
  rw [← c.basis.span_eq, span_le]
  rintro _ ⟨⟨μ, s, t⟩, rfl⟩
  have hsub := symmetrizedVec_sub_basis_mem c u hu μ s t
  rw [← span_symmetrizedVec_below c u hu μ] at hsub
  have hmono : span R (symmetrizedVec c u '' {i : Σ ν, M ν × M ν | i.1 < μ}) ≤
      span R (Set.range (symmetrizedVec c u)) :=
    span_mono (Set.image_subset_range _ _)
  have hmem : symmetrizedVec c u ⟨μ, s, t⟩ ∈ span R (Set.range (symmetrizedVec c u)) :=
    subset_span ⟨⟨μ, s, t⟩, rfl⟩
  have hdiff := sub_mem hmem (hmono hsub)
  rwa [sub_sub_cancel] at hdiff

omit [WellFoundedLT Λ] in
private theorem linearIndependent_symmetrizedVec (c : WeakCellularBasis R A M) (u : Rˣ)
    (hu : (u : R) = 2) :
    LinearIndependent R (symmetrizedVec c u) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  let s' := s.filter (fun j ↦ g j ≠ 0)
  have hs' : s'.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  obtain ⟨j₀, hj₀, hj₀_max⟩ := (s'.image Sigma.fst).exists_maximal (Finset.Nonempty.image hs' _)
  obtain ⟨k, hk_mem, hk_fst⟩ := Finset.mem_image.mp hj₀
  subst hk_fst
  have hmax : ∀ j ∈ s', ¬ k.1 < j.1 := fun j hj hlt ↦
    not_le_of_gt hlt (hj₀_max (Finset.mem_image_of_mem _ hj) (le_of_lt hlt))
  have hcoord : (∑ j ∈ s, c.basis.repr (g j • symmetrizedVec c u j) k) = 0 := by
    have h0 := congrArg (fun x ↦ c.basis.repr x k) hg
    simpa [Finsupp.sum_apply'] using h0
  have hsum : ∑ j ∈ s, c.basis.repr (g j • symmetrizedVec c u j) k = g k := by
    rw [Finset.sum_eq_single k]
    · rw [map_smul, smul_apply, smul_eq_mul]
      have h1 : c.basis.repr (symmetrizedVec c u k) k = 1 := by
        have := c.repr_eq_of_sub_mem_lowerSpan (symmetrizedVec_sub_basis_mem c u hu k.1 k.2.1 k.2.2)
          k.2.1 k.2.2
        simpa [Basis.repr_self] using this
      rw [h1, mul_one]
    · intro j hj hjk
      by_cases hgj : g j = 0
      · simp [hgj]
      · have hj' : j ∈ s' := Finset.mem_filter.mpr ⟨hj, hgj⟩
        have hnotlt : ¬ k.1 < j.1 := hmax j hj'
        have hdiff : symmetrizedVec c u j - c.basis j ∈ c.lowerSpan j.1 :=
          symmetrizedVec_sub_basis_mem c u hu j.1 j.2.1 j.2.2
        have hdiff_coord : c.basis.repr (symmetrizedVec c u j - c.basis j) k = 0 :=
          c.mem_lowerSpan_iff.1 hdiff k fun hlt ↦ hnotlt hlt
        simp only [map_sub, sub_apply, sub_eq_zero, Basis.repr_self, Finsupp.single_apply,
          hjk.symm, ↓reduceIte] at hdiff_coord
        simp [map_smul, hdiff_coord]
    · intro hk
      exact absurd (Finset.mem_filter.mp hk_mem).1 hk
  rw [hsum] at hcoord
  exact (Finset.mem_filter.mp hk_mem).2 hcoord

/-- When `IsUnit (2 : R)` and `(Λ, ≤)` is a well-founded partial order, any weakened cellular
basis symmetrizes via `2⁻¹ • (C_{s,t}^μ + i(C_{t,s}^μ))` to a strict Graham–Lehrer
`TauCeti.CellularBasis` with the same anti-involution. -/
noncomputable def toCellularBasis (c : WeakCellularBasis R A M) (h2 : IsUnit (2 : R)) :
    TauCeti.CellularBasis R A M :=
  let u := h2.unit
  let hu : (u : R) = 2 := h2.unit_spec
  let b' : Basis (Σ μ, M μ × M μ) R A :=
    Basis.mk (linearIndependent_symmetrizedVec c u hu)
      (le_of_eq (span_symmetrizedVec_eq_top c u hu).symm)
  { basis := b'
    antiInvolution := c.antiInvolution
    unop_antiInvolution_basis := fun μ s t ↦ by
      simp only [b', Basis.coe_mk, symmetrizedVec]
      simp [map_add, map_smul, add_comm]
    exists_mul_basis := fun a μ s ↦ by
      refine ⟨fun w ↦ c.basis.repr (a * c.basis ⟨μ, s, s⟩) ⟨μ, w, s⟩, fun t ↦ ?_⟩
      have hb' (ν : Λ) (x y : M ν) : b' ⟨ν, x, y⟩ = symmetrizedVec c u ⟨ν, x, y⟩ := by
        simp [b']
      have hspan : span R (b' '' {i : Σ ν, M ν × M ν | i.1 < μ}) = c.lowerSpan μ := by
        convert span_symmetrizedVec_below c u hu μ using 2
        ext y
        simp [hb']
      rw [hspan, hb']
      have h1 : a * (symmetrizedVec c u ⟨μ, s, t⟩ - c.basis ⟨μ, s, t⟩) ∈ c.lowerSpan μ :=
        c.mul_mem_lowerSpan a (symmetrizedVec_sub_basis_mem c u hu μ s t)
      have h2' : a * c.basis ⟨μ, s, t⟩ -
          ∑ w, c.basis.repr (a * c.basis ⟨μ, s, s⟩) ⟨μ, w, s⟩ • c.basis ⟨μ, w, t⟩ ∈
          c.lowerSpan μ :=
        c.mul_basis_sub_sum_mem' a μ s t
      have h3 : ∑ w, c.basis.repr (a * c.basis ⟨μ, s, s⟩) ⟨μ, w, s⟩ •
          (c.basis ⟨μ, w, t⟩ - symmetrizedVec c u ⟨μ, w, t⟩) ∈ c.lowerSpan μ :=
        sum_mem fun w _ ↦ smul_mem _ _ (neg_mem_iff.mp <| by
          simpa using symmetrizedVec_sub_basis_mem c u hu μ w t)
      have htot := add_mem (add_mem h1 h2') h3
      have heq : a * (symmetrizedVec c u ⟨μ, s, t⟩ - c.basis ⟨μ, s, t⟩) +
          (a * c.basis ⟨μ, s, t⟩ -
            ∑ w, c.basis.repr (a * c.basis ⟨μ, s, s⟩) ⟨μ, w, s⟩ • c.basis ⟨μ, w, t⟩) +
          ∑ w, c.basis.repr (a * c.basis ⟨μ, s, s⟩) ⟨μ, w, s⟩ •
            (c.basis ⟨μ, w, t⟩ - symmetrizedVec c u ⟨μ, w, t⟩) =
          a * symmetrizedVec c u ⟨μ, s, t⟩ -
            ∑ w, c.basis.repr (a * c.basis ⟨μ, s, s⟩) ⟨μ, w, s⟩ • b' ⟨μ, w, t⟩ := by
        simp only [hb', mul_sub, Finset.sum_sub_distrib, smul_sub]
        abel
      rwa [heq] at htot }

@[simp]
theorem toCellularBasis_antiInvolution (c : WeakCellularBasis R A M) (h2 : IsUnit (2 : R)) :
    (c.toCellularBasis h2).antiInvolution = c.antiInvolution := (rfl)

/-- Explicit formula for the symmetrized basis vector `(c.toCellularBasis h2).basis ⟨μ, s, t⟩`. -/
theorem toCellularBasis_basis_apply (c : WeakCellularBasis R A M) (h2 : IsUnit (2 : R))
    (μ : Λ) (s t : M μ) :
    (c.toCellularBasis h2).basis ⟨μ, s, t⟩ =
      ((h2.unit⁻¹ : Rˣ) : R) •
        (c.basis ⟨μ, s, t⟩ + (c.antiInvolution (c.basis ⟨μ, t, s⟩)).unop) := by
  simp [toCellularBasis, symmetrizedVec]

/-- Each symmetrized basis vector is congruent to the original basis vector modulo
`c.lowerSpan μ`. -/
theorem toCellularBasis_basis_sub_mem_lowerSpan (c : WeakCellularBasis R A M) (h2 : IsUnit (2 : R))
    (μ : Λ) (s t : M μ) :
    (c.toCellularBasis h2).basis ⟨μ, s, t⟩ - c.basis ⟨μ, s, t⟩ ∈ c.lowerSpan μ := by
  have hb : (c.toCellularBasis h2).basis ⟨μ, s, t⟩ = symmetrizedVec c h2.unit ⟨μ, s, t⟩ := by
    simp [toCellularBasis]
  rw [hb]
  exact symmetrizedVec_sub_basis_mem c h2.unit h2.unit_spec μ s t

/-- Symmetrization preserves the open cell ideals `A(< μ)`. -/
@[simp]
theorem toCellularBasis_lowerSpan (c : WeakCellularBasis R A M) (h2 : IsUnit (2 : R)) (μ : Λ) :
    (c.toCellularBasis h2).lowerSpan μ = c.lowerSpan μ := by
  rw [(c.toCellularBasis h2).lowerSpan_def]
  convert span_symmetrizedVec_below c h2.unit h2.unit_spec μ using 2
  ext x
  simp [toCellularBasis]

/-- Symmetrization preserves the matrix cell representations `cellRep μ`. -/
@[simp]
theorem toCellularBasis_cellRep [∀ μ, DecidableEq (M μ)] (c : WeakCellularBasis R A M)
    (h2 : IsUnit (2 : R)) (μ : Λ) :
    (c.toCellularBasis h2).cellRep μ = c.cellRep μ := by
  classical
  ext a u s
  let b' := (c.toCellularBasis h2).basis
  have h1 : a * (b' ⟨μ, s, s⟩ - c.basis ⟨μ, s, s⟩) ∈ c.lowerSpan μ :=
    c.mul_mem_lowerSpan a (c.toCellularBasis_basis_sub_mem_lowerSpan h2 μ s s)
  have h2' : a * c.basis ⟨μ, s, s⟩ - ∑ w, c.cellRep μ a w s • c.basis ⟨μ, w, s⟩ ∈ c.lowerSpan μ :=
    c.mul_basis_sub_sum_mem a μ s s
  have h3 : ∑ w, c.cellRep μ a w s • (c.basis ⟨μ, w, s⟩ - b' ⟨μ, w, s⟩) ∈ c.lowerSpan μ :=
    sum_mem fun w _ ↦ smul_mem _ _
      (neg_mem_iff.mp <| by simpa using c.toCellularBasis_basis_sub_mem_lowerSpan h2 μ w s)
  have htot := add_mem (add_mem h1 h2') h3
  have heq : a * (b' ⟨μ, s, s⟩ - c.basis ⟨μ, s, s⟩) +
      (a * c.basis ⟨μ, s, s⟩ - ∑ w, c.cellRep μ a w s • c.basis ⟨μ, w, s⟩) +
      ∑ w, c.cellRep μ a w s • (c.basis ⟨μ, w, s⟩ - b' ⟨μ, w, s⟩) =
      a * b' ⟨μ, s, s⟩ - ∑ w, c.cellRep μ a w s • b' ⟨μ, w, s⟩ := by
    simp only [mul_sub, Finset.sum_sub_distrib, smul_sub]
    abel
  rw [heq, ← c.toCellularBasis_lowerSpan h2 μ] at htot
  have hcoord := (c.toCellularBasis h2).repr_eq_of_sub_mem_lowerSpan htot u s
  rw [(c.toCellularBasis h2).cellRep_apply, hcoord]
  simp [b', Finsupp.single_apply]

/-- Symmetrization preserves the Gram matrices `gramMatrix μ`. -/
@[simp]
theorem toCellularBasis_gramMatrix [∀ μ, DecidableEq (M μ)] (c : WeakCellularBasis R A M)
    (h2 : IsUnit (2 : R)) (μ : Λ) :
    (c.toCellularBasis h2).gramMatrix μ = c.gramMatrix μ := by
  ext t u
  have hG : (c.toCellularBasis h2).gramMatrix μ t u =
      (c.toCellularBasis h2).cellRep μ ((c.toCellularBasis h2).basis ⟨μ, t, t⟩) t u := by
    simpa using ((c.toCellularBasis h2).cellRep_basis μ t t u t).symm
  have hb := c.toCellularBasis_basis_sub_mem_lowerSpan h2 μ t t
  have hrep := c.cellRep_eq_of_sub_mem_lowerSpan hb
  rw [hG, c.toCellularBasis_cellRep h2 μ, hrep, ← c.gramMatrix_apply]

end Symmetrization

end WeakCellularBasis

end Algebra

module

public import TauCeti.RepresentationTheory.Continuous.Unitary.PositiveDefinite

/-!
# Functions of Positive Type on Groups and Cyclic Unitary GNS Triples

This module develops complex-valued functions of positive type (positive-definite functions) on
arbitrary groups, the positive-type domination relation $\psi \ll \varphi$, Toeplitz–Gram matrices,
automorphism invariance, trivial extensions from subgroups, the Dirac indicator function, Hermitian
symmetry and the Cauchy–Schwarz supremum bound, the Toeplitz–Gram `Matrix.PosSemidef`
characterizations, and cyclic unitary group Gelfand–Naimark–Segal (GNS) triples bridged directly to
`TauCeti`'s Kolmogorov GNS representation.

## Main declarations

* `Group.IsPositiveType`: predicate that $\varphi : \Gamma \to \mathbb{C}$ has real nonnegative
  finite Hermitian quadratic forms $\sum_{i,j} c_i \overline{c_j}\,\varphi(g_j^{-1} g_i)$.
* `Group.IsPositiveTypeDominated`: positive-type domination $\psi \ll \varphi$, defined by
  `Group.IsPositiveType (φ - ψ)`.
* `Group.posTypeMatrix`: the Toeplitz–Gram matrix $M(\varphi, g)_{i,j} = \varphi(g_i^{-1} g_j)$.
* `Group.diracIndicator`: the Dirac indicator function $\delta_1 : G \to \alpha$ at $1 \in G$.
* `Group.IsAutInvariant`: invariance $\varphi(g \cdot \gamma) = \varphi(\gamma)$ under an action by
  group automorphisms.
* `Subgroup.trivialExtension`: extension by zero $\widetilde{\psi} : \Gamma \to \mathbb{C}$ of a
  function $\psi : H \to \mathbb{C}$ on a subgroup $H \le \Gamma$.
* `Group.IsPositiveType.map_inv_eq_star`, `Group.IsPositiveType.norm_le_re_one`: Hermitian symmetry
  $\varphi(\gamma^{-1}) = \overline{\varphi(\gamma)}$ and Cauchy–Schwarz supremum bound
  $\|\varphi(\gamma)\| \le \mathrm{Re}\,\varphi(1)$.
* `Group.isPositiveType_iff_posSemidef`, `Group.isPositiveType_iff_posSemidef_inv_mul`,
  `Group.isPositiveType_iff_exists_isUnitary`: Toeplitz–Gram `Matrix.PosSemidef` and unitary matrix
  coefficient characterizations.
* `Group.GNSTriple`, `Group.IsPositiveType.gnsSpace`, `Group.IsPositiveType.gnsTriple`,
  `Group.nonempty_gnsTriple_iff`: cyclic unitary group GNS triples and canonical existence on
  `TauCeti`'s Kolmogorov GNS Hilbert space.

## Source correspondence

* Section (`sec:positive_type_defs`): module scope and group positive-definite foundations.
* Definition (`def:group_positive_type`): `Group.IsPositiveType`, `Group.isPositiveType_iff`,
  `Group.IsPositiveTypeDominated`, `Group.isPositiveTypeDominated_iff`,
  `Group.IsPositiveTypeDominated.isPositiveType_sub`, `Group.posTypeMatrix`,
  `Group.posTypeMatrix_def`, `Group.posTypeMatrix_apply`, `Group.posTypeMatrix_zero`,
  `Group.posTypeMatrix_add`, `Group.posTypeMatrix_smul`, `Group.posTypeMatrix_id`,
  `Group.IsAutInvariant`, `Group.isAutInvariant_iff`, `Group.isAutInvariant_const`,
  `Group.isAutInvariant_const_one`, `Group.exists_not_isAutInvariant`.
* Definition (`def:trivial_extension_and_dirac`): `Group.diracIndicator`,
  `Group.diracIndicator_def`, `Group.diracIndicator_one`, `Group.diracIndicator_of_ne_one`,
  `Group.diracIndicator_apply`, `Group.diracIndicator_inv`, `Subgroup.trivialExtension`,
  `Subgroup.trivialExtension_def`, `Subgroup.trivialExtension_of_mem`,
  `Subgroup.trivialExtension_of_notMem`, `Subgroup.trivialExtension_coe`,
  `Subgroup.trivialExtension_one`, `Subgroup.trivialExtension_zero`,
  `Subgroup.trivialExtension_add`, `Subgroup.trivialExtension_neg`,
  `Subgroup.trivialExtension_sub`, `Subgroup.trivialExtension_smul`,
  `Group.diracIndicator_eq_trivialExtension_bot`.
* Proposition (`prop:positive_type_symmetry_and_bound`): `Group.IsPositiveType.im_one_eq_zero`,
  `Group.IsPositiveType.zero_le_re_one`, `Group.IsPositiveType.coe_re_one`,
  `Group.IsPositiveType.zero_le_one`, `Group.IsPositiveType.norm_one_eq_re_one`,
  `Group.IsPositiveType.two_point_im_eq_zero`, `Group.IsPositiveType.two_point_re_nonneg_raw`,
  `Group.IsPositiveType.map_inv_eq_star`, `Group.IsPositiveType.norm_map_inv`,
  `Group.IsPositiveType.re_map_inv`, `Group.IsPositiveType.im_map_inv`,
  `Group.IsPositiveType.two_point_re_nonneg`, `Group.IsPositiveType.norm_sq_le_re_one_sq`,
  `Group.IsPositiveType.norm_le_re_one`, `Group.IsPositiveType.norm_le_norm_one`,
  `Group.IsPositiveType.re_le_re_one`, `Group.IsPositiveType.norm_le_one`,
  `Group.IsPositiveType.eq_one_of_re_eq_one`, `Group.IsPositiveType.eq_zero_of_re_one_eq_zero`,
  `Group.IsPositiveType.eq_zero_iff_re_one_eq_zero`,
  `Group.IsPositiveType.eq_zero_iff_map_one_eq_zero`,
  `Group.IsPositiveType.isHermitian_posTypeMatrix`,
  `Group.IsPositiveType.posSemidef_posTypeMatrix`, `Group.IsPositiveType.posSemidef_inv_mul`,
  `Group.isPositiveType_iff_posSemidef`, `Group.isPositiveType_iff_posSemidef_inv_mul`.
* Definition (`def:group_gns_triple`): `Group.GNSTriple`, `Group.GNSTriple.π`,
  `Group.GNSTriple.ξ`, `Group.GNSTriple.isUnitary`, `Group.GNSTriple.norm_ξ`,
  `Group.GNSTriple.cyclic`, `Group.GNSTriple.inner_π_ξ`, `Group.GNSTriple.norm_ξ_eq_one`,
  `Group.GNSTriple.inner_ξ_self`, `Group.GNSTriple.map_one`, `Group.GNSTriple.nontrivial`,
  `Group.GNSTriple.π_one`, `Group.GNSTriple.π_one_apply`, `Group.GNSTriple.π_mul_apply`,
  `Group.GNSTriple.π_apply_inv`, `Group.GNSTriple.inner_π_left`, `Group.GNSTriple.adjoint_π`,
  `Group.GNSTriple.inner_π_ξ_π_ξ`.
* Proposition (`prop:unitary_matrix_coeff_and_gns_witness`):
  `ContRepresentation.IsUnitary.isPositiveType_inner`, `Group.GNSTriple.isPositiveType`,
  `Group.isPositiveType_iff_exists_isUnitary`, `Group.IsPositiveType.gnsSpace`,
  `Group.IsPositiveType.gnsTriple`, `Group.IsPositiveType.gnsTriple_π`,
  `Group.IsPositiveType.gnsTriple_ξ`, `Group.nonempty_gnsTriple_iff`,
  `Group.isEmpty_gnsTriple_of_map_one_ne_one`, `Group.isEmpty_gnsTriple_zero`,
  `Group.not_isPositiveType_const_neg_one`, `Group.exists_not_isPositiveType`,
  `Group.not_isPositiveTypeDominated_zero_const_one`, `Group.exists_not_isPositiveTypeDominated`,
  `Group.signRepZMod2`, `Group.signRepZMod2_apply`, `Group.isUnitary_signRepZMod2`,
  `Group.signCharZMod2`, `Group.signCharZMod2_def`, `Group.signCharZMod2_apply`,
  `Group.signGNSTripleZMod2`, `Group.nonempty_gnsTriple_signCharZMod2`,
  `Group.signGNSTripleZMod2_π_ofAdd_one_ne_id`, `Group.isPositiveType_signCharZMod2`,
  `Group.signCharZMod2_ofAdd_one_ne_one`, `Group.exists_isPositiveType_zmod2`,
  `Group.two_smul_signCharZMod2_ne`, `Group.isPositiveTypeDominated_two_smul_signCharZMod2`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Group

section Definitions

/-- Let $\Gamma$ be a group. A complex-valued function $\varphi : \Gamma \to \mathbb{C}$ is *of
positive type* (or *positive definite*) if for every $n \in \mathbb{N}$, every tuple
$g : \mathrm{Fin}\,n \to \Gamma$, and every scalar tuple $c : \mathrm{Fin}\,n \to \mathbb{C}$, the
Hermitian quadratic form $\sum_{i,j} c_i \overline{c_j}\,\varphi(g_j^{-1} g_i)$ has zero imaginary
part and nonnegative real part. -/
def IsPositiveType {Γ : Type*} [Group Γ] (φ : Γ → ℂ) : Prop :=
  ∀ (n : ℕ) (g : Fin n → Γ) (c : Fin n → ℂ),
    (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * φ ((g j)⁻¹ * g i)).im = 0 ∧
      0 ≤ (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * φ ((g j)⁻¹ * g i)).re

@[simp, grind =]
lemma isPositiveType_iff {Γ : Type*} [Group Γ] (φ : Γ → ℂ) :
    IsPositiveType φ ↔
      ∀ (n : ℕ) (g : Fin n → Γ) (c : Fin n → ℂ),
        (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * φ ((g j)⁻¹ * g i)).im = 0 ∧
          0 ≤ (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * φ ((g j)⁻¹ * g i)).re :=
  Iff.rfl

/-- Let $\Gamma$ be a group and $\varphi, \psi : \Gamma \to \mathbb{C}$ be functions. We say that
$\psi$ is *dominated by* $\varphi$ in the positive-type order ($\psi \ll \varphi$) if the
difference $\varphi - \psi$ is of positive type on $\Gamma$. -/
def IsPositiveTypeDominated {Γ : Type*} [Group Γ] (φ ψ : Γ → ℂ) : Prop :=
  IsPositiveType (φ - ψ)

@[simp, grind =]
lemma isPositiveTypeDominated_iff {Γ : Type*} [Group Γ] (φ ψ : Γ → ℂ) :
    IsPositiveTypeDominated φ ψ ↔ IsPositiveType (φ - ψ) :=
  Iff.rfl

/-- If $\psi$ is dominated by $\varphi$ in the positive-type order, then $\varphi - \psi$ is of
positive type. -/
lemma IsPositiveTypeDominated.isPositiveType_sub {Γ : Type*} [Group Γ] {φ ψ : Γ → ℂ}
    (h : IsPositiveTypeDominated φ ψ) :
    IsPositiveType (φ - ψ) :=
  h

/-- Given a function $\varphi : \Gamma \to \mathbb{C}$ on a group $\Gamma$ and an indexed family
$g : \iota \to \Gamma$, the *Toeplitz–Gram matrix* `posTypeMatrix` $M(\varphi, g)$ is the
$\iota \times \iota$ complex matrix with $(i, j)$-entry $\varphi(g_i^{-1} g_j)$. -/
def posTypeMatrix {Γ ι : Type*} [Group Γ] (φ : Γ → ℂ) (g : ι → Γ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ φ ((g i)⁻¹ * g j)

/-- Definitional unfolding of `Group.posTypeMatrix`. -/
lemma posTypeMatrix_def {Γ ι : Type*} [Group Γ] (φ : Γ → ℂ) (g : ι → Γ) :
    posTypeMatrix φ g = Matrix.of fun i j ↦ φ ((g i)⁻¹ * g j) :=
  rfl

@[simp, grind =]
lemma posTypeMatrix_apply {Γ ι : Type*} [Group Γ] (φ : Γ → ℂ) (g : ι → Γ) (i j : ι) :
    posTypeMatrix φ g i j = φ ((g i)⁻¹ * g j) :=
  rfl

@[simp, grind =]
lemma posTypeMatrix_zero {Γ ι : Type*} [Group Γ] (g : ι → Γ) :
    posTypeMatrix (0 : Γ → ℂ) g = 0 := by
  ext i j
  rfl

/-- Formation of Toeplitz–Gram matrices commutes with pointwise addition. -/
lemma posTypeMatrix_add {Γ ι : Type*} [Group Γ] (φ₁ φ₂ : Γ → ℂ) (g : ι → Γ) :
    posTypeMatrix (φ₁ + φ₂) g = posTypeMatrix φ₁ g + posTypeMatrix φ₂ g := by
  ext i j
  rfl

/-- Formation of Toeplitz–Gram matrices commutes with scalar multiplication. -/
lemma posTypeMatrix_smul {Γ ι R : Type*} [Group Γ] [Semiring R] [Module R ℂ]
    (r : R) (φ : Γ → ℂ) (g : ι → Γ) :
    posTypeMatrix (r • φ) g = r • posTypeMatrix φ g := by
  ext i j
  rfl

/-- The Toeplitz–Gram matrix along the identity indexing on $\Gamma$ is the full group kernel
$(x, y) \mapsto \varphi(x^{-1} y)$. -/
lemma posTypeMatrix_id {Γ : Type*} [Group Γ] (φ : Γ → ℂ) :
    posTypeMatrix φ id = Matrix.of fun x y : Γ ↦ φ (x⁻¹ * y) :=
  rfl

/-- The *Dirac indicator function* $\delta_1 : G \to \alpha$ at the identity element $1 \in G$,
taking value $1$ at $g = 1$ and $0$ at every $g \ne 1$. -/
noncomputable def diracIndicator (G : Type*) [One G] {α : Type*} [Zero α] [One α] (g : G) : α := by
  classical
  exact if g = 1 then 1 else 0

/-- Definitional unfolding of `Group.diracIndicator` with classical decidability. -/
lemma diracIndicator_def (G : Type*) [One G] {α : Type*} [Zero α] [One α] (g : G) :
    (diracIndicator G g : α) = (by classical exact if g = 1 then 1 else 0) :=
  rfl

@[simp, grind =]
lemma diracIndicator_one {G : Type*} [One G] {α : Type*} [Zero α] [One α] :
    diracIndicator G (1 : G) = (1 : α) := by
  classical
  simp only [diracIndicator, ↓reduceIte]

/-- Evaluation of `Group.diracIndicator` at a non-identity element $g \ne 1$. -/
lemma diracIndicator_of_ne_one {G : Type*} [One G] {α : Type*} [Zero α] [One α]
    {g : G} (hg : g ≠ 1) :
    diracIndicator G g = (0 : α) := by
  classical
  simp only [diracIndicator, hg, ↓reduceIte]

/-- Conditional `if`-expression characterization of `Group.diracIndicator` given
`[Decidable (g = 1)]`. -/
lemma diracIndicator_apply {G : Type*} [One G] {α : Type*} [Zero α] [One α]
    (g : G) [Decidable (g = 1)] :
    diracIndicator G g = if g = 1 then (1 : α) else 0 := by
  by_cases hg : g = 1 <;> simp [hg, diracIndicator_of_ne_one]

@[simp, grind =]
lemma diracIndicator_inv {G : Type*} [DivisionMonoid G] {α : Type*} [Zero α] [One α] (g : G) :
    (diracIndicator G g⁻¹ : α) = diracIndicator G g := by
  classical
  simp only [diracIndicator, inv_eq_one]

/-- A function $\varphi : \Gamma \to \mathbb{C}$ is *$G$-invariant* under an action of a group $G$
on $\Gamma$ by group automorphisms if $\varphi(g \cdot \gamma) = \varphi(\gamma)$ for all $g \in G$
and $\gamma \in \Gamma$. -/
def IsAutInvariant {Γ : Type*} [Group Γ] (G : Type*) [Group G] [MulDistribMulAction G Γ]
    (φ : Γ → ℂ) : Prop :=
  ∀ (g : G) (γ : Γ), φ (g • γ) = φ γ

@[simp, grind =]
lemma isAutInvariant_iff {Γ : Type*} [Group Γ] (G : Type*) [Group G] [MulDistribMulAction G Γ]
    (φ : Γ → ℂ) :
    IsAutInvariant G φ ↔ ∀ (g : G) (γ : Γ), φ (g • γ) = φ γ :=
  Iff.rfl

/-- Every constant function on $\Gamma$ is $G$-invariant under any group action by automorphisms. -/
lemma isAutInvariant_const {Γ : Type*} [Group Γ] (G : Type*) [Group G] [MulDistribMulAction G Γ]
    (c : ℂ) :
    IsAutInvariant G (fun _ : Γ ↦ c) :=
  fun _ _ ↦ rfl

/-- The constant function $1$ on $\Gamma$ is $G$-invariant under any group action by
automorphisms. -/
lemma isAutInvariant_const_one {Γ : Type*} [Group Γ] (G : Type*) [Group G]
    [MulDistribMulAction G Γ] :
    IsAutInvariant G (fun _ : Γ ↦ (1 : ℂ)) :=
  isAutInvariant_const G 1

/-- If the $G$-action on $\Gamma$ moves at least one element, there exists a function
$\varphi : \Gamma \to \mathbb{C}$ that is not $G$-invariant. -/
lemma exists_not_isAutInvariant {Γ : Type*} [Group Γ] {G : Type*} [Group G]
    [MulDistribMulAction G Γ] (h : ∃ (g : G) (γ : Γ), g • γ ≠ γ) :
    ∃ φ : Γ → ℂ, ¬ IsAutInvariant G φ := by
  classical
  rcases h with ⟨g, γ, hgγ⟩
  refine ⟨fun x ↦ if x = γ then 1 else 0, fun hinv ↦ ?_⟩
  have h1 := hinv g γ
  simp [hgγ] at h1

end Definitions

end Group

namespace Subgroup

section TrivialExtension

variable {Γ : Type*} [Group Γ]

/-- Given a subgroup $H \le \Gamma$ and a function $\psi : H \to \mathbb{C}$, the *trivial
extension* $\widetilde{\psi} : \Gamma \to \mathbb{C}$ agrees with $\psi$ on $H$ and vanishes outside
$H$. -/
noncomputable def trivialExtension (H : Subgroup Γ) (ψ : H → ℂ) (γ : Γ) : ℂ := by
  classical
  exact if h : γ ∈ H then ψ ⟨γ, h⟩ else 0

/-- Conditional `dite` characterization of `Subgroup.trivialExtension` given
`[Decidable (γ ∈ H)]`. -/
lemma trivialExtension_def (H : Subgroup Γ) (ψ : H → ℂ) (γ : Γ) [Decidable (γ ∈ H)] :
    trivialExtension H ψ γ = if h : γ ∈ H then ψ ⟨γ, h⟩ else 0 := by
  classical
  by_cases h : γ ∈ H <;> simp [trivialExtension, h]

@[simp, grind =]
lemma trivialExtension_of_mem (H : Subgroup Γ) (ψ : H → ℂ) {γ : Γ} (h : γ ∈ H) :
    trivialExtension H ψ γ = ψ ⟨γ, h⟩ := by
  classical
  simp only [trivialExtension, h, ↓reduceDIte]

@[simp, grind =]
lemma trivialExtension_of_notMem (H : Subgroup Γ) (ψ : H → ℂ) {γ : Γ} (h : γ ∉ H) :
    trivialExtension H ψ γ = 0 := by
  classical
  simp only [trivialExtension, h, ↓reduceDIte]

/-- Evaluating `Subgroup.trivialExtension` at a coerced subgroup element `x : H` recovers `ψ x`. -/
lemma trivialExtension_coe (H : Subgroup Γ) (ψ : H → ℂ) (x : H) :
    trivialExtension H ψ (x : Γ) = ψ x :=
  trivialExtension_of_mem H ψ x.property

@[simp high]
lemma trivialExtension_one (H : Subgroup Γ) (ψ : H → ℂ) :
    trivialExtension H ψ 1 = ψ 1 :=
  trivialExtension_of_mem H ψ H.one_mem

@[simp, grind =]
lemma trivialExtension_zero (H : Subgroup Γ) :
    trivialExtension H (0 : H → ℂ) = 0 := by
  ext γ
  by_cases h : γ ∈ H <;> simp [h]

/-- Trivial extension from a subgroup $H \le \Gamma$ commutes with pointwise addition. -/
lemma trivialExtension_add (H : Subgroup Γ) (ψ₁ ψ₂ : H → ℂ) :
    trivialExtension H (ψ₁ + ψ₂) = trivialExtension H ψ₁ + trivialExtension H ψ₂ := by
  ext γ
  by_cases h : γ ∈ H <;> simp [h]

/-- Trivial extension from a subgroup $H \le \Gamma$ commutes with pointwise negation. -/
lemma trivialExtension_neg (H : Subgroup Γ) (ψ : H → ℂ) :
    trivialExtension H (-ψ) = -trivialExtension H ψ := by
  ext γ
  by_cases h : γ ∈ H <;> simp [h]

/-- Trivial extension from a subgroup $H \le \Gamma$ commutes with pointwise subtraction. -/
lemma trivialExtension_sub (H : Subgroup Γ) (ψ₁ ψ₂ : H → ℂ) :
    trivialExtension H (ψ₁ - ψ₂) = trivialExtension H ψ₁ - trivialExtension H ψ₂ := by
  ext γ
  by_cases h : γ ∈ H <;> simp [h]

/-- Trivial extension from a subgroup $H \le \Gamma$ commutes with scalar multiplication. -/
lemma trivialExtension_smul (H : Subgroup Γ) {R : Type*} [Semiring R] [Module R ℂ]
    (r : R) (ψ : H → ℂ) :
    trivialExtension H (r • ψ) = r • trivialExtension H ψ := by
  ext γ
  by_cases h : γ ∈ H <;> simp [h]

end TrivialExtension

end Subgroup

/-- On any group $\Gamma$, the complex-valued Dirac indicator coincides with the trivial extension
of the constant function $1$ from the bottom subgroup $\bot \le \Gamma$. -/
lemma Group.diracIndicator_eq_trivialExtension_bot {Γ : Type*} [Group Γ] :
    (Group.diracIndicator Γ : Γ → ℂ) = Subgroup.trivialExtension (⊥ : Subgroup Γ) (fun _ ↦ 1) := by
  ext γ
  by_cases h : γ = 1
  · subst h
    simp only [Group.diracIndicator_one, Subgroup.trivialExtension_one]
  · have hbot : γ ∉ (⊥ : Subgroup Γ) := by simpa [Subgroup.mem_bot] using h
    rw [Group.diracIndicator_of_ne_one h, Subgroup.trivialExtension_of_notMem _ _ hbot]

namespace Group

namespace IsPositiveType

section SymmetryAndBounds

variable {Γ : Type*} [Group Γ] {φ : Γ → ℂ}

/-- If $\varphi : \Gamma \to \mathbb{C}$ is of positive type on a group $\Gamma$, then
$\mathrm{Im}\,\varphi(1) = 0$. -/
lemma im_one_eq_zero (hφ : IsPositiveType φ) : (φ 1).im = 0 := by
  have h := (hφ 1 (fun _ ↦ 1) (fun _ ↦ 1)).1
  simpa using h

/-- If $\varphi : \Gamma \to \mathbb{C}$ is of positive type on a group $\Gamma$, then
$0 \le \mathrm{Re}\,\varphi(1)$. -/
lemma zero_le_re_one (hφ : IsPositiveType φ) : 0 ≤ (φ 1).re := by
  have h := (hφ 1 (fun _ ↦ 1) (fun _ ↦ 1)).2
  simpa using h

/-- If $\varphi : \Gamma \to \mathbb{C}$ is of positive type on a group $\Gamma$, then $\varphi(1)$
equals its real part coerced to $\mathbb{C}$. -/
lemma coe_re_one (hφ : IsPositiveType φ) : ((φ 1).re : ℂ) = φ 1 := by
  apply Complex.ext <;> simp [hφ.im_one_eq_zero]

/-- If $\varphi : \Gamma \to \mathbb{C}$ is of positive type on a group $\Gamma$, then
$0 \le \varphi(1)$ in the complex order. -/
lemma zero_le_one (hφ : IsPositiveType φ) : (0 : ℂ) ≤ φ 1 :=
  Complex.nonneg_iff.mpr ⟨hφ.zero_le_re_one, hφ.im_one_eq_zero.symm⟩

/-- If $\varphi : \Gamma \to \mathbb{C}$ is of positive type on a group $\Gamma$, then
$\|\varphi(1)\| = \mathrm{Re}\,\varphi(1)$. -/
lemma norm_one_eq_re_one (hφ : IsPositiveType φ) : ‖φ 1‖ = (φ 1).re :=
  calc
    ‖φ 1‖ = ‖((φ 1).re : ℂ)‖ := by rw [hφ.coe_re_one]
    _ = (φ 1).re := by rw [Complex.norm_real, Real.norm_of_nonneg hφ.zero_le_re_one]

/-- Vanishing of the imaginary part of the two-point Hermitian quadratic form for a function of
positive type. -/
lemma two_point_im_eq_zero (hφ : IsPositiveType φ) (g₀ g₁ : Γ) (c₀ c₁ : ℂ) :
    (c₀ * star c₀ * φ 1 + c₀ * star c₁ * φ (g₁⁻¹ * g₀) +
      (c₁ * star c₀ * φ (g₀⁻¹ * g₁) + c₁ * star c₁ * φ 1)).im = 0 := by
  have h := (hφ 2 ![g₀, g₁] ![c₀, c₁]).1
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inv_mul_cancel] using h

/-- Nonnegativity of the real part of the two-point Hermitian quadratic form for a function of
positive type. -/
lemma two_point_re_nonneg_raw (hφ : IsPositiveType φ) (g₀ g₁ : Γ) (c₀ c₁ : ℂ) :
    0 ≤ (c₀ * star c₀ * φ 1 + c₀ * star c₁ * φ (g₁⁻¹ * g₀) +
      (c₁ * star c₀ * φ (g₀⁻¹ * g₁) + c₁ * star c₁ * φ 1)).re := by
  have h := (hφ 2 ![g₀, g₁] ![c₀, c₁]).2
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inv_mul_cancel] using h

/-- Let $\varphi : \Gamma \to \mathbb{C}$ be of positive type on a group $\Gamma$. Then $\varphi$
satisfies Hermitian symmetry $\varphi(\gamma^{-1}) = \overline{\varphi(\gamma)}$ for every
$\gamma \in \Gamma$. -/
lemma map_inv_eq_star (hφ : IsPositiveType φ) (γ : Γ) : φ γ⁻¹ = star (φ γ) := by
  have h1 := hφ.two_point_im_eq_zero 1 γ 1 1
  have hI := hφ.two_point_im_eq_zero 1 γ 1 Complex.I
  simp only [inv_one, one_mul, mul_one, star_one, Complex.star_def,
    Complex.conj_I, Complex.add_im, Complex.mul_im, Complex.mul_re,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    hφ.im_one_eq_zero] at h1 hI
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]
    linarith
  · simp only [Complex.star_def, Complex.conj_im]
    linarith

/-- Norm invariance under inversion for a function of positive type. -/
lemma norm_map_inv (hφ : IsPositiveType φ) (γ : Γ) : ‖φ γ⁻¹‖ = ‖φ γ‖ := by
  rw [hφ.map_inv_eq_star, norm_star]

/-- Real-part invariance under inversion for a function of positive type. -/
lemma re_map_inv (hφ : IsPositiveType φ) (γ : Γ) : (φ γ⁻¹).re = (φ γ).re := by
  rw [hφ.map_inv_eq_star, Complex.star_def, Complex.conj_re]

/-- Imaginary-part antisymmetry under inversion for a function of positive type. -/
lemma im_map_inv (hφ : IsPositiveType φ) (γ : Γ) : (φ γ⁻¹).im = -(φ γ).im := by
  rw [hφ.map_inv_eq_star, Complex.star_def, Complex.conj_im]

/-- Simplified two-point real quadratic form inequality for a function of positive type. -/
lemma two_point_re_nonneg (hφ : IsPositiveType φ) (γ : Γ) (a b : ℂ) :
    0 ≤ (Complex.normSq a + Complex.normSq b) * (φ 1).re +
      2 * (a * star b * φ γ).re := by
  have h := hφ.two_point_re_nonneg_raw 1 γ⁻¹ a b
  have hsym : φ γ⁻¹ = star (φ γ) := hφ.map_inv_eq_star γ
  have h_cross : (b * star a * φ γ⁻¹).re = (a * star b * φ γ).re := by
    rw [hsym]
    have h_conj : star (a * star b * φ γ) = b * star a * star (φ γ) := by
      simp [mul_comm, mul_left_comm]
    rw [← h_conj, Complex.star_def, Complex.conj_re]
  have ha : (a * star a * φ 1).re = Complex.normSq a * (φ 1).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.re_ofReal_mul]
  have hb : (b * star b * φ 1).re = Complex.normSq b * (φ 1).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.re_ofReal_mul]
  simp only [inv_inv, mul_one, inv_one, one_mul, Complex.add_re] at h
  linarith

/-- Let $\varphi : \Gamma \to \mathbb{C}$ be of positive type on a group $\Gamma$. Then
$\|\varphi(\gamma)\|^2 \le (\mathrm{Re}\,\varphi(1))^2$ for every $\gamma \in \Gamma$. -/
lemma norm_sq_le_re_one_sq (hφ : IsPositiveType φ) (γ : Γ) :
    ‖φ γ‖ ^ 2 ≤ (φ 1).re ^ 2 := by
  have h := hφ.two_point_re_nonneg γ (star (φ γ)) (-(φ 1).re)
  have h_prod : (star (φ γ) * star (-(φ 1).re : ℂ) * φ γ).re =
      -(φ 1).re * Complex.normSq (φ γ) := by
    have h1 : star (φ γ) * star (-(φ 1).re : ℂ) * φ γ =
        (-(φ 1).re : ℂ) * (φ γ * star (φ γ)) := by
      simp [mul_comm, mul_left_comm]
    rw [h1, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have ha : Complex.normSq (star (φ γ)) = Complex.normSq (φ γ) := Complex.normSq_conj (φ γ)
  have hb : Complex.normSq (-(φ 1).re : ℂ) = (φ 1).re ^ 2 := by
    rw [← Complex.ofReal_neg, Complex.normSq_ofReal]
    ring
  rw [ha, hb, h_prod] at h
  by_cases h0 : (φ 1).re = 0
  · rw [h0] at h ⊢
    have h_neg := hφ.two_point_re_nonneg γ (star (φ γ)) (-1)
    have hp2 : (star (φ γ) * star (-1 : ℂ) * φ γ).re = -Complex.normSq (φ γ) := by
      have h2 : star (φ γ) * star (-1 : ℂ) * φ γ = -(φ γ * star (φ γ)) := by
        simp [mul_comm]
      rw [h2, Complex.star_def, Complex.mul_conj, Complex.neg_re, Complex.ofReal_re]
    rw [h0, ha, hp2] at h_neg
    simp only [mul_zero, zero_add] at h_neg
    rw [← Complex.normSq_eq_norm_sq]
    linarith
  · have h_pos : 0 < (φ 1).re := lt_of_le_of_ne hφ.zero_le_re_one (Ne.symm h0)
    rw [← Complex.normSq_eq_norm_sq]
    nlinarith

/-- Let $\varphi : \Gamma \to \mathbb{C}$ be of positive type on a group $\Gamma$. Then
$\|\varphi(\gamma)\| \le \mathrm{Re}\,\varphi(1)$ for every $\gamma \in \Gamma$. -/
lemma norm_le_re_one (hφ : IsPositiveType φ) (γ : Γ) :
    ‖φ γ‖ ≤ (φ 1).re := by
  have h := hφ.norm_sq_le_re_one_sq γ
  nlinarith [norm_nonneg (φ γ), hφ.zero_le_re_one]

/-- For any function $\varphi : \Gamma \to \mathbb{C}$ of positive type on a group $\Gamma$,
$\|\varphi(\gamma)\| \le \|\varphi(1)\|$ for every $\gamma \in \Gamma$. -/
lemma norm_le_norm_one (hφ : IsPositiveType φ) (γ : Γ) :
    ‖φ γ‖ ≤ ‖φ 1‖ := by
  rw [hφ.norm_one_eq_re_one]
  exact hφ.norm_le_re_one γ

/-- For any function $\varphi : \Gamma \to \mathbb{C}$ of positive type on a group $\Gamma$,
$\mathrm{Re}\,\varphi(\gamma) \le \mathrm{Re}\,\varphi(1)$ for every $\gamma \in \Gamma$. -/
lemma re_le_re_one (hφ : IsPositiveType φ) (γ : Γ) :
    (φ γ).re ≤ (φ 1).re :=
  (Complex.re_le_norm (φ γ)).trans (hφ.norm_le_re_one γ)

/-- Let $\varphi : \Gamma \to \mathbb{C}$ be a normalized function of positive type
($\varphi(1) = 1$) on a group $\Gamma$. Then $\|\varphi(\gamma)\| \le 1$ for every
$\gamma \in \Gamma$. -/
lemma norm_le_one (hφ : IsPositiveType φ) (h1 : φ 1 = 1) (γ : Γ) :
    ‖φ γ‖ ≤ 1 := by
  simpa [h1] using hφ.norm_le_re_one γ

/-- If $\varphi : \Gamma \to \mathbb{C}$ is of positive type with $\varphi(1) = 1$ and
$\mathrm{Re}\,\varphi(\gamma) = 1$, then $\varphi(\gamma) = 1$. -/
lemma eq_one_of_re_eq_one (hφ : IsPositiveType φ) (h1 : φ 1 = 1)
    {γ : Γ} (hre : (φ γ).re = 1) :
    φ γ = 1 := by
  have hsq := hφ.norm_sq_le_re_one_sq γ
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h1, Complex.one_re, one_pow, hre] at hsq
  have him : (φ γ).im = 0 := by nlinarith [sq_nonneg (φ γ).im]
  exact Complex.ext hre him

/-- If $\varphi : \Gamma \to \mathbb{C}$ is of positive type and $\mathrm{Re}\,\varphi(1) = 0$,
then $\varphi = 0$. -/
lemma eq_zero_of_re_one_eq_zero (hφ : IsPositiveType φ) (h0 : (φ 1).re = 0) :
    φ = 0 := by
  ext γ
  exact norm_le_zero_iff.mp (h0 ▸ hφ.norm_le_re_one γ)

/-- Let $\varphi : \Gamma \to \mathbb{C}$ be of positive type on a group $\Gamma$. Then $\varphi$
vanishes identically on $\Gamma$ if and only if $\mathrm{Re}\,\varphi(1) = 0$. -/
lemma eq_zero_iff_re_one_eq_zero (hφ : IsPositiveType φ) :
    φ = 0 ↔ (φ 1).re = 0 :=
  ⟨fun h ↦ by simp [h], hφ.eq_zero_of_re_one_eq_zero⟩

/-- A function $\varphi : \Gamma \to \mathbb{C}$ of positive type vanishes identically on $\Gamma$
if and only if $\varphi(1) = 0$. -/
lemma eq_zero_iff_map_one_eq_zero (hφ : IsPositiveType φ) :
    φ = 0 ↔ φ 1 = 0 :=
  ⟨fun h ↦ by simp [h], fun h1 ↦ hφ.eq_zero_of_re_one_eq_zero (by simp [h1])⟩

end SymmetryAndBounds

section PosSemidef

variable {Γ : Type*} [Group Γ] {φ : Γ → ℂ}

/-- If $\varphi : \Gamma \to \mathbb{C}$ is of positive type on $\Gamma$, then for any index type
$\iota$ and family $g : \iota \to \Gamma$, the Toeplitz–Gram matrix `posTypeMatrix φ g` is
Hermitian. -/
lemma isHermitian_posTypeMatrix {ι : Type*} (hφ : IsPositiveType φ) (g : ι → Γ) :
    (posTypeMatrix φ g).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, posTypeMatrix_apply]
  rw [← hφ.map_inv_eq_star, mul_inv_rev, inv_inv]

/-- If $\varphi : \Gamma \to \mathbb{C}$ is of positive type on $\Gamma$, then for any index type
$\iota$ and family $g : \iota \to \Gamma$, the Toeplitz–Gram matrix `posTypeMatrix φ g` is positive
semidefinite. -/
theorem posSemidef_posTypeMatrix {ι : Type*} (hφ : IsPositiveType φ) (g : ι → Γ) :
    (posTypeMatrix φ g).PosSemidef := by
  classical
  refine ⟨hφ.isHermitian_posTypeMatrix g, fun x ↦ ?_⟩
  let e : Fin x.support.card ≃ x.support := x.support.equivFin.symm
  have h_sum :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * posTypeMatrix φ g i j * xj) =
        ∑ b : Fin x.support.card, ∑ a : Fin x.support.card,
          x (e b) * star (x (e a)) * φ ((g (e a))⁻¹ * g (e b)) := by
    simp only [Finsupp.sum, posTypeMatrix_apply]
    rw [← Finset.sum_coe_sort x.support]
    have h_inner (u : x.support) :
        (∑ j ∈ x.support, star (x u.val) * φ ((g u.val)⁻¹ * g j) * x j) =
          ∑ b : Fin x.support.card, star (x u.val) * φ ((g u.val)⁻¹ * g (e b)) * x (e b) := by
      rw [← Finset.sum_coe_sort x.support]
      exact (Equiv.sum_comp e fun v : x.support ↦
        star (x u.val) * φ ((g u.val)⁻¹ * g v.val) * x v.val).symm
    simp_rw [h_inner]
    rw [← Equiv.sum_comp e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [h_sum]
  have hpos := hφ x.support.card (fun k ↦ g (e k)) (fun k ↦ x (e k))
  exact Complex.nonneg_iff.mpr ⟨hpos.2, hpos.1.symm⟩

/-- If $\varphi : \Gamma \to \mathbb{C}$ is of positive type on $\Gamma$, then the full group
kernel $(x, y) \mapsto \varphi(x^{-1} y)$ is positive semidefinite. -/
theorem posSemidef_inv_mul (hφ : IsPositiveType φ) :
    (Matrix.of fun x y : Γ ↦ φ (x⁻¹ * y)).PosSemidef := by
  rw [← posTypeMatrix_id]
  exact hφ.posSemidef_posTypeMatrix id

end PosSemidef

end IsPositiveType

section PosSemidefCharacterizations

universe u

/-- **Positive-semidefinite Toeplitz–Gram matrix characterization**: a function
$\varphi : \Gamma \to \mathbb{C}$ on a group $\Gamma$ is of positive type if and only if
`posTypeMatrix φ g` is positive semidefinite for every $n \in \mathbb{N}$ and tuple
$g : \mathrm{Fin}\,n \to \Gamma$. -/
theorem isPositiveType_iff_posSemidef {Γ : Type*} [Group Γ] (φ : Γ → ℂ) :
    IsPositiveType φ ↔ ∀ (n : ℕ) (g : Fin n → Γ), (posTypeMatrix φ g).PosSemidef := by
  refine ⟨fun hφ n g ↦ hφ.posSemidef_posTypeMatrix g, fun hM n g c ↦ ?_⟩
  let x : Fin n →₀ ℂ := Finsupp.equivFunOnFinite.symm c
  have hx := (hM n g).2 x
  have h_eq :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * posTypeMatrix φ g i j * xj) =
        ∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * φ ((g j)⁻¹ * g i) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have h_in (i : Fin n) :
        (x.sum fun j xj ↦ star (x i) * posTypeMatrix φ g i j * xj) =
          ∑ j : Fin n, star (c i) * φ ((g i)⁻¹ * g j) * c j := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [x]
    simp_rw [h_in]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h_eq] at hx
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hx
  exact ⟨him.symm, hre⟩

/-- A function $\varphi : \Gamma \to \mathbb{C}$ on a group $\Gamma$ is of positive type if and
only if the kernel $(x, y) \mapsto \varphi(x^{-1} y)$ indexed by $\Gamma$ is positive
semidefinite. -/
theorem isPositiveType_iff_posSemidef_inv_mul {Γ : Type*} [Group Γ] (φ : Γ → ℂ) :
    IsPositiveType φ ↔ (Matrix.of fun x y : Γ ↦ φ (x⁻¹ * y)).PosSemidef := by
  rw [isPositiveType_iff_posSemidef]
  refine ⟨fun h ↦ ?_, fun h n g ↦ ?_⟩
  · exact ((isPositiveType_iff_posSemidef φ).mpr h).posSemidef_inv_mul
  · exact h.submatrix g

/-- **Unitary matrix coefficient characterization of functions of positive type**: a function
$\varphi : \Gamma \to \mathbb{C}$ on a group $\Gamma$ is of positive type if and only if it is a
diagonal matrix coefficient $\gamma \mapsto \langle \xi, \pi(\gamma)\xi \rangle_{\mathbb{C}}$ of a
unitary representation $\pi$ on a complex Hilbert space in the universe of $\Gamma$. -/
theorem isPositiveType_iff_exists_isUnitary {Γ : Type u} [Group Γ] {φ : Γ → ℂ} :
    IsPositiveType φ ↔
      ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
        (_ : CompleteSpace V) (π : ContRepresentation ℂ Γ V) (ξ : V),
        π.IsUnitary ∧ ∀ γ, φ γ = ⟪ξ, π γ ξ⟫_ℂ :=
  (isPositiveType_iff_posSemidef_inv_mul φ).trans TauCeti.posSemidef_inv_mul_iff_exists_isUnitary

end PosSemidefCharacterizations

end Group

/-- For any unitary representation $\pi$ of a group $\Gamma$ on a complex inner product space $E$
and any vector $\xi \in E$, the diagonal matrix coefficient
$\gamma \mapsto \langle \xi, \pi(\gamma)\xi \rangle_{\mathbb{C}}$ is of positive type on
$\Gamma$. -/
theorem ContRepresentation.IsUnitary.isPositiveType_inner {Γ E : Type*} [Group Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {π : ContRepresentation ℂ Γ E}
    (hπ : π.IsUnitary) (ξ : E) :
    Group.IsPositiveType (fun γ : Γ ↦ ⟪ξ, π γ ξ⟫_ℂ) :=
  (Group.isPositiveType_iff_posSemidef_inv_mul _).mpr (hπ.posSemidef_inner_map_inv_mul ξ)

namespace Group

section GNSTriples

universe u

/-- A cyclic unitary group Gelfand–Naimark–Segal (GNS) triple $(\pi, \xi)$ on a complex Hilbert
space $H$ for a function $\varphi : \Gamma \to \mathbb{C}$ on a group $\Gamma$, consisting of a
unitary continuous representation $\pi$ of $\Gamma$ on $H$ together with a unit vector $\xi \in H$
whose $\pi(\Gamma)$-orbit spans a dense subspace of $H$ and whose diagonal matrix coefficient
$\langle \xi, \pi(\gamma)\xi \rangle_{\mathbb{C}}$ reproduces $\varphi(\gamma)$ for all
$\gamma \in \Gamma$. -/
@[ext]
structure GNSTriple {Γ : Type*} [Group Γ] (φ : Γ → ℂ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The unitary representation $\pi$ of $\Gamma$ on $H$. -/
  π : ContRepresentation ℂ Γ H
  /-- The distinguished cyclic unit vector $\xi \in H$. -/
  ξ : H
  /-- The representation $\pi$ preserves the complex inner product on $H$. -/
  isUnitary : π.IsUnitary
  /-- The distinguished vector $\xi$ has unit norm $\|\xi\| = 1$. -/
  norm_ξ : ‖ξ‖ = 1
  /-- The $\mathbb{C}$-linear span of $\{\pi(\gamma)\xi \mid \gamma \in \Gamma\}$ is dense
  in $H$. -/
  cyclic : (Submodule.span ℂ (Set.range fun γ : Γ ↦ π γ ξ)).topologicalClosure = ⊤
  /-- The diagonal matrix coefficient at $\xi$ reproduces $\varphi$. -/
  inner_π_ξ : ∀ γ : Γ, ⟪ξ, π γ ξ⟫_ℂ = φ γ

namespace GNSTriple

variable {Γ : Type*} [Group Γ] {φ : Γ → ℂ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[simp, grind =]
lemma norm_ξ_eq_one (T : GNSTriple φ H) : ‖T.ξ‖ = 1 :=
  T.norm_ξ

/-- In a cyclic unitary group GNS triple, $\langle \xi, \xi \rangle_{\mathbb{C}} = 1$. -/
lemma inner_ξ_self (T : GNSTriple φ H) : ⟪T.ξ, T.ξ⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), T.norm_ξ]
  norm_num

/-- In a group GNS triple, $\pi(1)$ is the identity continuous linear operator on $H$. -/
lemma π_one (T : GNSTriple φ H) : T.π 1 = ContinuousLinearMap.id ℂ H :=
  map_one T.π

/-- Applying $\pi(1)$ in a group GNS triple fixes every vector $x \in H$. -/
lemma π_one_apply (T : GNSTriple φ H) (x : H) : T.π 1 x = x := by
  rw [T.π_one, ContinuousLinearMap.id_apply]

/-- Pointwise multiplicativity $\pi(\alpha \beta) x = \pi(\alpha)(\pi(\beta) x)$ in a group GNS
triple. -/
lemma π_mul_apply (T : GNSTriple φ H) (α β : Γ) (x : H) :
    T.π (α * β) x = T.π α (T.π β x) := by
  rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

@[simp, grind =]
lemma π_apply_inv (T : GNSTriple φ H) (γ : Γ) (x : H) : T.π γ (T.π γ⁻¹ x) = x := by
  rw [← T.π_mul_apply, mul_inv_cancel, T.π_one_apply]

/-- Any function $\varphi : \Gamma \to \mathbb{C}$ admitting a cyclic unitary group GNS triple
satisfies $\varphi(1) = 1$. -/
lemma map_one (T : GNSTriple φ H) : φ 1 = 1 := by
  have h := T.inner_π_ξ 1
  rw [T.π_one_apply, T.inner_ξ_self] at h
  exact h.symm

/-- The Hilbert space $H$ underlying any cyclic unitary group GNS triple is nontrivial. -/
lemma nontrivial (T : GNSTriple φ H) : Nontrivial H :=
  ⟨⟨T.ξ, 0, fun h ↦ by
    have hnorm := T.norm_ξ
    rw [h, norm_zero] at hnorm
    norm_num at hnorm⟩⟩

/-- Any function $\varphi : \Gamma \to \mathbb{C}$ admitting a cyclic unitary group GNS triple on a
complex Hilbert space is of positive type on $\Gamma$. -/
theorem isPositiveType (T : GNSTriple φ H) : IsPositiveType φ := by
  have h : φ = fun γ : Γ ↦ ⟪T.ξ, T.π γ T.ξ⟫_ℂ := funext fun γ ↦ (T.inner_π_ξ γ).symm
  rw [h]
  exact T.isUnitary.isPositiveType_inner T.ξ

/-- Moving $\pi(\gamma)$ from the first inner-product slot to the second in a GNS triple replaces
$\gamma$ by $\gamma^{-1}$. -/
lemma inner_π_left (T : GNSTriple φ H) (γ : Γ) (x y : H) :
    ⟪T.π γ x, y⟫_ℂ = ⟪x, T.π γ⁻¹ y⟫_ℂ :=
  T.isUnitary.inner_map_left γ x y

/-- In a cyclic unitary group GNS triple, the Hilbert-space adjoint of $\pi(\gamma)$ is
$\pi(\gamma^{-1})$. -/
lemma adjoint_π (T : GNSTriple φ H) (γ : Γ) :
    ContinuousLinearMap.adjoint (T.π γ) = T.π γ⁻¹ :=
  T.isUnitary.adjoint_eq_inv γ

/-- Inner product of orbit vectors $\pi(\alpha)\xi$ and $\pi(\beta)\xi$ in a GNS triple equals
$\varphi(\alpha^{-1}\beta)$. -/
lemma inner_π_ξ_π_ξ (T : GNSTriple φ H) (α β : Γ) :
    ⟪T.π α T.ξ, T.π β T.ξ⟫_ℂ = φ (α⁻¹ * β) := by
  rw [← T.isUnitary.inner_map_inv_mul, T.inner_π_ξ]

end GNSTriple

/-- The canonical Kolmogorov GNS Hilbert space associated to a function $\varphi : \Gamma \to
\mathbb{C}$ of positive type on $\Gamma$. -/
noncomputable abbrev IsPositiveType.gnsSpace {Γ : Type u} [Group Γ] {φ : Γ → ℂ}
    (hφ : IsPositiveType φ) : Type u :=
  hφ.posSemidef_inv_mul.gnsSpace

/-- The canonical cyclic unitary group GNS triple on `hφ.gnsSpace` associated to a normalized
function $\varphi : \Gamma \to \mathbb{C}$ of positive type ($\varphi(1) = 1$). -/
noncomputable def IsPositiveType.gnsTriple {Γ : Type u} [Group Γ] {φ : Γ → ℂ}
    (hφ : IsPositiveType φ) (h1 : φ 1 = 1) : GNSTriple φ hφ.gnsSpace where
  π := hφ.posSemidef_inv_mul.gnsRepresentation
  ξ := hφ.posSemidef_inv_mul.gnsVector 1
  isUnitary := hφ.posSemidef_inv_mul.isUnitary_gnsRepresentation
  norm_ξ := by
    have hnorm : ‖hφ.posSemidef_inv_mul.gnsVector 1‖ ^ 2 = 1 := by
      have hsq := (inner_self_eq_norm_sq (𝕜 := ℂ) (hφ.posSemidef_inv_mul.gnsVector 1)).symm
      rw [hφ.posSemidef_inv_mul.inner_gnsVector, inv_one, one_mul, h1] at hsq
      simpa using hsq
    nlinarith [norm_nonneg (hφ.posSemidef_inv_mul.gnsVector 1)]
  cyclic := hφ.posSemidef_inv_mul.gnsRepresentation_gnsVector_one_dense
  inner_π_ξ := hφ.posSemidef_inv_mul.inner_gnsVector_one_gnsRepresentation

@[simp]
lemma IsPositiveType.gnsTriple_π {Γ : Type u} [Group Γ] {φ : Γ → ℂ}
    (hφ : IsPositiveType φ) (h1 : φ 1 = 1) :
    (hφ.gnsTriple h1).π = hφ.posSemidef_inv_mul.gnsRepresentation :=
  rfl

@[simp]
lemma IsPositiveType.gnsTriple_ξ {Γ : Type u} [Group Γ] {φ : Γ → ℂ}
    (hφ : IsPositiveType φ) (h1 : φ 1 = 1) :
    (hφ.gnsTriple h1).ξ = hφ.posSemidef_inv_mul.gnsVector 1 :=
  rfl

/-- **Existence characterization for cyclic unitary group GNS triples**: a function
$\varphi : \Gamma \to \mathbb{C}$ on a group $\Gamma$ admits a cyclic unitary GNS triple on a
complex Hilbert space (in the universe of $\Gamma$) if and only if $\varphi$ is of positive type
and $\varphi(1) = 1$. -/
theorem nonempty_gnsTriple_iff {Γ : Type u} [Group Γ] {φ : Γ → ℂ} :
    (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H), Nonempty (GNSTriple φ H)) ↔
      IsPositiveType φ ∧ φ 1 = 1 := by
  refine ⟨?_, fun ⟨hφ, h1⟩ ↦
    ⟨hφ.gnsSpace, inferInstance, inferInstance, inferInstance, ⟨hφ.gnsTriple h1⟩⟩⟩
  rintro ⟨H, _, _, _, ⟨T⟩⟩
  exact ⟨T.isPositiveType, T.map_one⟩

end GNSTriples

section Witnesses

/-- No function $\varphi : \Gamma \to \mathbb{C}$ with $\varphi(1) \ne 1$ admits a cyclic unitary
group GNS triple on any complex Hilbert space $H$. -/
lemma isEmpty_gnsTriple_of_map_one_ne_one {Γ : Type*} [Group Γ] {φ : Γ → ℂ}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (h1 : φ 1 ≠ 1) :
    IsEmpty (GNSTriple φ H) :=
  ⟨fun T ↦ h1 T.map_one⟩

/-- The zero function on any group $\Gamma$ admits no cyclic unitary group GNS triple on any
complex Hilbert space $H$. -/
lemma isEmpty_gnsTriple_zero (Γ : Type*) [Group Γ]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    IsEmpty (GNSTriple (0 : Γ → ℂ) H) :=
  isEmpty_gnsTriple_of_map_one_ne_one H zero_ne_one

/-- The constant function $-1$ on any group $\Gamma$ is not of positive type. -/
lemma not_isPositiveType_const_neg_one {Γ : Type*} [Group Γ] :
    ¬ IsPositiveType (fun _ : Γ ↦ (-1 : ℂ)) := by
  intro h
  have h0 := h.zero_le_re_one
  norm_num at h0

/-- On every group $\Gamma$, there exists a function $\varphi : \Gamma \to \mathbb{C}$ that is not
of positive type. -/
lemma exists_not_isPositiveType (Γ : Type*) [Group Γ] :
    ∃ φ : Γ → ℂ, ¬ IsPositiveType φ :=
  ⟨fun _ ↦ -1, not_isPositiveType_const_neg_one⟩

/-- On any group $\Gamma$, the constant function $1$ is not dominated by $0$ in the positive-type
order. -/
lemma not_isPositiveTypeDominated_zero_const_one {Γ : Type*} [Group Γ] :
    ¬ IsPositiveTypeDominated (fun _ : Γ ↦ (0 : ℂ)) (fun _ : Γ ↦ (1 : ℂ)) := by
  rw [isPositiveTypeDominated_iff]
  simpa [Pi.sub_def] using not_isPositiveType_const_neg_one (Γ := Γ)

/-- On every group $\Gamma$, there exist functions $\varphi, \psi : \Gamma \to \mathbb{C}$ such
that $\psi$ is not dominated by $\varphi$ in the positive-type order. -/
lemma exists_not_isPositiveTypeDominated (Γ : Type*) [Group Γ] :
    ∃ φ ψ : Γ → ℂ, ¬ IsPositiveTypeDominated φ ψ :=
  ⟨0, fun _ ↦ 1, not_isPositiveTypeDominated_zero_const_one⟩

/-- Nontrivial continuous sign representation of $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$
on $\mathbb{C}$ mapping the identity to $\mathrm{id}$ and the generator to $-\mathrm{id}$. -/
noncomputable def signRepZMod2 : ContRepresentation ℂ (Multiplicative (ZMod 2)) ℂ :=
  .ofMonoidHom
    { toFun g := if Multiplicative.toAdd g = 0 then ContinuousLinearMap.id ℂ ℂ
        else -ContinuousLinearMap.id ℂ ℂ
      map_one' := rfl
      map_mul' g h := by
        ext
        have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := rfl
        rcases h2 (Multiplicative.toAdd g) with hg | hg <;>
          rcases h2 (Multiplicative.toAdd h) with hh | hh <;>
          simp [toAdd_mul, hg, hh, h11] }

@[simp, grind =]
lemma signRepZMod2_apply (g : Multiplicative (ZMod 2)) :
    signRepZMod2 g =
      if Multiplicative.toAdd g = 0 then ContinuousLinearMap.id ℂ ℂ
      else -ContinuousLinearMap.id ℂ ℂ :=
  rfl

/-- The sign representation `Group.signRepZMod2` on $\mathbb{C}$ is unitary. -/
lemma isUnitary_signRepZMod2 : signRepZMod2.IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v ↦ by
    rw [signRepZMod2_apply]
    split_ifs <;> simp

/-- Diagonal matrix coefficient $\chi(g) = \langle 1, \pi(g) 1 \rangle_{\mathbb{C}}$ of the sign
representation `Group.signRepZMod2` on $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
noncomputable def signCharZMod2 (g : Multiplicative (ZMod 2)) : ℂ :=
  ⟪(1 : ℂ), signRepZMod2 g 1⟫_ℂ

/-- Definitional unfolding of `Group.signCharZMod2`. -/
lemma signCharZMod2_def :
    signCharZMod2 = fun g ↦ ⟪(1 : ℂ), signRepZMod2 g 1⟫_ℂ :=
  rfl

@[simp, grind =]
lemma signCharZMod2_apply (g : Multiplicative (ZMod 2)) :
    signCharZMod2 g = ⟪(1 : ℂ), signRepZMod2 g 1⟫_ℂ :=
  rfl

/-- Canonical cyclic unitary group GNS triple on $\mathbb{C}$ for `Group.signCharZMod2` on the
nontrivial cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
@[simps]
noncomputable def signGNSTripleZMod2 : GNSTriple signCharZMod2 ℂ where
  π := signRepZMod2
  ξ := 1
  isUnitary := isUnitary_signRepZMod2
  norm_ξ := norm_one
  cyclic := by
    rw [eq_top_iff]
    intro x _
    refine Submodule.le_topologicalClosure _ ?_
    have h1 : (1 : ℂ) ∈ Submodule.span ℂ
        (Set.range fun γ : Multiplicative (ZMod 2) ↦ signRepZMod2 γ (1 : ℂ)) :=
      Submodule.subset_span ⟨1, by simp⟩
    simpa using Submodule.smul_mem _ x h1
  inner_π_ξ _ := rfl

/-- Positive non-vacuity witness: `Group.GNSTriple signCharZMod2 ℂ` is nonempty. -/
lemma nonempty_gnsTriple_signCharZMod2 :
    Nonempty (GNSTriple signCharZMod2 ℂ) :=
  ⟨signGNSTripleZMod2⟩

/-- The unitary representation of `Group.signGNSTripleZMod2` acts nontrivially on $\mathbb{C}$ at
the generator of $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
lemma signGNSTripleZMod2_π_ofAdd_one_ne_id :
    signGNSTripleZMod2.π (Multiplicative.ofAdd 1) ≠ ContinuousLinearMap.id ℂ ℂ := by
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  intro h
  have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ (T 1).re) h
  simp [signGNSTripleZMod2_π, signRepZMod2_apply, hne] at h1
  linarith

/-- The sign character `Group.signCharZMod2` on $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$
is of positive type. -/
lemma isPositiveType_signCharZMod2 :
    IsPositiveType signCharZMod2 :=
  signGNSTripleZMod2.isPositiveType

/-- The sign character `Group.signCharZMod2` is non-constant on
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
lemma signCharZMod2_ofAdd_one_ne_one :
    signCharZMod2 (Multiplicative.ofAdd 1) ≠ signCharZMod2 1 := by
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  intro h
  have h_re := congrArg Complex.re h
  simp [signCharZMod2_apply, signRepZMod2_apply, hne] at h_re
  linarith

/-- Positive non-vacuity witness for `Group.IsPositiveType` on the nontrivial group
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
lemma exists_isPositiveType_zmod2 :
    ∃ φ : Multiplicative (ZMod 2) → ℂ, IsPositiveType φ :=
  ⟨signCharZMod2, isPositiveType_signCharZMod2⟩

/-- Doubling `Group.signCharZMod2` produces a distinct function on
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
lemma two_smul_signCharZMod2_ne :
    (2 : ℝ) • signCharZMod2 ≠ signCharZMod2 := by
  intro h
  have h1 := congrArg (fun f : Multiplicative (ZMod 2) → ℂ ↦ (f 1).re) h
  simp [signCharZMod2_apply, Complex.real_smul] at h1

/-- Positive non-vacuity witness for `Group.IsPositiveTypeDominated` on distinct functions over
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
lemma isPositiveTypeDominated_two_smul_signCharZMod2 :
    IsPositiveTypeDominated ((2 : ℝ) • signCharZMod2) signCharZMod2 := by
  rw [isPositiveTypeDominated_iff]
  have hsub : (2 : ℝ) • signCharZMod2 - signCharZMod2 = signCharZMod2 := by
    ext g
    simp [Complex.real_smul]
    ring
  rw [hsub]
  exact isPositiveType_signCharZMod2

end Witnesses

end Group

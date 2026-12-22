module

public import PaperLib.Topology.Algebra.GaloisActionSymplectic.Similitude
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic

import TauCeti.LinearAlgebra.QuadraticForm.Witt.Extension

/-!
# Quadratic Similitudes, General Orthogonal Groups, and Witt Extension

An $R$-linear map $f : M_1 \to M_2$ between modules carrying quadratic maps $Q_1, Q_2$ valued in $P$
is a *quadratic similitude* with multiplier $c \in R$ (`QuadraticMap.IsSimilitudeWith Q₁ Q₂ c f`)
when $Q_2(f(x)) = c \bullet Q_1(x)$ for all $x \in M_1$, equivalently $Q_2 \circ f = c \bullet Q_1$.
Two quadratic maps are *similar* with unit multiplier $u \in R^\times$
(`QuadraticMap.IsSimilarWith Q₁ Q₂ u`) when $(u \bullet Q_1)$ is isometric to $Q_2$.

For $Q : M \to P$, pairs $(e, u) \in (M \simeq_R M) \times R^\times$ where $e$ scales $Q$ by $u$
form the bundled *general orthogonal group* `QuadraticMap.generalOrthogonalGroup Q`, equipped with
`QuadraticMap.generalOrthogonalAutHom Q` onto `QuadraticMap.generalOrthogonalAutSubgroup Q` and the
multiplier character `QuadraticMap.similitudeMultiplier Q`. We establish closure and polar scaling,
the kernel isomorphism `QuadraticMap.kerSimilitudeMultiplierEquivOrthogonalGroup` onto
`TauCeti.QuadraticMap.orthogonalGroup Q`, multiplier uniqueness under trivial annihilators
(`QuadraticMap.generalOrthogonalGroupMulEquivAutSubgroup`), the homothety section
`QuadraticMap.homothetySimilitudeHom`, witnesses on $\mathbb{Z} \times \mathbb{Z}$, subspace and
radical invariance, the Gram-determinant scaling law $\det(e)^2 = u^{\mathrm{rank}_R(M)}$ (forcing
$u$ to be a square in odd rank), and Witt's extension theorem for subspace similitudes.

## Main declarations

- `QuadraticMap.IsSimilitudeWith`, `QuadraticMap.isSimilitudeWith_one_iff`,
  `QuadraticMap.isSimilitudeWith_iff_comp`, `QuadraticMap.IsSimilarWith`, `QuadraticMap.IsSimilar`.
- `QuadraticMap.generalOrthogonalGroup`, `QuadraticMap.generalOrthogonalAutHom`,
  `QuadraticMap.similitudeMultiplier`, `QuadraticMap.generalOrthogonalAutSubgroup`,
  `QuadraticMap.kerSimilitudeMultiplierEquivOrthogonalGroup`,
  `QuadraticMap.generalOrthogonalGroupMulEquivAutSubgroup`, `QuadraticMap.homothetySimilitudeHom`.
- `QuadraticMap.intHyperbolicForm`, `QuadraticMap.intHyperbolicNegFstSimilitude`,
  `QuadraticMap.not_isSquare_similitudeMultiplier_intHyperbolicNegFstSimilitude`,
  `QuadraticMap.not_isSimilitudeWith_intHyperbolicProjFst_of_ne_zero`,
  `QuadraticMap.isSimilarWith_intHyperbolicForm_neg_one`,
  `QuadraticMap.isSimilar_intHyperbolicForm_self`,
  `QuadraticMap.intSumSqForm`, `QuadraticMap.not_isSimilarWith_intSumSqForm_neg_one`,
  `QuadraticMap.not_isSimilar_intHyperbolicForm_intSumSqForm`.
- `QuadraticMap.IsSimilitudeWith.map_radical`, `QuadraticMap.IsSimilitudeWith.map_ker_polarBilin`,
  `QuadraticMap.IsSimilitudeWith.map_orthogonal_polarBilin`,
  `QuadraticMap.IsSimilitudeWith.isTotallyIsotropic_map_iff`.
- `QuadraticMap.IsSimilitudeWith.linearEquiv_det_sq_eq_pow_finrank`,
  `QuadraticMap.det_sq_eq_similitudeMultiplier_pow_finrank`,
  `QuadraticMap.IsSimilitudeWith.isSquare_of_odd_finrank`,
  `QuadraticMap.IsSimilarWith.isSquare_of_odd_finrank`,
  `QuadraticMap.exists_mem_generalOrthogonalGroup_eq_on_submodule`.

## References

* Priyabrata Mandal, *Norm Principles for ${\rm Go}(q)$ and ${\rm Spin}(q)$*, arXiv:2608.28286
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QuadraticMap

open LinearMap (BilinForm)
open scoped Matrix

/-! ### 1. Quadratic similitudes, similarity, and the general orthogonal group -/

section CommSemiring

variable {R M M₁ M₂ M₃ P : Type*} [CommSemiring R]
  [AddCommMonoid M] [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃] [AddCommMonoid P]
  [Module R M] [Module R M₁] [Module R M₂] [Module R M₃] [Module R P]

/-- An $R$-linear map $f : M_1 \to M_2$ is a *quadratic similitude* from $Q_1$ to $Q_2$ with
multiplier $c \in R$ if $Q_2(f(x)) = c \bullet Q_1(x)$ for all $x \in M_1$. -/
def IsSimilitudeWith (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P)
    (c : R) (f : M₁ →ₗ[R] M₂) : Prop := ∀ x, Q₂ (f x) = c • Q₁ x

variable {Q : QuadraticMap R M P} {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P}
  {Q₃ : QuadraticMap R M₃ P} {c c₁ c₂ : R} {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}

/-- Pointwise characterization of `QuadraticMap.IsSimilitudeWith`. -/
lemma isSimilitudeWith_iff : IsSimilitudeWith Q₁ Q₂ c f ↔ ∀ x, Q₂ (f x) = c • Q₁ x := Iff.rfl

/-- A quadratic similitude with multiplier $1$ is a quadratic map isometry. -/
@[simp, grind =]
lemma isSimilitudeWith_one_iff : IsSimilitudeWith Q₁ Q₂ 1 f ↔ ∀ x, Q₂ (f x) = Q₁ x := by
  simp [isSimilitudeWith_iff]

/-- A linear map $f$ is a similitude from $Q_1$ to $Q_2$ with multiplier $c$ if and only if $Q_2
\circ f = c \bullet Q_1$. -/
lemma isSimilitudeWith_iff_comp : IsSimilitudeWith Q₁ Q₂ c f ↔ Q₂.comp f = c • Q₁ :=
  ⟨fun h ↦ QuadraticMap.ext h, fun h x ↦ QuadraticMap.congr_fun h x⟩

/-- Evaluating a quadratic similitude `f` at `x` satisfies `Q₂ (f x) = c • Q₁ x`. -/
@[grind =>]
protected lemma IsSimilitudeWith.apply (hf : IsSimilitudeWith Q₁ Q₂ c f) (x : M₁) :
    Q₂ (f x) = c • Q₁ x := hf x

/-- Evaluating a linear-equivalence similitude `e` at `x` satisfies `Q₂ (e x) = c • Q₁ x`. -/
lemma IsSimilitudeWith.apply_equiv {e : M₁ ≃ₗ[R] M₂}
    (he : IsSimilitudeWith Q₁ Q₂ c e.toLinearMap) (x : M₁) : Q₂ (e x) = c • Q₁ x := he x

/-- The identity linear map is a quadratic similitude of $Q$ with multiplier $1$. -/
theorem IsSimilitudeWith.id (Q : QuadraticMap R M P) : IsSimilitudeWith Q Q 1 LinearMap.id :=
  fun x ↦ (one_smul R (Q x)).symm

/-- Composing a similitude $f$ of multiplier $c_1$ with $g$ of multiplier $c_2$ yields a
similitude $g \circ f$ of multiplier $c_1 c_2$. -/
theorem IsSimilitudeWith.comp (hg : IsSimilitudeWith Q₂ Q₃ c₂ g)
    (hf : IsSimilitudeWith Q₁ Q₂ c₁ f) : IsSimilitudeWith Q₁ Q₃ (c₁ * c₂) (g ∘ₗ f) :=
  fun x ↦ by rw [LinearMap.comp_apply, hg.apply, hf.apply, ← mul_smul, mul_comm]

/-- Composing a similitude `f` of multiplier `c₁` with `g` of multiplier `c₂` yields a similitude
`g ∘ₗ f` of multiplier `c₂ * c₁`. -/
lemma IsSimilitudeWith.comp' (hg : IsSimilitudeWith Q₂ Q₃ c₂ g)
    (hf : IsSimilitudeWith Q₁ Q₂ c₁ f) : IsSimilitudeWith Q₁ Q₃ (c₂ * c₁) (g ∘ₗ f) :=
  fun x ↦ by rw [LinearMap.comp_apply, hg.apply, hf.apply, mul_smul]

/-- Scaling a quadratic similitude $f$ of multiplier $c$ by $r \in R$ produces a similitude of
multiplier $r^2 c$. -/
theorem IsSimilitudeWith.smul_map (hf : IsSimilitudeWith Q₁ Q₂ c f) (r : R) :
    IsSimilitudeWith Q₁ Q₂ (r ^ 2 * c) (r • f) :=
  fun x ↦ by rw [LinearMap.smul_apply, QuadraticMap.map_smul, hf.apply, smul_smul, ← pow_two]

/-- Scalar homothety `r • LinearMap.id` is a quadratic similitude of `Q` with multiplier `r ^ 2`.
-/
lemma isSimilitudeWith_smul_id (Q : QuadraticMap R M P) (r : R) :
    IsSimilitudeWith Q Q (r ^ 2) (r • LinearMap.id) := by
  simpa only [mul_one] using (IsSimilitudeWith.id Q).smul_map r

/-- Restricting a quadratic similitude `f` to an `f`-invariant submodule `W` yields a similitude of
`Q.restrict W` with the same multiplier. -/
lemma IsSimilitudeWith.restrict {f : M →ₗ[R] M} {W : Submodule R M}
    (hf : IsSimilitudeWith Q Q c f) (hW : ∀ x ∈ W, f x ∈ W) :
    IsSimilitudeWith (Q.restrict W) (Q.restrict W) c (f.restrict hW) := fun x ↦ hf.apply x

/-- The inverse of a linear equivalence $e : M_1 \simeq_R M_2$ that is a similitude with unit
multiplier $u \in R^\times$ is a similitude with multiplier $u^{-1}$. -/
theorem IsSimilitudeWith.symm {e : M₁ ≃ₗ[R] M₂} {u : Rˣ}
    (he : IsSimilitudeWith Q₁ Q₂ (u : R) e.toLinearMap) :
    IsSimilitudeWith Q₂ Q₁ (↑u⁻¹ : R) e.symm.toLinearMap := by
  intro y
  have hy := he.apply (e.symm y)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hy ⊢
  calc Q₁ (e.symm y)
      = ((↑u⁻¹ : R) * (u : R)) • Q₁ (e.symm y) := by rw [Units.inv_mul, one_smul]
    _ = (↑u⁻¹ : R) • (u : R) • Q₁ (e.symm y) := mul_smul _ _ _
    _ = (↑u⁻¹ : R) • Q₂ y := by rw [← hy]

/-- An isometric equivalence `(c • Q₁).IsometryEquiv Q₂` gives a quadratic similitude from `Q₁` to
`Q₂` with multiplier `c`. -/
lemma IsometryEquiv.isSimilitudeWith (e : (c • Q₁).IsometryEquiv Q₂) :
    IsSimilitudeWith Q₁ Q₂ c e.toLinearEquiv.toLinearMap := fun x ↦ e.map_app x

/-- Bundling a linear equivalence $e : M_1 \simeq_R M_2$ that is a similitude with multiplier
$c$ as an isometric equivalence $(c \bullet Q_1) \simeq_{q} Q_2$. -/
def IsSimilitudeWith.toIsometryEquiv {e : M₁ ≃ₗ[R] M₂}
    (he : IsSimilitudeWith Q₁ Q₂ c e.toLinearMap) : (c • Q₁).IsometryEquiv Q₂ :=
  { e with map_app' := he }

/-- Applying `he.toIsometryEquiv` agrees with applying the underlying linear equivalence `e`. -/
@[simp, grind =]
lemma IsSimilitudeWith.toIsometryEquiv_apply {e : M₁ ≃ₗ[R] M₂}
    (he : IsSimilitudeWith Q₁ Q₂ c e.toLinearMap) (x : M₁) : he.toIsometryEquiv x = e x := rfl

/-- Applying `he.toIsometryEquiv.symm` agrees with applying `e.symm`. -/
@[simp, grind =]
lemma IsSimilitudeWith.toIsometryEquiv_symm_apply {e : M₁ ≃ₗ[R] M₂}
    (he : IsSimilitudeWith Q₁ Q₂ c e.toLinearMap) (y : M₂) :
    he.toIsometryEquiv.symm y = e.symm y := rfl

/-- The underlying linear equivalence of `he.toIsometryEquiv` is `e`. -/
@[simp]
lemma IsSimilitudeWith.toLinearEquiv_toIsometryEquiv {e : M₁ ≃ₗ[R] M₂}
    (he : IsSimilitudeWith Q₁ Q₂ c e.toLinearMap) : he.toIsometryEquiv.toLinearEquiv = e := rfl

/-- Two quadratic maps $Q_1$ and $Q_2$ are *similar with unit multiplier* $u \in R^\times$ when
$(u \bullet Q_1)$ is isometrically equivalent to $Q_2$. -/
def IsSimilarWith (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P) (u : Rˣ) : Prop :=
  ((u : R) • Q₁).Equivalent Q₂

/-- Definitional characterization of `QuadraticMap.IsSimilarWith`. -/
lemma isSimilarWith_iff {u : Rˣ} : IsSimilarWith Q₁ Q₂ u ↔ ((u : R) • Q₁).Equivalent Q₂ := Iff.rfl

/-- Similarity with unit multiplier `1` is isometric equivalence. -/
@[simp, grind =]
lemma isSimilarWith_one_iff : IsSimilarWith Q₁ Q₂ 1 ↔ Q₁.Equivalent Q₂ := by simp [IsSimilarWith]

/-- Two quadratic maps are similar with unit multiplier $u \in R^\times$ if and only if there
exists a linear equivalence $e : M_1 \simeq_R M_2$ that is a similitude with multiplier $u$. -/
theorem isSimilarWith_iff_exists_linearEquiv {u : Rˣ} : IsSimilarWith Q₁ Q₂ u ↔
      ∃ e : M₁ ≃ₗ[R] M₂, IsSimilitudeWith Q₁ Q₂ (u : R) e.toLinearMap :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toLinearEquiv, e.isSimilitudeWith⟩, fun ⟨_, he⟩ ↦ ⟨he.toIsometryEquiv⟩⟩

/-- Reflexivity of `QuadraticMap.IsSimilarWith` with multiplier `1`. -/
lemma IsSimilarWith.refl (Q : QuadraticMap R M P) : IsSimilarWith Q Q 1 :=
  isSimilarWith_one_iff.mpr (QuadraticMap.Equivalent.refl Q)

/-- Symmetry of `QuadraticMap.IsSimilarWith`, inverting the unit multiplier. -/
lemma IsSimilarWith.symm {u : Rˣ} (h : IsSimilarWith Q₁ Q₂ u) : IsSimilarWith Q₂ Q₁ u⁻¹ := by
  obtain ⟨e, he⟩ := isSimilarWith_iff_exists_linearEquiv.mp h
  exact isSimilarWith_iff_exists_linearEquiv.mpr ⟨e.symm, he.symm⟩

/-- Transitivity of `QuadraticMap.IsSimilarWith`, multiplying the unit multipliers. -/
lemma IsSimilarWith.trans {u₁ u₂ : Rˣ} (h₁ : IsSimilarWith Q₁ Q₂ u₁)
    (h₂ : IsSimilarWith Q₂ Q₃ u₂) : IsSimilarWith Q₁ Q₃ (u₁ * u₂) := by
  obtain ⟨e₁, he₁⟩ := isSimilarWith_iff_exists_linearEquiv.mp h₁
  obtain ⟨e₂, he₂⟩ := isSimilarWith_iff_exists_linearEquiv.mp h₂
  exact isSimilarWith_iff_exists_linearEquiv.mpr ⟨e₁.trans e₂, he₂.comp he₁⟩

/-- Two quadratic maps $Q_1, Q_2$ are *similar* via some unit multiplier $u \in R^\times$. -/
def IsSimilar (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P) : Prop :=
  ∃ u : Rˣ, IsSimilarWith Q₁ Q₂ u

/-- Definitional characterization of `QuadraticMap.IsSimilar`. -/
@[simp, grind =]
lemma isSimilar_iff : IsSimilar Q₁ Q₂ ↔ ∃ u : Rˣ, IsSimilarWith Q₁ Q₂ u := Iff.rfl

/-- Two quadratic maps are similar if and only if there exist a unit `u` and a linear equivalence
`e` that is a similitude with multiplier `u`. -/
lemma isSimilar_iff_exists_linearEquiv : IsSimilar Q₁ Q₂ ↔
      ∃ (u : Rˣ) (e : M₁ ≃ₗ[R] M₂), IsSimilitudeWith Q₁ Q₂ (u : R) e.toLinearMap := by
  simp only [isSimilar_iff, isSimilarWith_iff_exists_linearEquiv]

/-- Reflexivity of `QuadraticMap.IsSimilar`. -/
lemma IsSimilar.refl (Q : QuadraticMap R M P) : IsSimilar Q Q := ⟨1, IsSimilarWith.refl Q⟩

/-- Symmetry of `QuadraticMap.IsSimilar`. -/
lemma IsSimilar.symm (h : IsSimilar Q₁ Q₂) : IsSimilar Q₂ Q₁ :=
  let ⟨u, hu⟩ := h; ⟨u⁻¹, hu.symm⟩

/-- Transitivity of `QuadraticMap.IsSimilar`. -/
lemma IsSimilar.trans (h₁ : IsSimilar Q₁ Q₂) (h₂ : IsSimilar Q₂ Q₃) : IsSimilar Q₁ Q₃ :=
  let ⟨u₁, hu₁⟩ := h₁; let ⟨u₂, hu₂⟩ := h₂; ⟨u₁ * u₂, hu₁.trans hu₂⟩

/-- The bundled *general orthogonal group* $\mathrm{GO}(Q)$ of a quadratic map $Q$: the subgroup
of $(M \simeq_R M) \times R^\times$ of pairs $(e, u)$ such that $Q(e(x)) = u \bullet Q(x)$. -/
def generalOrthogonalGroup (Q : QuadraticMap R M P) : Subgroup ((M ≃ₗ[R] M) × Rˣ) where
  carrier := {p | IsSimilitudeWith Q Q (p.2 : R) p.1.toLinearMap}
  one_mem' := IsSimilitudeWith.id Q
  mul_mem' ha hb := ha.comp' hb
  inv_mem' ha := ha.symm

/-- Membership in `Q.generalOrthogonalGroup` means `p.1` is a similitude of `Q` with multiplier
`p.2`. -/
@[simp, grind =]
lemma mem_generalOrthogonalGroup_iff {p : (M ≃ₗ[R] M) × Rˣ} :
    p ∈ generalOrthogonalGroup Q ↔ IsSimilitudeWith Q Q (p.2 : R) p.1.toLinearMap := Iff.rfl

/-- Forgetful homomorphism $\alpha_Q : \mathrm{GO}(Q) \to (M \simeq_R M)$ to automorphisms. -/
def generalOrthogonalAutHom (Q : QuadraticMap R M P) : generalOrthogonalGroup Q →* (M ≃ₗ[R] M) :=
  (MonoidHom.fst (M ≃ₗ[R] M) Rˣ).comp (generalOrthogonalGroup Q).subtype

/-- Definitional formula for `QuadraticMap.generalOrthogonalAutHom`. -/
lemma generalOrthogonalAutHom_def (Q : QuadraticMap R M P) : generalOrthogonalAutHom Q =
      (MonoidHom.fst (M ≃ₗ[R] M) Rˣ).comp (generalOrthogonalGroup Q).subtype := rfl

/-- Applying `generalOrthogonalAutHom Q` extracts the underlying linear automorphism of `g`. -/
@[simp, grind =]
lemma generalOrthogonalAutHom_apply (g : generalOrthogonalGroup Q) :
    generalOrthogonalAutHom Q g = (g : (M ≃ₗ[R] M) × Rˣ).1 := rfl

/-- The *multiplier character* $\mu_Q : \mathrm{GO}(Q) \to R^\times$ projecting to $R^\times$. -/
def similitudeMultiplier (Q : QuadraticMap R M P) : generalOrthogonalGroup Q →* Rˣ :=
  (MonoidHom.snd (M ≃ₗ[R] M) Rˣ).comp (generalOrthogonalGroup Q).subtype

/-- Definitional formula for `QuadraticMap.similitudeMultiplier`. -/
lemma similitudeMultiplier_def (Q : QuadraticMap R M P) : similitudeMultiplier Q =
      (MonoidHom.snd (M ≃ₗ[R] M) Rˣ).comp (generalOrthogonalGroup Q).subtype := rfl

/-- Applying `similitudeMultiplier Q` extracts the unit multiplier of `g`. -/
@[simp, grind =]
lemma similitudeMultiplier_apply (g : generalOrthogonalGroup Q) :
    similitudeMultiplier Q g = (g : (M ≃ₗ[R] M) × Rˣ).2 := rfl

/-- The subgroup $\mathrm{GO}_{\mathrm{aut}}(Q) \le (M \simeq_R M)$ of linear automorphisms of
$M$ admitting a unit similitude multiplier for $Q$. -/
def generalOrthogonalAutSubgroup (Q : QuadraticMap R M P) : Subgroup (M ≃ₗ[R] M) where
  carrier := {e | ∃ u : Rˣ, IsSimilitudeWith Q Q (u : R) e.toLinearMap}
  one_mem' := ⟨1, IsSimilitudeWith.id Q⟩
  mul_mem' := fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ⟨u₁ * u₂, hu₁.comp' hu₂⟩
  inv_mem' := fun ⟨u, hu⟩ ↦ ⟨u⁻¹, hu.symm⟩

/-- Membership in `Q.generalOrthogonalAutSubgroup` means `e` admits a unit similitude multiplier
for `Q`. -/
@[simp, grind =]
lemma mem_generalOrthogonalAutSubgroup_iff {e : M ≃ₗ[R] M} : e ∈ generalOrthogonalAutSubgroup Q ↔
      ∃ u : Rˣ, IsSimilitudeWith Q Q (u : R) e.toLinearMap := Iff.rfl

/-- The range of `generalOrthogonalAutHom Q` is `generalOrthogonalAutSubgroup Q`. -/
lemma range_generalOrthogonalAutHom (Q : QuadraticMap R M P) :
    (generalOrthogonalAutHom Q).range = generalOrthogonalAutSubgroup Q := by
  ext e
  simp only [MonoidHom.mem_range, Subtype.exists, mem_generalOrthogonalGroup_iff, Prod.exists,
    generalOrthogonalAutHom_apply, mem_generalOrthogonalAutSubgroup_iff]
  exact ⟨fun ⟨e', u, hu, he⟩ ↦ ⟨u, he ▸ hu⟩, fun ⟨u, hu⟩ ↦ ⟨e, u, hu, rfl⟩⟩

/-- A unit `u` lies in the range of `similitudeMultiplier Q` if and only if `Q` is self-similar
with multiplier `u`. -/
lemma mem_range_similitudeMultiplier_iff {u : Rˣ} :
    u ∈ (similitudeMultiplier Q).range ↔ IsSimilarWith Q Q u := by
  rw [isSimilarWith_iff_exists_linearEquiv]
  simp only [MonoidHom.mem_range, Subtype.exists, mem_generalOrthogonalGroup_iff, Prod.exists,
    similitudeMultiplier_apply]
  exact ⟨fun ⟨e, u', hu', hu⟩ ↦ ⟨e, hu ▸ hu'⟩, fun ⟨e, he⟩ ↦ ⟨e, u, he, rfl⟩⟩

/-! ### 2. Kernel isomorphism with the orthogonal group and homothety section -/

/-- Membership in `(similitudeMultiplier Q).ker` means the unit multiplier equals `1`. -/
lemma mem_ker_similitudeMultiplier_iff {g : generalOrthogonalGroup Q} :
    g ∈ (similitudeMultiplier Q).ker ↔ (g : (M ≃ₗ[R] M) × Rˣ).2 = 1 := MonoidHom.mem_ker

/-- Canonical isomorphism between $\ker(\mu_Q)$ and `TauCeti.QuadraticMap.orthogonalGroup Q`. -/
def kerSimilitudeMultiplierEquivOrthogonalGroup (Q : QuadraticMap R M P) :
    (similitudeMultiplier Q).ker ≃* TauCeti.QuadraticMap.orthogonalGroup Q where
  toFun g := ⟨(g.val : (M ≃ₗ[R] M) × Rˣ).1, by
    have hg := g.val.property
    rw [mem_generalOrthogonalGroup_iff, mem_ker_similitudeMultiplier_iff.mp g.property,
        Units.val_one,
      isSimilitudeWith_one_iff] at hg
    exact TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr hg⟩
  invFun e := ⟨⟨(e.val, 1), by
    rw [mem_generalOrthogonalGroup_iff, Units.val_one, isSimilitudeWith_one_iff]
    exact TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp e.property⟩, rfl⟩
  left_inv g := by ext : 2; exact Prod.ext rfl (mem_ker_similitudeMultiplier_iff.mp g.property).symm
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Forward application of `kerSimilitudeMultiplierEquivOrthogonalGroup Q` extracts the underlying
linear automorphism. -/
@[simp, grind =]
lemma kerSimilitudeMultiplierEquivOrthogonalGroup_apply (g : (similitudeMultiplier Q).ker) :
    (kerSimilitudeMultiplierEquivOrthogonalGroup Q g : M ≃ₗ[R] M) =
      ((g : generalOrthogonalGroup Q) : (M ≃ₗ[R] M) × Rˣ).1 := rfl

/-- Inverse application of `kerSimilitudeMultiplierEquivOrthogonalGroup Q` pairs an orthogonal
automorphism with multiplier `1`. -/
@[simp, grind =]
lemma kerSimilitudeMultiplierEquivOrthogonalGroup_symm_apply
    (e : TauCeti.QuadraticMap.orthogonalGroup Q) :
    ((kerSimilitudeMultiplierEquivOrthogonalGroup Q).symm e :
      generalOrthogonalGroup Q).val = ((e : M ≃ₗ[R] M), 1) := rfl

/-- Canonical embedding of `TauCeti.QuadraticMap.orthogonalGroup Q` into
`Q.generalOrthogonalGroup` pairing an orthogonal automorphism with multiplier $1$. -/
def orthogonalToGeneralOrthogonal (Q : QuadraticMap R M P) :
    TauCeti.QuadraticMap.orthogonalGroup Q →* generalOrthogonalGroup Q :=
  (similitudeMultiplier Q).ker.subtype.comp
    (kerSimilitudeMultiplierEquivOrthogonalGroup Q).symm.toMonoidHom

/-- Coercion of `orthogonalToGeneralOrthogonal Q e` to `(M ≃ₗ[R] M) × Rˣ` is `(e, 1)`. -/
@[simp, grind =]
lemma coe_orthogonalToGeneralOrthogonal_apply (e : TauCeti.QuadraticMap.orthogonalGroup Q) :
    (orthogonalToGeneralOrthogonal Q e : (M ≃ₗ[R] M) × Rˣ) = ((e : M ≃ₗ[R] M), 1) := rfl

/-- Every orthogonal automorphism embedded into `Q.generalOrthogonalGroup` has multiplier `1`. -/
@[simp, grind =]
lemma similitudeMultiplier_orthogonalToGeneralOrthogonal
    (e : TauCeti.QuadraticMap.orthogonalGroup Q) :
    similitudeMultiplier Q (orthogonalToGeneralOrthogonal Q e) = 1 := rfl

/-- Homothety map $\eta_Q : R^\times \to \mathrm{GO}(Q)$, $u \mapsto (u \bullet 1, u^2)$. -/
def homothetySimilitudeHom (Q : QuadraticMap R M P) : Rˣ →* generalOrthogonalGroup Q where
  toFun u := ⟨(DistribMulAction.toLinearEquiv R M u, u ^ 2), fun x ↦ by
    change Q ((u : R) • x) = ((u ^ 2 : Rˣ) : R) • Q x
    rw [QuadraticMap.map_smul, Units.val_pow_eq_pow_val, ← pow_two]⟩
  map_one' := Subtype.ext <| Prod.ext (LinearEquiv.ext fun x ↦ one_smul Rˣ x) (one_pow 2)
  map_mul' u₁ u₂ := Subtype.ext <| Prod.ext
    (LinearEquiv.ext fun x ↦ mul_smul u₁ u₂ x) (mul_pow u₁ u₂ 2)

/-- Coercion of `homothetySimilitudeHom Q u` to `(M ≃ₗ[R] M) × Rˣ`. -/
@[simp, grind =]
lemma coe_homothetySimilitudeHom_apply (Q : QuadraticMap R M P) (u : Rˣ) :
    (homothetySimilitudeHom Q u : (M ≃ₗ[R] M) × Rˣ) =
      (DistribMulAction.toLinearEquiv R M u, u ^ 2) := rfl

/-- The underlying automorphism of `homothetySimilitudeHom Q u` acts on `x` by `u • x`. -/
@[grind =]
lemma generalOrthogonalAutHom_homothetySimilitudeHom_apply
    (Q : QuadraticMap R M P) (u : Rˣ) (x : M) :
    generalOrthogonalAutHom Q (homothetySimilitudeHom Q u) x = u • x := rfl

/-- The multiplier of the homothety `homothetySimilitudeHom Q u` is `u ^ 2`. -/
@[simp, grind =]
lemma similitudeMultiplier_homothetySimilitudeHom (Q : QuadraticMap R M P) (u : Rˣ) :
    similitudeMultiplier Q (homothetySimilitudeHom Q u) = u ^ 2 := rfl

/-- Every square $u^2 \in (R^\times)^2$ lies in the range of `Q.similitudeMultiplier`. -/
theorem sq_mem_range_similitudeMultiplier (Q : QuadraticMap R M P) (u : Rˣ) :
    u ^ 2 ∈ (similitudeMultiplier Q).range := ⟨homothetySimilitudeHom Q u, rfl⟩

/-- Every quadratic map `Q` is self-similar with multiplier `u ^ 2` for any unit `u : Rˣ`. -/
lemma isSimilarWith_sq (Q : QuadraticMap R M P) (u : Rˣ) : IsSimilarWith Q Q (u ^ 2) :=
  mem_range_similitudeMultiplier_iff.mp (sq_mem_range_similitudeMultiplier Q u)

end CommSemiring

/-! ### 3. Polar scaling, bilinear similitude bridge, and multiplier uniqueness -/

section PolarSemiring

variable {R M M₁ M₂ P : Type*} [CommSemiring R]
  [AddCommGroup M] [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup P]
  [Module R M] [Module R M₁] [Module R M₂] [Module R P]
  {Q : QuadraticMap R M P} {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P}
  {c : R} {f : M₁ →ₗ[R] M₂}

/-- A similitude $f$ of multiplier $c$ scales $\mathrm{polar}$ by $c$. -/
theorem IsSimilitudeWith.polar_apply (hf : IsSimilitudeWith Q₁ Q₂ c f) (x y : M₁) :
    polar Q₂ (f x) (f y) = c • polar Q₁ x y := by
  rw [polar, polar, ← map_add f, hf.apply, hf.apply, hf.apply, smul_sub, smul_sub]

/-- When scalar multiplication by `2 : R` is injective on `P`, `f` is a quadratic similitude with
multiplier `c` if and only if it scales `polar` by `c`. -/
lemma isSimilitudeWith_iff_polar_of_isSMulRegular (h2 : IsSMulRegular P (2 : R)) :
    IsSimilitudeWith Q₁ Q₂ c f ↔ ∀ x y, polar Q₂ (f x) (f y) = c • polar Q₁ x y := by
  refine ⟨IsSimilitudeWith.polar_apply, fun h x ↦ ?_⟩
  have hdiag₁ : (2 : R) • Q₁ x = polar Q₁ x x := by
    rw [two_smul]; simp only [polar, map_add_self]; abel
  have hdiag₂ : (2 : R) • Q₂ (f x) = polar Q₂ (f x) (f x) := by
    rw [two_smul]; simp only [polar, map_add_self]; abel
  have hstep : (2 : R) • Q₂ (f x) = (2 : R) • c • Q₁ x := by
    rw [hdiag₂, h x x, ← hdiag₁, smul_comm]
  exact h2 hstep

end PolarSemiring

section CommRingMonoid

variable {R M M₁ M₂ P : Type*} [CommRing R]
  [AddCommMonoid M] [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommGroup P]
  [Module R M] [Module R M₁] [Module R M₂] [Module R P]
  {Q : QuadraticMap R M P} {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P}
  {c₁ c₂ : R} {f : M₁ →ₗ[R] M₂}

/-- If $Q_1(x_0) \in P$ has trivial $R$-annihilator, then the similitude multiplier of any
linear map $f : M_1 \to M_2$ from $Q_1$ to $Q_2$ is uniquely determined. -/
theorem IsSimilitudeWith.eq_of_smul_eq_zero_imp (hf₁ : IsSimilitudeWith Q₁ Q₂ c₁ f)
    (hf₂ : IsSimilitudeWith Q₁ Q₂ c₂ f) {x₀ : M₁}
    (hx₀ : ∀ r : R, r • Q₁ x₀ = 0 → r = 0) : c₁ = c₂ := by
  rw [← sub_eq_zero]
  refine hx₀ (c₁ - c₂) ?_
  rw [sub_smul, ← hf₁.apply x₀, ← hf₂.apply x₀, sub_self]

/-- If `Q x₀` has trivial `R`-annihilator, then `generalOrthogonalAutHom Q` is injective. -/
lemma generalOrthogonalAutHom_injective_of_smul_eq_zero_imp {x₀ : M}
    (hx₀ : ∀ r : R, r • Q x₀ = 0 → r = 0) : Function.Injective (generalOrthogonalAutHom Q) := by
  intro g₁ g₂ h
  have hlin : (g₁ : (M ≃ₗ[R] M) × Rˣ).1.toLinearMap = (g₂ : (M ≃ₗ[R] M) × Rˣ).1.toLinearMap :=
    congrArg LinearEquiv.toLinearMap h
  have hu : ((g₁ : (M ≃ₗ[R] M) × Rˣ).2 : R) = ((g₂ : (M ≃ₗ[R] M) × Rˣ).2 : R) :=
    g₁.property.eq_of_smul_eq_zero_imp (hlin ▸ g₂.property) hx₀
  exact Subtype.ext (Prod.ext h (Units.ext hu))

/-- When $Q(x_0) \in P$ has trivial $R$-annihilator, projecting onto the underlying linear
automorphism yields a group isomorphism $\mathrm{GO}(Q) \simeq_* \mathrm{GO}_{\mathrm{aut}}(Q)$. -/
noncomputable def generalOrthogonalGroupMulEquivAutSubgroupOfSMulEqZeroImp {x₀ : M}
    (hx₀ : ∀ r : R, r • Q x₀ = 0 → r = 0) :
    generalOrthogonalGroup Q ≃* generalOrthogonalAutSubgroup Q :=
  (MulEquiv.ofBijective (generalOrthogonalAutHom Q).rangeRestrict
    ⟨fun _ _ h ↦ generalOrthogonalAutHom_injective_of_smul_eq_zero_imp hx₀ (congrArg Subtype.val h),
      (generalOrthogonalAutHom Q).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr (range_generalOrthogonalAutHom Q))

/-- Applying `generalOrthogonalGroupMulEquivAutSubgroupOfSMulEqZeroImp` extracts the underlying
linear automorphism. -/
@[simp]
lemma coe_generalOrthogonalGroupMulEquivAutSubgroupOfSMulEqZeroImp_apply {x₀ : M}
    (hx₀ : ∀ r : R, r • Q x₀ = 0 → r = 0) (g : generalOrthogonalGroup Q) :
    (generalOrthogonalGroupMulEquivAutSubgroupOfSMulEqZeroImp hx₀ g : M ≃ₗ[R] M) =
      (g : (M ≃ₗ[R] M) × Rˣ).1 := rfl

/-- For a scalar quadratic form $Q_1 : M_1 \to R$ attaining a non-zero-divisor value $Q_1(x_0)$,
the similitude multiplier of any linear map $f : M_1 \to M_2$ is unique. -/
theorem IsSimilitudeWith.eq_of_mem_nonZeroDivisors {Q₁ : QuadraticForm R M₁}
    {Q₂ : QuadraticForm R M₂} {f : M₁ →ₗ[R] M₂}
    (hf₁ : IsSimilitudeWith Q₁ Q₂ c₁ f) (hf₂ : IsSimilitudeWith Q₁ Q₂ c₂ f)
    {x₀ : M₁} (hx₀ : Q₁ x₀ ∈ nonZeroDivisors R) : c₁ = c₂ :=
  hf₁.eq_of_smul_eq_zero_imp hf₂ fun r hr ↦ hx₀.2 r hr

/-- When `Q : QuadraticForm R M` attains a non-zero-divisor value, `generalOrthogonalAutHom Q` is
injective. -/
lemma generalOrthogonalAutHom_injective_of_mem_nonZeroDivisors {Q : QuadraticForm R M}
    {x₀ : M} (hx₀ : Q x₀ ∈ nonZeroDivisors R) : Function.Injective (generalOrthogonalAutHom Q) :=
  generalOrthogonalAutHom_injective_of_smul_eq_zero_imp fun r hr ↦ hx₀.2 r hr

/-- When $Q : M \to R$ attains a non-zero-divisor value, projecting onto the underlying linear
automorphism is a group isomorphism `Q.generalOrthogonalGroup ≃*
Q.generalOrthogonalAutSubgroup`. -/
noncomputable def generalOrthogonalGroupMulEquivAutSubgroup {Q : QuadraticForm R M}
    {x₀ : M} (hx₀ : Q x₀ ∈ nonZeroDivisors R) :
    generalOrthogonalGroup Q ≃* generalOrthogonalAutSubgroup Q :=
  generalOrthogonalGroupMulEquivAutSubgroupOfSMulEqZeroImp fun r hr ↦ hx₀.2 r hr

/-- Applying `generalOrthogonalGroupMulEquivAutSubgroup` extracts the underlying linear
automorphism. -/
@[simp]
lemma coe_generalOrthogonalGroupMulEquivAutSubgroup_apply {Q : QuadraticForm R M}
    {x₀ : M} (hx₀ : Q x₀ ∈ nonZeroDivisors R) (g : generalOrthogonalGroup Q) :
    (generalOrthogonalGroupMulEquivAutSubgroup hx₀ g : M ≃ₗ[R] M) = (g : (M ≃ₗ[R] M) × Rˣ).1 := rfl

end CommRingMonoid

section CommRingGroup

variable {R M M₁ M₂ P : Type*} [CommRing R]
  [AddCommGroup M] [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup P]
  [Module R M] [Module R M₁] [Module R M₂] [Module R P]
  {Q : QuadraticForm R M} {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P}
  {c : R} {f : M₁ →ₗ[R] M₂}

/-- Negating a quadratic similitude `f` preserves `IsSimilitudeWith` with the same multiplier. -/
lemma IsSimilitudeWith.neg (hf : IsSimilitudeWith Q₁ Q₂ c f) : IsSimilitudeWith Q₁ Q₂ c (-f) :=
  fun x ↦ by rw [LinearMap.neg_apply, QuadraticMap.map_neg, hf.apply]

/-- Every quadratic similitude of $Q : M \to R$ is a bilinear similitude of `Q.polarBilin` with
the same multiplier. -/
theorem IsSimilitudeWith.polarBilin {f : M →ₗ[R] M} (hf : IsSimilitudeWith Q Q c f) :
    PaperLib.LinearMap.BilinForm.IsSimilitudeWith Q.polarBilin c f :=
  fun x y ↦ by simpa only [polarBilin_apply_apply, smul_eq_mul] using hf.polar_apply x y

/-- When multiplication by `2 : R` is regular, bilinear similitudes of `Q.polarBilin` coincide with
quadratic similitudes of `Q`. -/
lemma isSimilitudeWith_polarBilin_iff_of_isSMulRegular (h2 : IsSMulRegular R (2 : R))
    {f : M →ₗ[R] M} :
    PaperLib.LinearMap.BilinForm.IsSimilitudeWith Q.polarBilin c f ↔ IsSimilitudeWith Q Q c f := by
  rw [isSimilitudeWith_iff_polar_of_isSMulRegular h2,
    PaperLib.LinearMap.BilinForm.isSimilitudeWith_iff]
  simp only [polarBilin_apply_apply, smul_eq_mul]

/-- When $2$ is invertible in $R$, $f$ is a bilinear similitude of `Q.polarBilin` with
multiplier $c$ if and only if it is a quadratic similitude of $Q$ with multiplier $c$. -/
@[simp]
theorem isSimilitudeWith_polarBilin_iff [Invertible (2 : R)] {f : M →ₗ[R] M} :
    PaperLib.LinearMap.BilinForm.IsSimilitudeWith Q.polarBilin c f ↔ IsSimilitudeWith Q Q c f :=
  isSimilitudeWith_polarBilin_iff_of_isSMulRegular ((isUnit_of_invertible (2 : R)).isSMulRegular R)

/-- When `2` is invertible in `R`, `Q.generalOrthogonalGroup` coincides with the bilinear
similitude group of `Q.polarBilin`. -/
lemma generalOrthogonalGroup_eq_similitudeGroup_polarBilin [Invertible (2 : R)]
    (Q : QuadraticForm R M) :
    generalOrthogonalGroup Q = PaperLib.LinearMap.BilinForm.similitudeGroup Q.polarBilin := by
  ext p
  simp only [mem_generalOrthogonalGroup_iff, PaperLib.LinearMap.BilinForm.mem_similitudeGroup_iff,
    isSimilitudeWith_polarBilin_iff]

end CommRingGroup

/-! ### 4. Non-square multiplier and non-similitude witnesses on `ℤ × ℤ` -/

section IntHyperbolicWitnesses

/-- Standard integral hyperbolic quadratic form $Q(x_1, x_2) = x_1 x_2$ on $\mathbb{Z}^2$. -/
def intHyperbolicForm : QuadraticForm ℤ (ℤ × ℤ) :=
  LinearMap.BilinMap.toQuadraticMap
    ((LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ))

/-- Evaluating `intHyperbolicForm` on `(x₁, x₂)` yields `x₁ * x₂`. -/
@[simp, grind =]
lemma intHyperbolicForm_apply (x : ℤ × ℤ) : intHyperbolicForm x = x.1 * x.2 := rfl

/-- Linear automorphism $(x_1, x_2) \mapsto (-x_1, x_2)$ of $\mathbb{Z} \times \mathbb{Z}$. -/
def intHyperbolicNegFstEquiv : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (-x.1, x.2)
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' r x := by ext <;> simp
  invFun x := (-x.1, x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

/-- Evaluating `intHyperbolicNegFstEquiv` on `(x₁, x₂)` yields `(-x₁, x₂)`. -/
@[simp, grind =]
lemma intHyperbolicNegFstEquiv_apply (x : ℤ × ℤ) : intHyperbolicNegFstEquiv x = (-x.1, x.2) := rfl

/-- Positive witness: `intHyperbolicNegFstEquiv` is a quadratic similitude of `intHyperbolicForm`
with multiplier `-1 : ℤ`. -/
lemma isSimilitudeWith_intHyperbolicNegFstEquiv :
    IsSimilitudeWith intHyperbolicForm intHyperbolicForm (-1 : ℤ)
      intHyperbolicNegFstEquiv.toLinearMap := by
  intro x; simp [intHyperbolicForm_apply, intHyperbolicNegFstEquiv_apply]

/-- Bundled element of $\mathrm{GO}(\mathtt{intHyperbolicForm})$ given by $(x_1, x_2) \mapsto
(-x_1, x_2)$ with multiplier $-1 \in \mathbb{Z}^\times$. -/
def intHyperbolicNegFstSimilitude : generalOrthogonalGroup intHyperbolicForm :=
  ⟨(intHyperbolicNegFstEquiv, -1), isSimilitudeWith_intHyperbolicNegFstEquiv⟩

/-- Coercion of `intHyperbolicNegFstSimilitude` to `((ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)) × ℤˣ`. -/
@[simp, grind =]
lemma coe_intHyperbolicNegFstSimilitude :
    (intHyperbolicNegFstSimilitude : ((ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)) × ℤˣ) =
      (intHyperbolicNegFstEquiv, -1) := rfl

/-- The multiplier of `intHyperbolicNegFstSimilitude` is `-1 ∈ ℤˣ`. -/
@[grind =]
lemma similitudeMultiplier_intHyperbolicNegFstSimilitude :
    similitudeMultiplier intHyperbolicForm intHyperbolicNegFstSimilitude = -1 := rfl

/-- Witness that $\mu_Q$ on $\mathrm{GO}(Q)$ can attain non-square units:
`intHyperbolicNegFstSimilitude` has multiplier $-1 \notin (\mathbb{Z}^\times)^2$. -/
theorem not_isSquare_similitudeMultiplier_intHyperbolicNegFstSimilitude :
    ¬ IsSquare (similitudeMultiplier intHyperbolicForm intHyperbolicNegFstSimilitude) := by
  rw [similitudeMultiplier_intHyperbolicNegFstSimilitude]
  rintro ⟨u, hu⟩
  have hval : (-1 : ℤ) = (u : ℤ) * (u : ℤ) := congrArg Units.val hu
  have hnonneg : (0 : ℤ) ≤ (u : ℤ) * (u : ℤ) := mul_self_nonneg (u : ℤ)
  omega

/-- First-coordinate projection endomorphism $(x_1, x_2) \mapsto (x_1, 0)$ on $\mathbb{Z}^2$. -/
def intHyperbolicProjFst : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (x.1, 0)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- Evaluating `intHyperbolicProjFst` on `(x₁, x₂)` yields `(x₁, 0)`. -/
@[simp, grind =]
lemma intHyperbolicProjFst_apply (x : ℤ × ℤ) : intHyperbolicProjFst x = (x.1, 0) := rfl

/-- Negative witness: for every nonzero $c \in \mathbb{Z}$, `intHyperbolicProjFst` is not a
quadratic similitude of `intHyperbolicForm` with multiplier $c$. -/
theorem not_isSimilitudeWith_intHyperbolicProjFst_of_ne_zero {c : ℤ} (hc : c ≠ 0) :
    ¬ IsSimilitudeWith intHyperbolicForm intHyperbolicForm c intHyperbolicProjFst := by
  intro h
  have hval := h.apply (1, 1)
  simp only [intHyperbolicProjFst_apply, intHyperbolicForm_apply, mul_zero, smul_eq_mul,
    mul_one] at hval
  exact hc hval.symm

/-- Positive witness: `intHyperbolicForm` on `ℤ × ℤ` is self-similar with non-square unit
multiplier `-1 ∈ ℤˣ`. -/
theorem isSimilarWith_intHyperbolicForm_neg_one :
    IsSimilarWith intHyperbolicForm intHyperbolicForm (-1) :=
  isSimilarWith_iff_exists_linearEquiv.mpr
    ⟨intHyperbolicNegFstEquiv, isSimilitudeWith_intHyperbolicNegFstEquiv⟩

/-- Positive witness: `intHyperbolicForm` on `ℤ × ℤ` is similar to itself via the non-square unit
multiplier `-1 ∈ ℤˣ`. -/
theorem isSimilar_intHyperbolicForm_self :
    IsSimilar intHyperbolicForm intHyperbolicForm :=
  ⟨-1, isSimilarWith_intHyperbolicForm_neg_one⟩

/-- Standard integral sum-of-two-squares quadratic form `Q(x₁, x₂) = x₁² + x₂²` on `ℤ × ℤ`. -/
def intSumSqForm : QuadraticForm ℤ (ℤ × ℤ) :=
  LinearMap.BilinMap.toQuadraticMap
    ((LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.fst ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ) +
      (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.snd ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ))

/-- Evaluating `intSumSqForm` on `(x₁, x₂)` yields `x₁ * x₁ + x₂ * x₂`. -/
@[simp, grind =]
lemma intSumSqForm_apply (x : ℤ × ℤ) : intSumSqForm x = x.1 * x.1 + x.2 * x.2 := rfl

/-- Negative witness: `intSumSqForm` on `ℤ × ℤ` is not self-similar with multiplier `-1 ∈ ℤˣ`. -/
theorem not_isSimilarWith_intSumSqForm_neg_one :
    ¬ IsSimilarWith intSumSqForm intSumSqForm (-1) := by
  intro h
  obtain ⟨e, he⟩ := isSimilarWith_iff_exists_linearEquiv.mp h
  have hval := he.apply_equiv (1, 0)
  simp only [intSumSqForm_apply, mul_one, mul_zero, add_zero, Units.val_neg, Units.val_one,
    smul_eq_mul] at hval
  have h1 : 0 ≤ (e (1, 0)).1 * (e (1, 0)).1 := mul_self_nonneg _
  have h2 : 0 ≤ (e (1, 0)).2 * (e (1, 0)).2 := mul_self_nonneg _
  omega

/-- Negative witness: the isotropic form `intHyperbolicForm` and the anisotropic form
`intSumSqForm` on `ℤ × ℤ` are not similar for any unit multiplier in `ℤˣ`. -/
theorem not_isSimilar_intHyperbolicForm_intSumSqForm :
    ¬ IsSimilar intHyperbolicForm intSumSqForm := by
  rintro ⟨u, hu⟩
  obtain ⟨e, he⟩ := isSimilarWith_iff_exists_linearEquiv.mp hu
  have hval := he.apply_equiv (1, 0)
  simp only [intSumSqForm_apply, intHyperbolicForm_apply, mul_zero, smul_zero] at hval
  have h1 : 0 ≤ (e (1, 0)).1 * (e (1, 0)).1 := mul_self_nonneg _
  have h2 : 0 ≤ (e (1, 0)).2 * (e (1, 0)).2 := mul_self_nonneg _
  have he0 : e (1, 0) = 0 := by
    ext
    · exact mul_self_eq_zero.mp (by omega)
    · exact mul_self_eq_zero.mp (by omega)
  have h10 : ((1 : ℤ), (0 : ℤ)) = 0 := e.injective (he0.trans (map_zero e).symm)
  exact one_ne_zero (congrArg Prod.fst h10)

end IntHyperbolicWitnesses

/-! ### 5. Subspace, radical, polar kernel, and total isotropy invariance -/

section SubspaceInvarianceSemiring

variable {R M M₁ M₂ P : Type*} [CommSemiring R]
  [AddCommMonoid M] [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid P]
  [Module R M] [Module R M₁] [Module R M₂] [Module R P]
  {Q : QuadraticMap R M P} {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P}

/-- A linear equivalence $e : M_1 \simeq_R M_2$ that is a similitude with unit multiplier $u \in
R^\times$ preserves and reflects total isotropy of submodules. -/
theorem IsSimilitudeWith.isTotallyIsotropic_map_iff {e : M₁ ≃ₗ[R] M₂} {u : Rˣ}
    (he : IsSimilitudeWith Q₁ Q₂ (u : R) e.toLinearMap) (W : Submodule R M₁) :
    Q₂.IsTotallyIsotropic (W.map e.toLinearMap) ↔ Q₁.IsTotallyIsotropic W := by
  simp only [isTotallyIsotropic_iff, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun x _ ↦ ?_
  rw [he.apply_equiv x, u.isUnit.smul_eq_zero]

/-- Every element of `Q.generalOrthogonalGroup` preserves and reflects total isotropy. -/
@[simp]
theorem isTotallyIsotropic_map_generalOrthogonalGroup_iff
    (g : generalOrthogonalGroup Q) (W : Submodule R M) :
    Q.IsTotallyIsotropic (W.map g.val.1.toLinearMap) ↔ Q.IsTotallyIsotropic W :=
  g.property.isTotallyIsotropic_map_iff W

end SubspaceInvarianceSemiring

section SubspaceInvarianceRing

variable {R M M₁ M₂ P : Type*} [CommRing R]
  [AddCommGroup M] [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup P]
  [Module R M] [Module R M₁] [Module R M₂] [Module R P]
  {Q : QuadraticMap R M P} {Q₁ : QuadraticMap R M₁ P} {Q₂ : QuadraticMap R M₂ P}

/-- A linear equivalence $e : M_1 \simeq_R M_2$ that is a similitude with unit multiplier $u \in
R^\times$ maps $\mathrm{rad}(Q_1)$ onto $\mathrm{rad}(Q_2)$. -/
theorem IsSimilitudeWith.map_radical {e : M₁ ≃ₗ[R] M₂} {u : Rˣ}
    (he : IsSimilitudeWith Q₁ Q₂ (u : R) e.toLinearMap) :
    Q₁.radical.map e.toLinearMap = Q₂.radical := by
  have hrad := he.toIsometryEquiv.map_radical
  rwa [radical_smul u.isUnit] at hrad

/-- Every element of `Q.generalOrthogonalGroup` preserves the radical $\mathrm{rad}(Q)$. -/
@[simp]
theorem map_radical_generalOrthogonalGroup (g : generalOrthogonalGroup Q) :
    Q.radical.map g.val.1.toLinearMap = Q.radical := g.property.map_radical

/-- A linear equivalence $e : M_1 \simeq_R M_2$ that is a similitude with unit multiplier $u \in
R^\times$ maps $\ker(B_{Q_1})$ onto $\ker(B_{Q_2})$. -/
theorem IsSimilitudeWith.map_ker_polarBilin {e : M₁ ≃ₗ[R] M₂} {u : Rˣ}
    (he : IsSimilitudeWith Q₁ Q₂ (u : R) e.toLinearMap) :
    Q₁.polarBilin.ker.map e.toLinearMap = Q₂.polarBilin.ker := by
  ext y
  simp only [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.ext_iff,
    polarBilin_apply_apply, LinearMap.zero_apply]
  refine ⟨fun h z ↦ ?_, fun h x ↦ ?_⟩
  · have hz := he.polar_apply (e.symm y) (e.symm z)
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, h
        (e.symm z), smul_zero] at hz
    exact hz
  · have hx := he.polar_apply (e.symm y) x
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, h (e x),
      eq_comm (a := (0 : P)), u.isUnit.smul_eq_zero] at hx
    exact hx

/-- Every element of `Q.generalOrthogonalGroup` preserves the polar kernel $\ker(B_Q)$. -/
@[simp]
theorem map_ker_polarBilin_generalOrthogonalGroup (g : generalOrthogonalGroup Q) :
    Q.polarBilin.ker.map g.val.1.toLinearMap = Q.polarBilin.ker := g.property.map_ker_polarBilin

/-- A unit-multiplier similitude $e : M \simeq_R M$ of $Q : M \to R$ commutes with taking polar
orthogonal complements: $e(W^{\perp_{B_Q}}) = (e(W))^{\perp_{B_Q}}$. -/
theorem IsSimilitudeWith.map_orthogonal_polarBilin {Q : QuadraticForm R M}
    {e : M ≃ₗ[R] M} {u : Rˣ} (he : IsSimilitudeWith Q Q (u : R) e.toLinearMap) (W : Submodule R M) :
    (LinearMap.BilinForm.orthogonal Q.polarBilin W).map e.toLinearMap =
      LinearMap.BilinForm.orthogonal Q.polarBilin (W.map e.toLinearMap) :=
  he.polarBilin.map_orthogonal_eq W

/-- Every element of `Q.generalOrthogonalGroup` commutes with polar orthogonal complements. -/
@[simp]
theorem map_orthogonal_polarBilin_generalOrthogonalGroup {Q : QuadraticForm R M}
    (g : generalOrthogonalGroup Q) (W : Submodule R M) :
    (LinearMap.BilinForm.orthogonal Q.polarBilin W).map g.val.1.toLinearMap =
      LinearMap.BilinForm.orthogonal Q.polarBilin (W.map g.val.1.toLinearMap) :=
  g.property.map_orthogonal_polarBilin W

/-- A linear equivalence that is a unit-multiplier similitude preserves and reflects nondegeneracy
of restrictions to submodules. -/
lemma IsSimilitudeWith.nondegenerate_restrict_map_iff {e : M₁ ≃ₗ[R] M₂} {u : Rˣ}
    (he : IsSimilitudeWith Q₁ Q₂ (u : R) e.toLinearMap) (W : Submodule R M₁) :
    (Q₂.restrict (W.map e.toLinearMap)).Nondegenerate ↔ (Q₁.restrict W).Nondegenerate := by
  have hsim : IsSimilitudeWith (Q₁.restrict W) (Q₂.restrict (W.map e.toLinearMap))
      (u : R) (e.submoduleMap W).toLinearMap := fun w ↦ he.apply w
  rw [← hsim.toIsometryEquiv.nondegenerate_iff, nondegenerate_smul_iff u.isUnit]

/-- Every element of `Q.generalOrthogonalGroup` preserves and reflects nondegeneracy of
restrictions to submodules. -/
@[simp]
lemma nondegenerate_restrict_map_generalOrthogonalGroup_iff
    (g : generalOrthogonalGroup Q) (W : Submodule R M) :
    (Q.restrict (W.map g.val.1.toLinearMap)).Nondegenerate ↔ (Q.restrict W).Nondegenerate :=
  g.property.nondegenerate_restrict_map_iff W

end SubspaceInvarianceRing

/-! ### 6. Determinant scaling on finite free modules and odd-rank squareness -/

section DeterminantScaling

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype ι] [DecidableEq ι] {Q : QuadraticForm R M} {c : R} {f : M →ₗ[R] M}

/-- Determinant identity `det(f)^2 * det(G) = c^|ι| * det(G)` for a similitude `f` of `Q` and its
polar Gram matrix `G` in a finite basis `b`. -/
lemma IsSimilitudeWith.det_sq_mul_det_toMatrix_polarBilin (b : Module.Basis ι R M)
    (hf : IsSimilitudeWith Q Q c f) :
    LinearMap.det f ^ 2 * (LinearMap.BilinForm.toMatrix b Q.polarBilin).det =
      c ^ Fintype.card ι * (LinearMap.BilinForm.toMatrix b Q.polarBilin).det := by
  have hcomp : LinearMap.BilinForm.comp Q.polarBilin f f = c • (Q.polarBilin : BilinForm R M) :=
    PaperLib.LinearMap.BilinForm.isSimilitudeWith_iff_comp.mp hf.polarBilin
  have hmat := congrArg (LinearMap.BilinForm.toMatrix b) hcomp
  rw [LinearMap.BilinForm.toMatrix_comp b b Q.polarBilin f f, map_smul] at hmat
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix,
    Matrix.det_smul] at hdet
  linear_combination hdet

/-- If the polar Gram matrix of $Q : M \to R$ in a basis $b$ has a non-zero-divisor determinant,
then any similitude $f : M \to M$ of $Q$ with multiplier $c$ satisfies $\det(f)^2 =
c^{\mathrm{rank}_R(M)}$. -/
theorem IsSimilitudeWith.det_sq_eq_pow_finrank (b : Module.Basis ι R M)
    (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ∈ nonZeroDivisors R)
    (hf : IsSimilitudeWith Q Q c f) : LinearMap.det f ^ 2 = c ^ Module.finrank R M := by
  nontriviality R
  rw [Module.finrank_eq_card_basis b]
  exact (mul_cancel_right_mem_nonZeroDivisors hG).mp (hf.det_sq_mul_det_toMatrix_polarBilin b)

/-- Scalar determinant scaling `(det e : R)^2 = (u : R)^(finrank R M)` for a linear-equivalence
similitude `e` when the polar Gram determinant in `b` is a non-zero-divisor. -/
lemma IsSimilitudeWith.coe_linearEquiv_det_sq_eq_pow_finrank (b : Module.Basis ι R M)
    (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ∈ nonZeroDivisors R)
    {e : M ≃ₗ[R] M} {u : Rˣ} (he : IsSimilitudeWith Q Q (u : R) e.toLinearMap) :
    (LinearEquiv.det e : R) ^ 2 = (u : R) ^ Module.finrank R M := by
  rw [LinearEquiv.coe_det]; exact he.det_sq_eq_pow_finrank b hG

/-- Unit determinant scaling law in $R^\times$: $(\det e)^2 = u^{\mathrm{rank}_R(M)}$ whenever
the polar Gram determinant in a basis $b$ is a non-zero-divisor. -/
theorem IsSimilitudeWith.linearEquiv_det_sq_eq_pow_finrank (b : Module.Basis ι R M)
    (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ∈ nonZeroDivisors R)
    {e : M ≃ₗ[R] M} {u : Rˣ} (he : IsSimilitudeWith Q Q (u : R) e.toLinearMap) :
    LinearEquiv.det e ^ 2 = u ^ Module.finrank R M := by
  ext; simpa only [Units.val_pow_eq_pow_val] using he.coe_linearEquiv_det_sq_eq_pow_finrank b hG

/-- For every $g = (e, u) \in \mathrm{GO}(Q)$ on a module with basis $b$ whose polar Gram
determinant is a non-zero-divisor, $(\det e)^2 = \mu_Q(g)^{\mathrm{rank}_R(M)}$ in $R^\times$. -/
theorem det_sq_eq_similitudeMultiplier_pow_finrank (b : Module.Basis ι R M)
    (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ∈ nonZeroDivisors R)
    (g : generalOrthogonalGroup Q) : LinearEquiv.det (generalOrthogonalAutHom Q g) ^ 2 =
      similitudeMultiplier Q g ^ Module.finrank R M :=
          g.property.linearEquiv_det_sq_eq_pow_finrank b hG

/-- Scalar-coerced version of `det_sq_eq_similitudeMultiplier_pow_finrank` in `R`. -/
lemma coe_det_sq_eq_similitudeMultiplier_pow_finrank (b : Module.Basis ι R M)
    (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ∈ nonZeroDivisors R)
    (g : generalOrthogonalGroup Q) : (LinearEquiv.det (generalOrthogonalAutHom Q g) : R) ^ 2 =
      (similitudeMultiplier Q g : R) ^ Module.finrank R M :=
  g.property.coe_linearEquiv_det_sq_eq_pow_finrank b hG

/-- On a module of odd rank $d = 2m + 1$ with basis $b$ whose polar Gram determinant is a
non-zero-divisor, the unit multiplier $u \in R^\times$ of any similitude $e : M \simeq_R M$ of
$Q$ is a square in $R^\times$: $u = (\det(e) \cdot u^{-m})^2$. -/
theorem IsSimilitudeWith.isSquare_of_odd_finrank (b : Module.Basis ι R M)
    (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ∈ nonZeroDivisors R)
    (hodd : Odd (Module.finrank R M)) {e : M ≃ₗ[R] M} {u : Rˣ}
    (he : IsSimilitudeWith Q Q (u : R) e.toLinearMap) : IsSquare u := by
  obtain ⟨m, hm⟩ := hodd
  have hdet := he.linearEquiv_det_sq_eq_pow_finrank b hG
  rw [hm] at hdet
  refine ⟨LinearEquiv.det e * (u ^ m)⁻¹, ?_⟩
  calc u = u ^ (2 * m + 1) * (u ^ (2 * m))⁻¹ := by
        rw [pow_succ, mul_right_comm, mul_inv_cancel, one_mul]
    _ = LinearEquiv.det e ^ 2 * (u ^ (2 * m))⁻¹ := by rw [← hdet]
    _ = (LinearEquiv.det e * (u ^ m)⁻¹) * (LinearEquiv.det e * (u ^ m)⁻¹) := by
        rw [← pow_two, mul_pow, inv_pow, ← pow_mul, mul_comm 2 m]

/-- Scalar-coerced version of `IsSimilitudeWith.isSquare_of_odd_finrank`: `(u : R)` is a square in
`R`. -/
lemma IsSimilitudeWith.isSquare_coe_of_odd_finrank (b : Module.Basis ι R M)
    (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ∈ nonZeroDivisors R)
    (hodd : Odd (Module.finrank R M)) {e : M ≃ₗ[R] M} {u : Rˣ}
    (he : IsSimilitudeWith Q Q (u : R) e.toLinearMap) : IsSquare (u : R) :=
  (he.isSquare_of_odd_finrank b hG hodd).map (Units.coeHom R)

/-- On a module of odd rank with basis $b$ whose polar Gram determinant is a non-zero-divisor,
every element $g \in \mathrm{GO}(Q)$ has a square multiplier $\mu_Q(g) \in (R^\times)^2$. -/
theorem isSquare_similitudeMultiplier_of_odd_finrank (b : Module.Basis ι R M)
    (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ∈ nonZeroDivisors R)
    (hodd : Odd (Module.finrank R M)) (g : generalOrthogonalGroup Q) :
    IsSquare (similitudeMultiplier Q g) := g.property.isSquare_of_odd_finrank b hG hodd

/-- On a module of odd rank with basis $b$ whose polar Gram determinant is a non-zero-divisor,
every self-similarity factor $u \in R^\times$ of $Q$ is a square in $R^\times$. -/
theorem IsSimilarWith.isSquare_of_odd_finrank (b : Module.Basis ι R M)
    (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ∈ nonZeroDivisors R)
    (hodd : Odd (Module.finrank R M)) {u : Rˣ} (hu : IsSimilarWith Q Q u) : IsSquare u := by
  obtain ⟨e, he⟩ := isSimilarWith_iff_exists_linearEquiv.mp hu
  exact he.isSquare_of_odd_finrank b hG hodd

/-- Scalar-coerced version of `IsSimilarWith.isSquare_of_odd_finrank`: `(u : R)` is a square in
`R`. -/
lemma IsSimilarWith.isSquare_coe_of_odd_finrank (b : Module.Basis ι R M)
    (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ∈ nonZeroDivisors R)
    (hodd : Odd (Module.finrank R M)) {u : Rˣ} (hu : IsSimilarWith Q Q u) : IsSquare (u : R) :=
  (hu.isSquare_of_odd_finrank b hG hodd).map (Units.coeHom R)

section IsDomain

variable [IsDomain R]

/-- Over an integral domain $R$, if the polar Gram matrix of $Q$ in a basis $b$ has nonzero
determinant, then $(\det e)^2 = u^{\mathrm{rank}_R(M)}$ in $R^\times$ for any unit-multiplier
similitude $e : M \simeq_R M$. -/
theorem IsSimilitudeWith.linearEquiv_det_sq_eq_pow_finrank_of_det_ne_zero
    (b : Module.Basis ι R M) (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ≠ 0)
    {e : M ≃ₗ[R] M} {u : Rˣ} (he : IsSimilitudeWith Q Q (u : R) e.toLinearMap) :
    LinearEquiv.det e ^ 2 = u ^ Module.finrank R M :=
  he.linearEquiv_det_sq_eq_pow_finrank b (mem_nonZeroDivisors_of_ne_zero hG)

/-- Over an integral domain, `(det (generalOrthogonalAutHom Q g))^2 = (similitudeMultiplier Q g)^d`
when the polar Gram determinant in `b` is nonzero. -/
lemma det_sq_eq_similitudeMultiplier_pow_finrank_of_det_ne_zero
    (b : Module.Basis ι R M) (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ≠ 0)
    (g : generalOrthogonalGroup Q) : LinearEquiv.det (generalOrthogonalAutHom Q g) ^ 2 =
      similitudeMultiplier Q g ^ Module.finrank R M :=
  g.property.linearEquiv_det_sq_eq_pow_finrank_of_det_ne_zero b hG

/-- Over an integral domain $R$, on a module of odd rank whose polar Gram determinant in a basis
$b$ is nonzero, the unit multiplier $u \in R^\times$ of any similitude $e : M \simeq_R M$ of $Q$
is a square in $R^\times$. -/
theorem IsSimilitudeWith.isSquare_of_odd_finrank_of_det_ne_zero
    (b : Module.Basis ι R M) (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ≠ 0)
    (hodd : Odd (Module.finrank R M)) {e : M ≃ₗ[R] M} {u : Rˣ}
    (he : IsSimilitudeWith Q Q (u : R) e.toLinearMap) : IsSquare u :=
  he.isSquare_of_odd_finrank b (mem_nonZeroDivisors_of_ne_zero hG) hodd

/-- Over an integral domain, every `g ∈ generalOrthogonalGroup Q` has a square multiplier in odd
rank when the polar Gram determinant in `b` is nonzero. -/
lemma isSquare_similitudeMultiplier_of_odd_finrank_of_det_ne_zero
    (b : Module.Basis ι R M) (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ≠ 0)
    (hodd : Odd (Module.finrank R M)) (g : generalOrthogonalGroup Q) :
    IsSquare (similitudeMultiplier Q g) :=
        g.property.isSquare_of_odd_finrank_of_det_ne_zero b hG hodd

/-- Over an integral domain, every self-similarity unit factor of `Q` is a square in `Rˣ` in odd
rank when the polar Gram determinant in `b` is nonzero. -/
lemma IsSimilarWith.isSquare_of_odd_finrank_of_det_ne_zero
    (b : Module.Basis ι R M) (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ≠ 0)
    (hodd : Odd (Module.finrank R M)) {u : Rˣ} (hu : IsSimilarWith Q Q u) : IsSquare u :=
  hu.isSquare_of_odd_finrank b (mem_nonZeroDivisors_of_ne_zero hG) hodd

/-- Scalar-coerced version of `IsSimilarWith.isSquare_of_odd_finrank_of_det_ne_zero`: `(u : R)` is
a square in `R`. -/
lemma IsSimilarWith.isSquare_coe_of_odd_finrank_of_det_ne_zero
    (b : Module.Basis ι R M) (hG : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det ≠ 0)
    (hodd : Odd (Module.finrank R M)) {u : Rˣ} (hu : IsSimilarWith Q Q u) : IsSquare (u : R) :=
  (hu.isSquare_of_odd_finrank_of_det_ne_zero b hG hodd).map (Units.coeHom R)

end IsDomain

end DeterminantScaling

/-! ### 7. Witt's extension theorem for subspace similitudes -/

section WittSimilitudeExtension

variable {K V : Type*} [Field K] [Invertible (2 : K)]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q : QuadraticForm K V} {W W' : Submodule K V}

/-- **Witt's extension theorem for subspace similitudes**: over a field $K$ with
$\mathrm{char}(K) \ne 2$, if $W \le V$ is a nondegenerate subspace of a finite-dimensional
quadratic space $(V, Q)$, $g_0 \in \mathrm{GO}(Q)$ is an ambient similitude of multiplier $u \in
K^\times$, and $f : W \simeq_K W'$ is a $K$-linear isomorphism satisfying $Q(f(w)) = u \cdot
Q(w)$ for all $w \in W$, then $f$ extends to an ambient similitude $g \in \mathrm{GO}(Q)$ of the
same multiplier $u$ agreeing with $f$ on $W$. -/
theorem exists_mem_generalOrthogonalGroup_eq_on_submodule
    (hW : (Q.restrict W).Nondegenerate) {u : Kˣ}
    (g₀ : generalOrthogonalGroup Q) (hg₀ : similitudeMultiplier Q g₀ = u)
    (f : W ≃ₗ[K] W') (hf : ∀ w : W, Q (f w) = (u : K) * Q w) : ∃ g : generalOrthogonalGroup Q,
      similitudeMultiplier Q g = u ∧ ∀ w : W, (g.val.1 : V → V) w = f w := by
  let e₀ : V ≃ₗ[K] V := g₀.val.1
  have he₀ : IsSimilitudeWith Q Q (u : K) e₀.toLinearMap := hg₀ ▸ g₀.property
  have he₀_symm : IsSimilitudeWith Q Q (↑u⁻¹ : K) e₀.symm.toLinearMap := he₀.symm
  let W'' : Submodule K V := W'.map e₀.symm.toLinearMap
  let h_lin : W ≃ₗ[K] W'' := f.trans (e₀.symm.submoduleMap W')
  have h_map : ∀ w : W, (Q.restrict W'') (h_lin w) = (Q.restrict W) w := fun w ↦ by
    change Q (e₀.symm (f w)) = Q w
    rw [he₀_symm.apply_equiv (f w), smul_eq_mul, hf w, ← mul_assoc, Units.inv_mul, one_mul]
  let h_iso : (Q.restrict W).IsometryEquiv (Q.restrict W'') :=
    { h_lin with map_app' := h_map }
  obtain ⟨e_ext, he_ext⟩ := h_iso.exists_extension hW
  let e : V ≃ₗ[K] V := e_ext.toLinearEquiv.trans e₀
  have he_sim : IsSimilitudeWith Q Q (u : K) e.toLinearMap := fun x ↦ by
    change Q (e₀ (e_ext x)) = (u : K) • Q x
    rw [he₀.apply_equiv (e_ext x), e_ext.map_app x]
  refine ⟨⟨(e, u), he_sim⟩, rfl, fun w ↦ ?_⟩
  change e₀ (e_ext (w : V)) = (f w : V)
  rw [he_ext w]
  exact e₀.apply_symm_apply (f w : V)

end WittSimilitudeExtension

end QuadraticMap

module

public import PaperLib.LinearAlgebra.QuadraticForm.DividedSquare
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Restrict
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.TensorProduct.Submodule

/-!
# The Dickson Invariant and Characteristic-Two Cartan--Dieudonné Theorem

Intrinsic theory of the **Dickson invariant** $D_Q \colon \mathrm{O}(Q) \to \mathbb{Z}/2\mathbb{Z}$,
the **characteristic-two Cartan--Dieudonné theorem**, and the **Dickson kernel subgroup**
$\Omega(Q)$ for finite-dimensional quadratic spaces $(V, Q)$ over fields $K$ of characteristic $2$
with nondegenerate polar bilinear form $B_Q$.

Multiplicativity of $D_Q(g) = \dim_K \mathrm{im}(g - \mathrm{id}) \bmod 2$ holds over *every* field
of characteristic $2$ (including $\mathbb{F}_2$, where the $4$-dimensional hyperbolic form
$x_0 x_1 + x_2 x_3$ is the Dieudonné exception to reflection generation) via residual-fixed duality,
the transvection parity step $D_Q(g \rho_v) = D_Q(g) + 1$, characteristic-$2$ Cartan--Dieudonné for
$|K| \ge 4$, and scalar extension $K \hookrightarrow K(X)$ via `QuadraticForm.charFreeBaseChange`.

## Main declarations

- Residual-fixed duality & char-`2` basics: `QuadraticForm.range_sub_id_eq_orthogonal_ker_sub_id`,
  `QuadraticForm.mem_range_sub_id_iff_polarBilin_eq_zero`, `QuadraticForm.isAlt_polarBilin`,
  `QuadraticForm.even_finrank_of_polarBilin_nondegenerate`,
  `QuadraticForm.exists_anisotropic_of_polarBilin_nondegenerate`.
- Dickson rank & transvection step: `QuadraticForm.dicksonRank`, `QuadraticForm.dicksonRank_one`,
  `QuadraticForm.dicksonRank_reflectionOrthogonal`,
  `QuadraticForm.dicksonRank_mul_reflectionOrthogonal`, `QuadraticForm.dicksonRank_mul`.
- Characteristic-`2` Cartan--Dieudonné & base change:
  `QuadraticForm.exists_reflectionOrthogonal_list_prod_eq_of_charTwo`,
  `QuadraticForm.exists_reflectionOrthogonal_list_prod_eq_of_infinite`,
  `QuadraticForm.orthogonalGroupBaseChange`, `QuadraticForm.dicksonRank_orthogonalGroupBaseChange`.
- Dickson invariant, kernel & `ZMod 2` witnesses: `QuadraticForm.dicksonInvariant`,
  `QuadraticForm.dicksonInvariant_surjective`, `QuadraticForm.dicksonKer`,
  `QuadraticForm.dicksonKerSubgroup`, `QuadraticForm.index_dicksonKer`,
  `QuadraticForm.commutator_le_dicksonKer`, `QuadraticForm.charTwoHyperbolicFormFour`.

## References

* Coen del Valle, Nick Gill, Pablo Spiga, *On the maximum relational complexity of affine
  groups*, arXiv:2610.20077 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open QuadraticMap TauCeti.QuadraticMap
open scoped TensorProduct

namespace QuadraticForm

section ResidualFixedDuality

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma polarBilin_symm (Q : QuadraticForm R M) (x y : M) :
    Q.polarBilin x y = Q.polarBilin y x := QuadraticMap.polar_comm Q x y

private lemma map_add_polarBilin (Q : QuadraticForm R M) (x y : M) :
    Q (x + y) = Q x + Q y + Q.polarBilin x y := QuadraticMap.map_add Q x y

/-- For every `g ∈ O(Q)`, `range (g - id)` is polar-orthogonal to `ker (g - id)`. -/
theorem polarBilin_eq_zero_of_mem_range_sub_id_of_mem_ker_sub_id {Q : QuadraticForm R M}
    (g : orthogonalGroup Q) {u w : M}
    (hu : u ∈ LinearMap.range ((g : M ≃ₗ[R] M).toLinearMap - LinearMap.id))
    (hw : w ∈ LinearMap.ker ((g : M ≃ₗ[R] M).toLinearMap - LinearMap.id)) :
    Q.polarBilin u w = 0 := by
  obtain ⟨x, rfl⟩ := hu
  have hgw : (g : M ≃ₗ[R] M) w = w := sub_eq_zero.mp (by simpa using hw)
  simp only [LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply, map_sub,
    QuadraticMap.polarBilin_apply_apply]
  rw [← hgw, polar_apply_of_mem_orthogonalGroup g.property, hgw, sub_self]

end ResidualFixedDuality

section ResidualFixedField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Residual-fixed duality**: when `Q.polarBilin` is nondegenerate on a finite-dimensional
space, `range (g - id)` equals the polar orthogonal complement of `ker (g - id)`. -/
theorem range_sub_id_eq_orthogonal_ker_sub_id [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (g : orthogonalGroup Q) :
    LinearMap.range ((g : V ≃ₗ[K] V).toLinearMap - LinearMap.id) =
      LinearMap.BilinForm.orthogonal Q.polarBilin
        (LinearMap.ker ((g : V ≃ₗ[K] V).toLinearMap - LinearMap.id)) := by
  set T : V →ₗ[K] V := (g : V ≃ₗ[K] V).toLinearMap - LinearMap.id
  have hle : LinearMap.range T ≤ LinearMap.BilinForm.orthogonal Q.polarBilin (LinearMap.ker T) :=
    fun u hu w hw ↦ polarBilin_symm Q w u ▸
      polarBilin_eq_zero_of_mem_range_sub_id_of_mem_ker_sub_id g hu hw
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  have h2 := LinearMap.BilinForm.finrank_orthogonal hQ (LinearMap.ker T)
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- Membership in `range (g - id)` via polar orthogonality to `ker (g - id)`. -/
theorem mem_range_sub_id_iff_polarBilin_eq_zero [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (g : orthogonalGroup Q) (v : V) :
    v ∈ LinearMap.range ((g : V ≃ₗ[K] V).toLinearMap - LinearMap.id) ↔
      ∀ w ∈ LinearMap.ker ((g : V ≃ₗ[K] V).toLinearMap - LinearMap.id), Q.polarBilin v w = 0 := by
  rw [range_sub_id_eq_orthogonal_ker_sub_id hQ g, LinearMap.BilinForm.mem_orthogonal_iff]
  exact ⟨fun h w hw ↦ polarBilin_symm Q v w ▸ h w hw, fun h w hw ↦ polarBilin_symm Q w v ▸ h w hw⟩

/-- Every quadratic form with nondegenerate polar form on a nontrivial space admits an
anisotropic vector. -/
theorem exists_anisotropic_of_polarBilin_nondegenerate [Nontrivial V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) : ∃ v : V, Q v ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  by_cases hQx : Q x ≠ 0; · exact ⟨x, hQx⟩
  push Not at hQx
  obtain ⟨y, hy⟩ : ∃ y : V, Q.polarBilin x y ≠ 0 := by
    by_contra h; push Not at h; exact hx (hQ.1 x h)
  by_cases hQy : Q y ≠ 0; · exact ⟨y, hQy⟩
  push Not at hQy
  exact ⟨x + y, by rw [map_add_polarBilin, hQx, hQy, zero_add, zero_add]; exact hy⟩

/-- In characteristic `2`, `Q.polarBilin` is alternating. -/
theorem isAlt_polarBilin [CharP K 2] (Q : QuadraticForm K V) : Q.polarBilin.IsAlt := fun x ↦ by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul,
    CharTwo.add_self_eq_zero]

/-- In characteristic `2`, a finite-dimensional quadratic space with nondegenerate polar form has
even dimension. -/
theorem even_finrank_of_polarBilin_nondegenerate [CharP K 2] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) : Even (Module.finrank K V) :=
  LinearMap.BilinForm.IsAlt.even_finrank (isAlt_polarBilin Q) hQ

end ResidualFixedField

private lemma neg_vec_eq_self (K : Type*) [Field K] [CharP K 2] {V : Type*}
    [AddCommGroup V] [Module K V] (v : V) : -v = v := by
  rw [← neg_one_smul K v, CharTwo.neg_eq, one_smul]

private lemma add_self_vec_eq_zero (K : Type*) [Field K] [CharP K 2] {V : Type*}
    [AddCommGroup V] [Module K V] (v : V) : v + v = 0 :=
  (congrArg (v + ·) (neg_vec_eq_self K v).symm).trans (add_neg_cancel v)

private lemma sub_vec_eq_add (K : Type*) [Field K] [CharP K 2] {V : Type*}
    [AddCommGroup V] [Module K V] (u v : V) : u - v = u + v := by
  rw [sub_eq_add_neg, neg_vec_eq_self K]

private lemma eq_of_add_eq_zero_vec (K : Type*) [Field K] [CharP K 2] {V : Type*}
    [AddCommGroup V] [Module K V] {u v : V} (h : u + v = 0) : u = v := by
  rw [← add_zero u, ← add_self_vec_eq_zero K v, ← add_assoc, h, zero_add]

private lemma add_sq_charTwo {K : Type*} [Field K] [CharP K 2] (a b : K) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [add_sq, CharTwo.two_eq_zero (R := K), zero_mul, zero_mul, add_zero]

private lemma reflection_apply_charTwo {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V]
    [Module K V] (Q : QuadraticForm K V) (v : V) [Invertible (Q v)] (y : V) :
    reflection Q v y = y + (⅟(Q v) * Q.polarBilin v y) • v := by
  rw [reflection_apply, sub_vec_eq_add K, QuadraticMap.polarBilin_apply_apply]

section DicksonRank

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The **Dickson rank** of `g ∈ O(Q)`: the parity in `ZMod 2` of `finrank K (range (g - id))`. -/
noncomputable def dicksonRank (Q : QuadraticForm K V) (g : orthogonalGroup Q) : ZMod 2 :=
  (Module.finrank K (LinearMap.range ((g : V ≃ₗ[K] V).toLinearMap - LinearMap.id)) : ZMod 2)

/-- Definitional formula for `QuadraticForm.dicksonRank`. -/
theorem dicksonRank_def (Q : QuadraticForm K V) (g : orthogonalGroup Q) :
    dicksonRank Q g =
      (Module.finrank K (LinearMap.range ((g : V ≃ₗ[K] V).toLinearMap - LinearMap.id)) : ZMod 2) :=
  rfl

/-- The identity transformation has Dickson rank `0`. -/
@[simp, grind =]
theorem dicksonRank_one (Q : QuadraticForm K V) : dicksonRank Q 1 = 0 := by
  have hT : (((1 : orthogonalGroup Q) : V ≃ₗ[K] V).toLinearMap - LinearMap.id) = 0 := by ext x; simp
  rw [dicksonRank_def, hT, LinearMap.range_zero, finrank_bot, Nat.cast_zero]

/-- Conjugation by an isometric equivalence preserves `dicksonRank`. -/
@[simp]
theorem dicksonRank_orthogonalGroupCongr {V' : Type*} [AddCommGroup V'] [Module K V']
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K V'}
    (e : Q₁.IsometryEquiv Q₂) (g : orthogonalGroup Q₁) :
    dicksonRank Q₂ (e.orthogonalGroupCongr g) = dicksonRank Q₁ g := by
  rw [dicksonRank_def, dicksonRank_def]; congr 1
  set T₁ : V →ₗ[K] V := (g : V ≃ₗ[K] V).toLinearMap - LinearMap.id
  set T₂ : V' →ₗ[K] V' := (e.orthogonalGroupCongr g : V' ≃ₗ[K] V').toLinearMap - LinearMap.id
  have hrange : LinearMap.range T₂ = (LinearMap.range T₁).map e.toLinearEquiv.toLinearMap := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨T₁ (e.toLinearEquiv.symm x), ⟨_, rfl⟩, by rw [← hx]; simp [T₁, T₂]⟩,
      fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨e.toLinearEquiv x, by rw [← hy]; simp [T₁, T₂]⟩⟩
  rw [hrange]; exact LinearEquiv.finrank_map_eq e.toLinearEquiv (LinearMap.range T₁)

private lemma finrank_eq_finrank_inf_add_one_of_not_le [FiniteDimensional K V] {W U : Submodule K V}
    (hW : Module.finrank K W + 1 = Module.finrank K V) (hUW : ¬ U ≤ W) :
    Module.finrank K U = Module.finrank K (↥(U ⊓ W)) + 1 := by
  have hgt : Module.finrank K W < Module.finrank K (↥(U ⊔ W)) := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne le_sup_right fun heq ↦ hUW (heq ▸ le_sup_left))
  have hle := Submodule.finrank_le (U ⊔ W)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

/-- **Transvection parity step**: in characteristic `2`, right-multiplying `g ∈ O(Q)` by an
orthogonal transvection `reflectionOrthogonal Q v` flips `dicksonRank Q` by `1` in `ZMod 2`. -/
theorem dicksonRank_mul_reflectionOrthogonal [FiniteDimensional K V] [CharP K 2]
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    (g : orthogonalGroup Q) (v : V) [Invertible (Q v)] :
    dicksonRank Q (g * reflectionOrthogonal Q v) = dicksonRank Q g + 1 := by
  set ρ := reflectionOrthogonal Q v
  set T₁ : V →ₗ[K] V := (g : V ≃ₗ[K] V).toLinearMap - LinearMap.id
  set T₂ : V →ₗ[K] V := ((g * ρ : orthogonalGroup Q) : V ≃ₗ[K] V).toLinearMap - LinearMap.id
  set K₁ := LinearMap.ker T₁; set K₂ := LinearMap.ker T₂; set W := LinearMap.ker (Q.polarBilin v)
  have hQv_ne : Q v ≠ 0 := (isUnit_of_invertible (Q v)).ne_zero
  have hW_codim : Module.finrank K W + 1 = Module.finrank K V := by
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : V, Q.polarBilin v y₀ ≠ 0 := by
      by_contra h; push Not at h; exact hQv_ne (by rw [hQ.1 v h, map_zero])
    have htop : LinearMap.range (Q.polarBilin v) = ⊤ := eq_top_iff.mpr fun a _ ↦
      ⟨(a * (Q.polarBilin v y₀)⁻¹) • y₀, by
        rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy₀, mul_one]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker (Q.polarBilin v)
    rw [htop, finrank_top, Module.finrank_self] at hrn
    change 1 + Module.finrank K W = Module.finrank K V at hrn; omega
  have hinf : K₂ ⊓ W = K₁ ⊓ W := by
    ext w; simp only [Submodule.mem_inf, K₁, K₂, W, LinearMap.mem_ker, T₁, T₂, LinearMap.sub_apply,
      LinearEquiv.coe_toLinearMap, LinearMap.id_apply, Subgroup.coe_mul, mul_apply_eq_comp,
      QuadraticMap.polarBilin_apply_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [coe_reflectionOrthogonal,
      reflection_apply_of_polar_eq_zero Q v h2] at h1, h2⟩, fun ⟨h1, h2⟩ ↦
      ⟨by rwa [coe_reflectionOrthogonal, reflection_apply_of_polar_eq_zero Q v h2], h2⟩⟩
  have hK₁_iff : K₁ ≤ W ↔ v ∈ LinearMap.range T₁ :=
    (mem_range_sub_id_iff_polarBilin_eq_zero hQ g v).symm
  have hK₂_iff : ¬ K₂ ≤ W ↔ v ∈ LinearMap.range T₁ := by
    refine ⟨fun hnot ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · obtain ⟨u, huK₂, huW⟩ : ∃ u ∈ K₂, u ∉ W := by by_contra h; push Not at h; exact hnot h
      set s : K := Q v * (Q.polarBilin v u)⁻¹
      have hρu' : reflection Q v (s • u) = s • u + v := by
        rw [reflection_apply_charTwo, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ huW,
          mul_one, invOf_mul_self, one_smul]
      have hgu' : (g : V ≃ₗ[K] V) (s • u + v) = s • u := by
        have h : T₂ (s • u) = 0 := K₂.smul_mem s huK₂
        simp only [T₂, ρ, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
          Subgroup.coe_mul, mul_apply_eq_comp, coe_reflectionOrthogonal, hρu', sub_eq_zero] at h
        exact h
      exact ⟨s • u + v, by
        change (g : V ≃ₗ[K] V) (s • u + v) - (s • u + v) = v
        rw [hgu', sub_vec_eq_add K, ← add_assoc, add_self_vec_eq_zero K, zero_add]⟩
    · have hgy : (g : V ≃ₗ[K] V) y = y + v := by
        have h : (g : V ≃ₗ[K] V) y + y = v := by rwa [← sub_vec_eq_add K]
        rw [← add_zero ((g : V ≃ₗ[K] V) y), ← add_self_vec_eq_zero K y, ← add_assoc, h, add_comm]
      have hQeq : Q y + Q v + Q.polarBilin y v = Q y :=
        map_add_polarBilin Q y v ▸ hgy ▸ map_app_of_mem_orthogonalGroup g.property y
      have hByv : Q.polarBilin v y = Q v := polarBilin_symm Q v y ▸ (eq_of_add_eq_zero_vec K
        (add_left_cancel ((by rwa [add_assoc] at hQeq : Q y + (Q v + Q.polarBilin y v) = Q y).trans
          (add_zero (Q y)).symm))).symm
      set u : V := y + v
      have hBvu : Q.polarBilin v u = Q v := by rw [map_add, hByv, isAlt_polarBilin Q v, add_zero]
      have huK₂ : u ∈ K₂ := by
        have hρu : reflection Q v u = y := by
          rw [reflection_apply_charTwo, hBvu, invOf_mul_self, one_smul]
          simp [u, add_assoc, add_self_vec_eq_zero K]
        change T₂ u = 0; simp [T₂, ρ, hρu, hgy]
      exact fun hle ↦ hQv_ne (by simpa [W, hBvu] using hle huK₂)
  have hrn1 : Module.finrank K (LinearMap.range T₁) + Module.finrank K K₁ = Module.finrank K V :=
    LinearMap.finrank_range_add_finrank_ker T₁
  have hrn2 : Module.finrank K (LinearMap.range T₂) + Module.finrank K K₂ = Module.finrank K V :=
    LinearMap.finrank_range_add_finrank_ker T₂
  rw [dicksonRank_def, dicksonRank_def]
  change (Module.finrank K (LinearMap.range T₂) : ZMod 2) =
    (Module.finrank K (LinearMap.range T₁) : ZMod 2) + 1
  by_cases hv : v ∈ LinearMap.range T₁
  · have h1 : Module.finrank K K₁ = Module.finrank K (↥(K₁ ⊓ W)) := by
      rw [inf_eq_left.mpr (hK₁_iff.mpr hv)]
    have h2 : Module.finrank K K₂ = Module.finrank K (↥(K₁ ⊓ W)) + 1 :=
      hinf ▸ finrank_eq_finrank_inf_add_one_of_not_le hW_codim (hK₂_iff.mpr hv)
    have hdiff : Module.finrank K (LinearMap.range T₁) =
        Module.finrank K (LinearMap.range T₂) + 1 := by omega
    rw [hdiff, Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
  · have h1 : Module.finrank K K₁ = Module.finrank K (↥(K₁ ⊓ W)) + 1 :=
      finrank_eq_finrank_inf_add_one_of_not_le hW_codim (mt hK₁_iff.mp hv)
    have h2 : Module.finrank K K₂ = Module.finrank K (↥(K₁ ⊓ W)) := by
      rw [← hinf, inf_eq_left.mpr (by by_contra h; exact hv (hK₂_iff.mp h))]
    have hdiff : Module.finrank K (LinearMap.range T₂) =
        Module.finrank K (LinearMap.range T₁) + 1 := by omega
    rw [hdiff, Nat.cast_add, Nat.cast_one]

/-- Every orthogonal transvection in characteristic `2` has `dicksonRank` equal to `1`. -/
@[simp]
theorem dicksonRank_reflectionOrthogonal [FiniteDimensional K V] [CharP K 2]
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) (v : V) [Invertible (Q v)] :
    dicksonRank Q (reflectionOrthogonal Q v) = 1 := by
  simpa using dicksonRank_mul_reflectionOrthogonal hQ 1 v

/-- Right-multiplying `g ∈ O(Q)` by a product of `l` transvections shifts `dicksonRank Q` by
`l.length` modulo `2`. -/
theorem dicksonRank_mul_list_prod_of_reflectionOrthogonal [FiniteDimensional K V] [CharP K 2]
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) (g : orthogonalGroup Q)
    (l : List (orthogonalGroup Q))
    (hl : ∀ r ∈ l, ∃ (v : V) (_ : Invertible (Q v)), reflectionOrthogonal Q v = r) :
    dicksonRank Q (g * l.prod) = dicksonRank Q g + (l.length : ZMod 2) := by
  induction l generalizing g with
  | nil => simp
  | cons r tl ih =>
    obtain ⟨v, _, rfl⟩ := hl r (List.mem_cons_self ..)
    rw [List.prod_cons, ← mul_assoc, ih _ (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)),
      dicksonRank_mul_reflectionOrthogonal hQ g v, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

end DicksonRank

section CharTwoCartanDieudonne

private lemma exists_mem_sdiff_of_card_lt {α : Type*} {s bad : Finset α} (h : bad.card < s.card) :
    ∃ t ∈ s, t ∉ bad := by
  classical
  obtain ⟨t, ht⟩ := Finset.card_pos.mp
    (lt_of_lt_of_le (Nat.sub_pos_of_lt h) (Finset.le_card_sdiff bad s))
  exact ⟨t, Finset.mem_sdiff.mp ht⟩

private abbrev IsReflList {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (l : List (orthogonalGroup Q)) : Prop :=
  ∀ r ∈ l, ∃ (v : V) (_ : Invertible (Q v)), reflectionOrthogonal Q v = r

private lemma reverse_prod_mul_prod_of_reflections {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} {l : List (orthogonalGroup Q)} (hl : IsReflList Q l) :
    l.reverse.prod * l.prod = 1 := by
  induction l with
  | nil => simp
  | cons r tl ih =>
    obtain ⟨v, _, rfl⟩ := hl r (List.mem_cons_self ..)
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons, mul_assoc,
      ← mul_assoc (reflectionOrthogonal Q v), reflectionOrthogonal_mul_self, one_mul]
    exact ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))

private lemma lift_reflections_orthogonal {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {P : Submodule K V}
    (lU : List (orthogonalGroup (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin P))))
    (hlU : IsReflList (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin P)) lU) :
    ∃ l : List (orthogonalGroup Q), IsReflList Q l ∧
      (∀ p ∈ P, (l.prod : V ≃ₗ[K] V) p = p) ∧
      (∀ u : LinearMap.BilinForm.orthogonal Q.polarBilin P,
        (l.prod : V ≃ₗ[K] V) u.val =
          ((lU.prod : (LinearMap.BilinForm.orthogonal Q.polarBilin P) ≃ₗ[K]
            (LinearMap.BilinForm.orthogonal Q.polarBilin P)) u : V)) := by
  induction lU with
  | nil => exact ⟨[], by simp, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  | cons r tl ih =>
    obtain ⟨w, hw, rfl⟩ := hlU r (List.mem_cons_self ..)
    obtain ⟨l, hl_mem, hl_P, hl_U⟩ := ih (fun s hs ↦ hlU s (List.mem_cons_of_mem _ hs))
    let _ : Invertible (Q w.val) := hw
    refine ⟨reflectionOrthogonal Q w.val :: l, fun s hs ↦ ?_, fun p hp ↦ ?_, fun u ↦ ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs; exacts [⟨w.val, inferInstance, rfl⟩, hl_mem s hs]
    · simp only [List.prod_cons, Subgroup.coe_mul, mul_apply_eq_comp, coe_reflectionOrthogonal,
        hl_P p hp]
      exact reflection_apply_of_polar_eq_zero Q w.val
        (by rw [← QuadraticMap.polarBilin_apply_apply, polarBilin_symm]; exact w.property p hp)
    · simp only [List.prod_cons, Subgroup.coe_mul, mul_apply_eq_comp, coe_reflectionOrthogonal,
        hl_U u]; rw [reflection_apply, reflection_apply]; rfl

variable {K : Type*} [Field K] [CharP K 2]

private lemma exists_polarBilin_eq_one_and_eq_zero {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) {a b : V}
    (hb : b ≠ 0) (hlin : ∀ c : K, a ≠ c • b) :
    ∃ w : V, Q.polarBilin w a = 1 ∧ Q.polarBilin w b = 0 := by
  have hex : ∃ w : V, Q.polarBilin w b = 0 ∧ Q.polarBilin w a ≠ 0 := by
    by_contra h; push Not at h
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, Q.polarBilin w₀ b ≠ 0 := by
      by_contra h0; push Not at h0; exact hb (hQ.2 b h0)
    set c : K := Q.polarBilin w₀ a * (Q.polarBilin w₀ b)⁻¹
    refine hlin c (eq_of_add_eq_zero_vec K (hQ.2 (a + c • b) fun w ↦ ?_))
    set d : K := Q.polarBilin w b * (Q.polarBilin w₀ b)⁻¹
    have hw'b : Q.polarBilin (w + d • w₀) b = 0 := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, d]
      rw [mul_assoc, inv_mul_cancel₀ hw₀, mul_one, CharTwo.add_self_eq_zero]
    have hw'a := h (w + d • w₀) hw'b
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hw'a ⊢
    rwa [show d * Q.polarBilin w₀ a = c * Q.polarBilin w b by simp only [d, c]; ring] at hw'a
  obtain ⟨w, hwb, hwa⟩ := hex
  exact ⟨(Q.polarBilin w a)⁻¹ • w, by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
    inv_mul_cancel₀ hwa], by simp [hwb]⟩

private lemma reflection_transports_charTwo {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {x y : V} (hQeq : Q y = Q x) [Invertible (Q (y + x))] :
    reflection Q (y + x) y = x := by
  have hB : Q.polarBilin (y + x) y = Q (y + x) := by
    have hadd := map_add_polarBilin Q y x
    rw [hQeq, CharTwo.add_self_eq_zero, zero_add] at hadd
    rw [map_add, LinearMap.add_apply, isAlt_polarBilin Q y, zero_add, polarBilin_symm, hadd]
  rw [reflection_apply_charTwo, hB, invOf_mul_self, one_smul, ← add_assoc,
    add_self_vec_eq_zero K, zero_add]

private lemma cartanDieudonne_stepA {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) (hK : ∃ s : Finset K, 4 ≤ s.card)
    (g : orthogonalGroup Q) {x : V} (hQx : Q x ≠ 0) :
    ∃ l : List (orthogonalGroup Q), IsReflList Q l ∧
      ((l.prod * g : orthogonalGroup Q) : V ≃ₗ[K] V) x = x := by
  classical
  by_cases hfix : (g : V ≃ₗ[K] V) x = x; · exact ⟨[], by simp, by simp [hfix]⟩
  have hQgx : Q ((g : V ≃ₗ[K] V) x) = Q x := map_app_of_mem_orthogonalGroup g.property x
  by_cases hQsum : Q ((g : V ≃ₗ[K] V) x + x) ≠ 0
  · let _ : Invertible (Q ((g : V ≃ₗ[K] V) x + x)) := invertibleOfNonzero hQsum
    exact ⟨[reflectionOrthogonal Q ((g : V ≃ₗ[K] V) x + x)],
      fun r hr ↦ ⟨_, inferInstance, (List.mem_singleton.mp hr).symm⟩,
      by simpa [mul_apply_eq_comp] using reflection_transports_charTwo hQgx⟩
  push Not at hQsum; set z : V := (g : V ≃ₗ[K] V) x + x
  have hBxz : Q.polarBilin x z = 0 := by
    have hadd := map_add_polarBilin Q ((g : V ≃ₗ[K] V) x) x
    rw [hQsum, hQgx, CharTwo.add_self_eq_zero, zero_add] at hadd
    rw [map_add, isAlt_polarBilin Q x, add_zero, polarBilin_symm, hadd.symm]
  obtain ⟨u₀, hu₀x, hu₀z⟩ := exists_polarBilin_eq_one_and_eq_zero hQ (a := x) (b := z)
    (fun hz ↦ hfix (eq_of_add_eq_zero_vec K hz))
    (fun c hc ↦ hQx (by rw [hc, QuadraticMap.map_smul, hQsum, smul_eq_mul, mul_zero]))
  obtain ⟨s, hs⟩ := hK
  have ht : ∃ t : K, Q (u₀ + t • x) ≠ 0 := by
    by_cases h0 : ∃ t₁ ∈ s, Q (u₀ + t₁ • x) = 0
    · obtain ⟨t₁, _, ht₁⟩ := h0
      obtain ⟨t, _, ht_not⟩ := exists_mem_sdiff_of_card_lt (s := s) (bad := {t₁, t₁ + (Q x)⁻¹})
        (lt_of_le_of_lt Finset.card_le_two (by omega))
      refine ⟨t, fun hQt ↦ ht_not ?_⟩
      have hval (r : K) : Q (u₀ + r • x) = Q u₀ + r ^ 2 * Q x + r := by
        rw [map_add_polarBilin Q, QuadraticMap.map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          hu₀x, mul_one]; ring
      have hdiff : (t + t₁) * ((t + t₁) * Q x + 1) = 0 := by
        have hsum : Q (u₀ + t • x) + Q (u₀ + t₁ • x) = 0 := by rw [hQt, ht₁, add_zero]
        rw [hval t, hval t₁] at hsum
        rw [show (t + t₁) * ((t + t₁) * Q x + 1) = (Q u₀ + Q u₀) + (t ^ 2 + t₁ ^ 2) * Q x + (t + t₁)
          by rw [CharTwo.add_self_eq_zero, zero_add, ← add_sq_charTwo]; ring, ← hsum]; ring
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · simp [eq_of_add_eq_zero_vec K h1]
      · have htt₁ : t + t₁ = (Q x)⁻¹ := by
          rw [← mul_one (t + t₁), ← mul_inv_cancel₀ hQx, ← mul_assoc,
            eq_of_add_eq_zero_vec K h2, one_mul]
        simp [show t = t₁ + (Q x)⁻¹ by
          rw [← add_zero t, ← CharTwo.add_self_eq_zero t₁, ← add_assoc, htt₁, add_comm]]
    · push Not at h0; obtain ⟨t, hts⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      exact ⟨t, h0 t hts⟩
  obtain ⟨t, hQu⟩ := ht; set u : V := u₀ + t • x
  let _ : Invertible (Q u) := invertibleOfNonzero hQu
  have hBux : Q.polarBilin u x = 1 := by simp [u, hu₀x, isAlt_polarBilin Q x]
  have hBuz : Q.polarBilin u z = 0 := by simp [u, hu₀z, hBxz]
  have hρugx : reflection Q u ((g : V ≃ₗ[K] V) x) = (g : V ≃ₗ[K] V) x + ⅟(Q u) • u := by
    have hBugx : Q.polarBilin u ((g : V ≃ₗ[K] V) x) = 1 := by
      rw [show (g : V ≃ₗ[K] V) x = z + x by simp [z, add_assoc, add_self_vec_eq_zero K],
        map_add, hBuz, hBux, zero_add]
    rw [reflection_apply_charTwo, hBugx, mul_one]
  set v : V := reflection Q u ((g : V ≃ₗ[K] V) x) + x
  have hQv : Q v = ⅟(Q u) := by
    rw [show v = z + ⅟(Q u) • u by simp only [v, hρugx, z]; abel, map_add_polarBilin Q, hQsum,
      zero_add, QuadraticMap.map_smul, map_smul, smul_eq_mul, smul_eq_mul, polarBilin_symm, hBuz,
      mul_zero, add_zero, mul_assoc, invOf_mul_self, mul_one]
  let _ : Invertible (Q v) := invertibleOfNonzero (hQv ▸ (isUnit_of_invertible (⅟(Q u))).ne_zero)
  refine ⟨[reflectionOrthogonal Q v, reflectionOrthogonal Q u], fun r hr ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl; exacts [⟨v, inferInstance, rfl⟩, ⟨u, inferInstance, rfl⟩]
  · simpa [mul_apply_eq_comp] using reflection_transports_charTwo
      (by rw [map_app_of_mem_orthogonalGroup (reflection_mem_orthogonalGroup Q u), hQgx])

private lemma cartanDieudonne_stepB {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) (hK : ∃ s : Finset K, 4 ≤ s.card)
    (h : orthogonalGroup Q) {x y : V} (hQx : Q x ≠ 0) (hBxy : Q.polarBilin x y = 1)
    (hhx : (h : V ≃ₗ[K] V) x = x) :
    ∃ l : List (orthogonalGroup Q), IsReflList Q l ∧
      ((l.prod * h : orthogonalGroup Q) : V ≃ₗ[K] V) x = x ∧
      ((l.prod * h : orthogonalGroup Q) : V ≃ₗ[K] V) y = y := by
  classical
  set z : V := (h : V ≃ₗ[K] V) y + y
  have hQhy : Q ((h : V ≃ₗ[K] V) y) = Q y := map_app_of_mem_orthogonalGroup h.property y
  have hBxhy : Q.polarBilin x ((h : V ≃ₗ[K] V) y) = 1 := by
    rw [← hhx, QuadraticMap.polarBilin_apply_apply, polar_apply_of_mem_orthogonalGroup h.property]
    exact hBxy
  have hBxz : Q.polarBilin x z = 0 := by rw [map_add, hBxhy, hBxy, CharTwo.add_self_eq_zero]
  by_cases hz0 : z = 0
  · exact ⟨[], by simp, by simp [hhx], by simp [eq_of_add_eq_zero_vec K hz0]⟩
  by_cases hQz : Q z ≠ 0
  · let _ : Invertible (Q z) := invertibleOfNonzero hQz
    refine ⟨[reflectionOrthogonal Q z],
      fun r hr ↦ ⟨z, inferInstance, (List.mem_singleton.mp hr).symm⟩, ?_,
      by simpa [mul_apply_eq_comp] using reflection_transports_charTwo hQhy⟩
    simpa [mul_apply_eq_comp, hhx] using reflection_apply_of_polar_eq_zero Q z
      (by rw [← QuadraticMap.polarBilin_apply_apply, polarBilin_symm]; exact hBxz)
  push Not at hQz
  obtain ⟨w, hwz, hwx⟩ := exists_polarBilin_eq_one_and_eq_zero hQ (a := z) (b := x)
    (fun hx ↦ hQx (by rw [hx, map_zero])) fun c hc ↦ hz0 <| by
      have h0 : c * c * Q x = 0 := by
        have := congrArg Q hc; rw [hQz, QuadraticMap.map_smul, smul_eq_mul] at this; exact this.symm
      rw [hc, (mul_eq_zero.mp h0).elim (fun hcc ↦ (mul_eq_zero.mp hcc).elim id id)
        (fun hqx ↦ absurd hqx hQx), zero_smul]
  obtain ⟨s, hs⟩ := hK; set α : K := Q.polarBilin w ((h : V ≃ₗ[K] V) y)
  have ht : ∃ t : K, Q (w + t • x) ≠ 0 ∧ t ≠ α ∧ t ≠ α + 1 := by
    by_cases hq0 : ∃ t₀ ∈ s, Q (w + t₀ • x) = 0
    · obtain ⟨t₀, _, ht₀⟩ := hq0
      obtain ⟨t, _, ht_not⟩ := exists_mem_sdiff_of_card_lt (s := s) (bad := {t₀, α, α + 1})
        (lt_of_le_of_lt Finset.card_le_three (by omega))
      refine ⟨t, fun hQt ↦ ht_not ?_, fun h ↦ ht_not (by simp [h]), fun h ↦ ht_not (by simp [h])⟩
      have hval (r : K) : Q (w + r • x) = Q w + r ^ 2 * Q x := by
        rw [map_add_polarBilin Q, QuadraticMap.map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          hwx, mul_zero, add_zero]; ring
      have hsum : (t + t₀) ^ 2 * Q x = 0 := by
        have h0 : Q (w + t • x) + Q (w + t₀ • x) = 0 := by rw [hQt, ht₀, add_zero]
        rw [hval t, hval t₀] at h0
        rw [show (t + t₀) ^ 2 * Q x = (Q w + Q w) + (t ^ 2 + t₀ ^ 2) * Q x by
          rw [add_sq_charTwo, CharTwo.add_self_eq_zero, zero_add], ← h0]; ring
      simp [eq_of_add_eq_zero_vec K ((mul_eq_zero.mp hsum).elim
        (fun hsq ↦ (mul_eq_zero.mp (by rwa [_root_.sq] at hsq)).elim id id)
        (fun hqx ↦ absurd hqx hQx))]
    · push Not at hq0
      obtain ⟨t, hts, ht_not⟩ := exists_mem_sdiff_of_card_lt (s := s) (bad := {α, α + 1})
        (lt_of_le_of_lt Finset.card_le_two (by omega))
      exact ⟨t, hq0 t hts, fun h ↦ ht_not (by simp [h]), fun h ↦ ht_not (by simp [h])⟩
  obtain ⟨t, hQu, htα, htα1⟩ := ht; set u : V := w + t • x
  let _ : Invertible (Q u) := invertibleOfNonzero hQu
  have hBux : Q.polarBilin u x = 0 := by simp [u, hwx, isAlt_polarBilin Q x]
  have hBuz : Q.polarBilin u z = 1 := by simp [u, hwz, hBxz]
  set c : K := ⅟(Q u) * (α + t)
  have hρuhy : reflection Q u ((h : V ≃ₗ[K] V) y) = (h : V ≃ₗ[K] V) y + c • u := by
    rw [reflection_apply_charTwo, show Q.polarBilin u ((h : V ≃ₗ[K] V) y) = α + t by
      simp [u, α, hBxhy]]
  set z' : V := reflection Q u ((h : V ≃ₗ[K] V) y) + y
  have hz'_eq : z' = z + c • u := by simp only [z', hρuhy, z]; abel
  have hQz' : Q z' = ⅟(Q u) * (α + t) * (α + t + 1) := by
    rw [hz'_eq, map_add_polarBilin Q, hQz, zero_add, QuadraticMap.map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, polarBilin_symm, hBuz, mul_one]
    have hinv : ⅟(Q u) * Q u = 1 := invOf_mul_self _
    have h1 : c * c * Q u + c = ⅟(Q u) * (α + t) * (α + t) * (⅟(Q u) * Q u) + ⅟(Q u) * (α + t) := by
      simp only [c]; ring
    rw [h1, hinv]; ring
  let _ : Invertible (Q z') := invertibleOfNonzero <| by
    rw [hQz']; exact mul_ne_zero (mul_ne_zero (isUnit_of_invertible (⅟(Q u))).ne_zero
      (fun h0 ↦ htα (eq_of_add_eq_zero_vec K h0).symm))
      (fun h0 ↦ htα1 (eq_of_add_eq_zero_vec K (by rw [← h0]; ring)))
  have hρux : reflection Q u x = x := reflection_apply_of_polar_eq_zero Q u
    (by rw [← QuadraticMap.polarBilin_apply_apply]; exact hBux)
  have hρz'x : reflection Q z' x = x := reflection_apply_of_polar_eq_zero Q z' <| by
    rw [← QuadraticMap.polarBilin_apply_apply, hz'_eq, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, polarBilin_symm, hBxz, hBux, mul_zero, add_zero]
  refine ⟨[reflectionOrthogonal Q z', reflectionOrthogonal Q u], fun r hr ↦ ?_,
    by simp [mul_apply_eq_comp, hhx, hρux, hρz'x], ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl; exacts [⟨z', inferInstance, rfl⟩, ⟨u, inferInstance, rfl⟩]
  · simpa [mul_apply_eq_comp] using reflection_transports_charTwo
      (by rw [map_app_of_mem_orthogonalGroup (reflection_mem_orthogonalGroup Q u), hQhy])

private lemma cartanDieudonne_charTwo_aux (n : ℕ) :
    ∀ {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
      (_hQ : Q.polarBilin.Nondegenerate) (_hK : ∃ s : Finset K, 4 ≤ s.card)
      (_hn : Module.finrank K V = n) (g : orthogonalGroup Q),
      ∃ l : List (orthogonalGroup Q), IsReflList Q l ∧ l.prod = g := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ Q hQ hK hn g
    by_cases hn0 : n = 0
    · have : Subsingleton V := Module.finrank_zero_iff.mp (hn.trans hn0)
      exact ⟨[], by simp, Subtype.ext (LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _)⟩
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (hn ▸ Nat.pos_of_ne_zero hn0)
    obtain ⟨x, hQx⟩ := exists_anisotropic_of_polarBilin_nondegenerate hQ
    obtain ⟨l₁, hl₁, hfix₁⟩ := cartanDieudonne_stepA hQ hK g hQx
    set h := l₁.prod * g
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : V, Q.polarBilin x y₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hQx (by rw [hQ.1 x h0, map_zero])
    set y : V := (Q.polarBilin x y₀)⁻¹ • y₀
    have hBxy : Q.polarBilin x y = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy₀]
    obtain ⟨l₂, hl₂, hfix₂x, hfix₂y⟩ := cartanDieudonne_stepB hQ hK h hQx hBxy hfix₁
    set h' := l₂.prod * h; set P := Submodule.span K ({x, y} : Set V)
    set U := LinearMap.BilinForm.orthogonal Q.polarBilin P
    have hByx : Q.polarBilin y x = 1 := polarBilin_symm Q y x ▸ hBxy
    have hB_alt := isAlt_polarBilin Q
    have hU_nd : (Q.restrict U).polarBilin.Nondegenerate := by
      rw [show (Q.restrict U).polarBilin = LinearMap.BilinForm.restrict Q.polarBilin U from
        LinearMap.BilinForm.ext fun _ _ ↦ rfl]
      exact LinearMap.BilinForm.IsAlt.restrict_nondegenerate_orthogonal_span_pair hB_alt hByx hQ
    have hU_dim : Module.finrank K U + 2 = n :=
      hn ▸ LinearMap.BilinForm.IsAlt.finrank_orthogonal_span_pair_add_two hB_alt
        (hBxy ▸ one_ne_zero)
    have hP_fix : ∀ p ∈ P, (h' : V ≃ₗ[K] V) p = p := fun p hp ↦
      Submodule.span_induction (fun v hv ↦ by rcases hv with rfl | rfl <;> assumption)
        (map_zero _) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb])
        (fun _ _ _ ha ↦ by rw [map_smul, ha]) hp
    have hU_inv : U.map (h' : V ≃ₗ[K] V).toLinearMap = U := by
      ext v; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
      refine ⟨fun ⟨u, hu, hvu⟩ p hp ↦ hvu ▸ ?_, fun hv ↦ ⟨(h' : V ≃ₗ[K] V).symm v, fun p hp ↦ ?_,
        (h' : V ≃ₗ[K] V).apply_symm_apply v⟩⟩
      · have h1 := polar_apply_of_mem_orthogonalGroup h'.property p u
        rw [hP_fix p hp] at h1; exact h1.trans (hu p hp)
      · have h1 := polar_apply_of_mem_orthogonalGroup h'.property p ((h' : V ≃ₗ[K] V).symm v)
        rw [hP_fix p hp, (h' : V ≃ₗ[K] V).apply_symm_apply v] at h1; exact h1.symm.trans (hv p hp)
    obtain ⟨lU, hlU_mem, hlU_prod⟩ := ih (Module.finrank K U) (by omega) hU_nd hK rfl
      (orthogonalGroup.restrict h' hU_inv)
    obtain ⟨l₃, hl₃_mem, hl₃_P, hl₃_U⟩ := lift_reflections_orthogonal lU hlU_mem
    have hl₃_eq : l₃.prod = h' := by
      apply Subtype.ext; apply LinearEquiv.ext; intro v
      set vP : V := Q.polarBilin v y • x + Q.polarBilin v x • y
      have hvP : vP ∈ P := Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
        (by simp))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hx_orth : Q.polarBilin x (v + vP) = 0 := by
        simp only [vP, map_add, map_smul, smul_eq_mul, isAlt_polarBilin Q x, mul_zero, zero_add,
          hBxy, mul_one, polarBilin_symm Q x v, CharTwo.add_self_eq_zero]
      have hy_orth : Q.polarBilin y (v + vP) = 0 := by
        simp only [vP, map_add, map_smul, smul_eq_mul, hByx, mul_one, isAlt_polarBilin Q y,
          mul_zero, add_zero, polarBilin_symm Q y v, CharTwo.add_self_eq_zero]
      have hvU : v + vP ∈ U := fun p hp ↦ by
        let f : V →ₗ[K] K := (Q.polarBilin.flip) (v + vP)
        exact Submodule.span_induction (p := fun q _ ↦ f q = 0)
          (fun q hq ↦ by rcases hq with rfl | rfl; exacts [hx_orth, hy_orth])
          (map_zero f) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
          (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hp
      have hdecomp : v = vP + (v + vP) := by
        rw [add_comm v vP, ← add_assoc, add_self_vec_eq_zero K, zero_add]
      have hU_eq : (l₃.prod : V ≃ₗ[K] V) (v + vP) = (h' : V ≃ₗ[K] V) (v + vP) := by
        have h1 := hl₃_U ⟨v + vP, hvU⟩; rw [hlU_prod] at h1; simpa using h1
      rw [hdecomp, map_add (l₃.prod : V ≃ₗ[K] V), map_add (h' : V ≃ₗ[K] V),
        hl₃_P vP hvP, hP_fix vP hvP, hU_eq]
    refine ⟨l₁.reverse ++ l₂.reverse ++ l₃, fun r hr ↦ ?_, ?_⟩
    · simp only [List.mem_append, List.mem_reverse] at hr
      rcases hr with (hr | hr) | hr; exacts [hl₁ r hr, hl₂ r hr, hl₃_mem r hr]
    · rw [List.prod_append, List.prod_append, hl₃_eq, show l₁.reverse.prod * l₂.reverse.prod *
        (l₂.prod * (l₁.prod * g)) = l₁.reverse.prod * ((l₂.reverse.prod * l₂.prod) *
        (l₁.prod * g)) by group, reverse_prod_mul_prod_of_reflections hl₂, one_mul, ← mul_assoc,
        reverse_prod_mul_prod_of_reflections hl₁, one_mul]

/-- **Characteristic-two Cartan--Dieudonné theorem**: over any char-`2` field `K` with `|K| ≥ 4`,
every `g ∈ O(Q)` on a finite-dimensional nondegenerate quadratic space is a product of orthogonal
transvections `reflectionOrthogonal Q v`. -/
theorem exists_reflectionOrthogonal_list_prod_eq_of_charTwo {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (hK : ∃ s : Finset K, 4 ≤ s.card) (g : orthogonalGroup Q) :
    ∃ l : List (orthogonalGroup Q),
      (∀ r ∈ l, ∃ (v : V) (_ : Invertible (Q v)), reflectionOrthogonal Q v = r) ∧ l.prod = g :=
  cartanDieudonne_charTwo_aux (Module.finrank K V) hQ hK rfl g

/-- Over any infinite char-`2` field `K`, every `g ∈ O(Q)` is a product of orthogonal
transvections. -/
theorem exists_reflectionOrthogonal_list_prod_eq_of_infinite [Infinite K] {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (g : orthogonalGroup Q) :
    ∃ l : List (orthogonalGroup Q),
      (∀ r ∈ l, ∃ (v : V) (_ : Invertible (Q v)), reflectionOrthogonal Q v = r) ∧ l.prod = g :=
  let ⟨s, hs⟩ := Infinite.exists_subset_card_eq K 4
  exists_reflectionOrthogonal_list_prod_eq_of_charTwo hQ ⟨s, hs.ge⟩ g

end CharTwoCartanDieudonne

section BaseChange

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

/-- The polar bilinear form of `QuadraticForm.charFreeBaseChange A Q` equals
`LinearMap.BilinForm.baseChange A Q.polarBilin`. -/
theorem polarBilin_charFreeBaseChange_eq (Q : QuadraticForm R M) :
    (QuadraticForm.charFreeBaseChange A Q).polarBilin =
      LinearMap.BilinForm.baseChange A Q.polarBilin := by
  ext x y; simp [LinearMap.BilinForm.baseChange_tmul]

/-- Base change of an orthogonal automorphism `g ∈ O(Q)` lies in `O(Q_A)`. -/
theorem mem_orthogonalGroup_charFreeBaseChange (Q : QuadraticForm R M) (g : orthogonalGroup Q) :
    LinearEquiv.baseChange R A M M (g : M ≃ₗ[R] M) ∈
      orthogonalGroup (QuadraticForm.charFreeBaseChange A Q) := by
  refine mem_orthogonalGroup_iff.mpr fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul a x => simp [QuadraticForm.charFreeBaseChange_tmul, map_app_of_mem_orthogonalGroup
      g.property]
  | add x y hx hy =>
    simp only [map_add, map_add_polarBilin, hx, hy, QuadraticMap.polarBilin_apply_apply]
    congr 1; clear hx hy
    induction x using TensorProduct.inductionOn with
    | tmul a m =>
      induction y using TensorProduct.inductionOn with
      | tmul b n =>
        simp [QuadraticForm.polar_charFreeBaseChange_tmul, polar_apply_of_mem_orthogonalGroup
            g.property]
      | add _ _ hy₁ hy₂ =>
        rw [map_add, QuadraticMap.polar_add_right, QuadraticMap.polar_add_right, hy₁, hy₂]
    | add _ _ hx₁ hx₂ =>
      rw [map_add, QuadraticMap.polar_add_left, QuadraticMap.polar_add_left, hx₁, hx₂]

variable (A) in
/-- Scalar extension homomorphism `O(Q) →* O(Q_A)` associated to `QuadraticForm.charFreeBaseChange`,
valid in arbitrary characteristic. -/
noncomputable def orthogonalGroupBaseChange (Q : QuadraticForm R M) :
    orthogonalGroup Q →* orthogonalGroup (QuadraticForm.charFreeBaseChange A Q) where
  toFun g := ⟨LinearEquiv.baseChange R A M M (g : M ≃ₗ[R] M),
    mem_orthogonalGroup_charFreeBaseChange Q g⟩
  map_one' := Subtype.ext (LinearEquiv.baseChange_one R A M)
  map_mul' g h := Subtype.ext (LinearEquiv.baseChange_mul R A M (g : M ≃ₗ[R] M) (h : M ≃ₗ[R] M))

/-- Definitional formula for the underlying linear equivalence of `orthogonalGroupBaseChange`. -/
@[simp, grind =]
theorem coe_orthogonalGroupBaseChange (Q : QuadraticForm R M) (g : orthogonalGroup Q) :
    (orthogonalGroupBaseChange A Q g : (A ⊗[R] M) ≃ₗ[A] (A ⊗[R] M)) =
      LinearEquiv.baseChange R A M M (g : M ≃ₗ[R] M) := rfl

end BaseChange

section BaseChangeField

variable {K L V : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]

/-- Scalar extension along a field extension `K → L` preserves polar nondegeneracy. -/
theorem polarBilin_charFreeBaseChange_nondegenerate {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) :
    (QuadraticForm.charFreeBaseChange L Q).polarBilin.Nondegenerate := by
  rw [polarBilin_charFreeBaseChange_eq]
  exact LinearMap.BilinForm.Nondegenerate.baseChange L hQ

/-- Scalar extension along any field extension `K → L` preserves `dicksonRank`. -/
@[simp]
theorem dicksonRank_orthogonalGroupBaseChange (Q : QuadraticForm K V)
    (g : orthogonalGroup Q) :
    dicksonRank (QuadraticForm.charFreeBaseChange L Q) (orthogonalGroupBaseChange L Q g) =
      dicksonRank Q g := by
  rw [dicksonRank_def, dicksonRank_def]; congr 1
  set T : V →ₗ[K] V := (g : V ≃ₗ[K] V).toLinearMap - LinearMap.id
  have hT_eq : ((orthogonalGroupBaseChange L Q g : (L ⊗[K] V) ≃ₗ[L] (L ⊗[K] V)).toLinearMap -
      LinearMap.id) = T.baseChange L := by
    apply LinearMap.restrictScalars_injective K; apply TensorProduct.ext'; intro a x; simp [T]
  rw [hT_eq, LinearMap.range_baseChange]
  set W : Submodule K V := LinearMap.range T
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := L) W.subtype
    Subtype.val_injective
  have heq : Module.finrank L (L ⊗[K] W) = Module.finrank L (W.baseChange L) :=
    (LinearEquiv.ofInjective (W.subtype.baseChange L) hinj).finrank_eq
  rw [← heq, Module.finrank_baseChange]

end BaseChangeField

section DicksonInvariant

private lemma infinite_ratFunc (K : Type*) [Field K] : Infinite (RatFunc K) :=
  Infinite.of_injective (algebraMap (Polynomial K) (RatFunc K)) (RatFunc.algebraMap_injective K)

variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Multiplicativity of the Dickson rank**: over *every* field `K` of characteristic `2`
(including `𝔽₂`), `dicksonRank Q (g * h) = dicksonRank Q g + dicksonRank Q h`. -/
theorem dicksonRank_mul {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    (g h : orthogonalGroup Q) : dicksonRank Q (g * h) = dicksonRank Q g + dicksonRank Q h := by
  have : Infinite (RatFunc K) := infinite_ratFunc K
  set Q' := QuadraticForm.charFreeBaseChange (RatFunc K) Q
  set g' := orthogonalGroupBaseChange (RatFunc K) Q g
  set h' := orthogonalGroupBaseChange (RatFunc K) Q h
  have hQ' := polarBilin_charFreeBaseChange_nondegenerate (L := RatFunc K) hQ
  obtain ⟨l, hl, hprod⟩ := exists_reflectionOrthogonal_list_prod_eq_of_infinite hQ' h'
  have h1 : dicksonRank Q' h' = (l.length : ZMod 2) := by
    simpa [hprod] using dicksonRank_mul_list_prod_of_reflectionOrthogonal hQ' 1 l hl
  have h2 : dicksonRank Q' (g' * h') = dicksonRank Q' g' + (l.length : ZMod 2) := by
    simpa [hprod] using dicksonRank_mul_list_prod_of_reflectionOrthogonal hQ' g' l hl
  rw [← dicksonRank_orthogonalGroupBaseChange (L := RatFunc K) Q (g * h), map_mul]
  change dicksonRank Q' (g' * h') = dicksonRank Q g + dicksonRank Q h
  rw [h2, ← h1, dicksonRank_orthogonalGroupBaseChange, dicksonRank_orthogonalGroupBaseChange]

/-- **The Dickson invariant homomorphism** `O(Q) →* Multiplicative (ZMod 2)`. -/
noncomputable def dicksonInvariant (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate) :
    orthogonalGroup Q →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (dicksonRank Q g)
  map_one' := by simp
  map_mul' g h := by simp [dicksonRank_mul hQ]

/-- Definitional formula for `QuadraticForm.dicksonInvariant`. -/
theorem dicksonInvariant_apply (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate)
    (g : orthogonalGroup Q) :
    dicksonInvariant Q hQ g = Multiplicative.ofAdd (dicksonRank Q g) := rfl

/-- Applying `Multiplicative.toAdd` to `dicksonInvariant Q hQ g` recovers `dicksonRank Q g`. -/
@[simp, grind =]
theorem toAdd_dicksonInvariant_apply (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate)
    (g : orthogonalGroup Q) : Multiplicative.toAdd (dicksonInvariant Q hQ g) = dicksonRank Q g :=
  rfl

/-- Every orthogonal transvection `reflectionOrthogonal Q v` has Dickson invariant `ofAdd 1`. -/
@[simp]
theorem dicksonInvariant_reflectionOrthogonal {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (v : V) [Invertible (Q v)] :
    dicksonInvariant Q hQ (reflectionOrthogonal Q v) = Multiplicative.ofAdd 1 := by
  rw [dicksonInvariant_apply, dicksonRank_reflectionOrthogonal hQ]

/-- On any nontrivial space with nondegenerate polar form, `dicksonInvariant Q hQ` is surjective. -/
theorem dicksonInvariant_surjective [Nontrivial V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) : Function.Surjective (dicksonInvariant Q hQ) := by
  obtain ⟨v, hQv⟩ := exists_anisotropic_of_polarBilin_nondegenerate hQ
  let _ : Invertible (Q v) := invertibleOfNonzero hQv
  intro y
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by
    fin_cases a; exacts [Or.inl rfl, Or.inr rfl]
  rcases hcases (Multiplicative.toAdd y) with h0 | h1
  · exact ⟨1, Multiplicative.toAdd.injective (by simp [h0])⟩
  · exact ⟨reflectionOrthogonal Q v, Multiplicative.toAdd.injective (by simp [h1])⟩

/-- Conjugation by an isometric equivalence preserves the Dickson invariant. -/
theorem dicksonInvariant_congr {V' : Type*} [AddCommGroup V'] [Module K V']
    [FiniteDimensional K V'] {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K V'}
    (hQ₁ : Q₁.polarBilin.Nondegenerate) (hQ₂ : Q₂.polarBilin.Nondegenerate)
    (e : Q₁.IsometryEquiv Q₂) (g : orthogonalGroup Q₁) :
    dicksonInvariant Q₂ hQ₂ (e.orthogonalGroupCongr g) = dicksonInvariant Q₁ hQ₁ g := by
  rw [dicksonInvariant_apply, dicksonInvariant_apply, dicksonRank_orthogonalGroupCongr]

/-- **The Dickson kernel subgroup** `ker(dicksonInvariant Q hQ) ≤ O(Q)`. -/
noncomputable def dicksonKer (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate) :
    Subgroup (orthogonalGroup Q) := (dicksonInvariant Q hQ).ker

/-- Definitional formula for `QuadraticForm.dicksonKer`. -/
theorem dicksonKer_def (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate) :
    dicksonKer Q hQ = (dicksonInvariant Q hQ).ker := rfl

/-- The Dickson kernel viewed as a subgroup of `V ≃ₗ[K] V`. -/
noncomputable def dicksonKerSubgroup (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate) :
    Subgroup (V ≃ₗ[K] V) := (dicksonKer Q hQ).map (orthogonalGroup Q).subtype

/-- Definitional formula for `QuadraticForm.dicksonKerSubgroup`. -/
theorem dicksonKerSubgroup_def (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate) :
    dicksonKerSubgroup Q hQ = (dicksonKer Q hQ).map (orthogonalGroup Q).subtype := rfl

/-- `dicksonKer Q hQ` is a normal subgroup of `O(Q)`. -/
instance dicksonKer_normal (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate) :
    (dicksonKer Q hQ).Normal := MonoidHom.normal_ker (dicksonInvariant Q hQ)

/-- Membership in `dicksonKer Q hQ` is equivalent to vanishing of `dicksonRank Q`. -/
theorem mem_dicksonKer_iff_dicksonRank {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    (g : orthogonalGroup Q) : g ∈ dicksonKer Q hQ ↔ dicksonRank Q g = 0 :=
  ⟨fun h ↦ Multiplicative.ofAdd.injective h, fun h ↦ by
    change dicksonInvariant Q hQ g = 1; rw [dicksonInvariant_apply, h]; rfl⟩

/-- Membership in `dicksonKer Q hQ` is equivalent to evenness of the residual dimension. -/
@[simp, grind =]
theorem mem_dicksonKer_iff {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    (g : orthogonalGroup Q) :
    g ∈ dicksonKer Q hQ ↔
      Even (Module.finrank K (LinearMap.range ((g : V ≃ₗ[K] V).toLinearMap - LinearMap.id))) := by
  rw [mem_dicksonKer_iff_dicksonRank, dicksonRank_def, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- Membership in `dicksonKerSubgroup Q hQ` inside `V ≃ₗ[K] V`. -/
@[simp, grind =]
theorem mem_dicksonKerSubgroup_iff {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    (f : V ≃ₗ[K] V) :
    f ∈ dicksonKerSubgroup Q hQ ↔
      f ∈ orthogonalGroup Q ∧
        Even (Module.finrank K (LinearMap.range (f.toLinearMap - LinearMap.id))) := by
  rw [dicksonKerSubgroup_def, Subgroup.mem_map]
  exact ⟨fun ⟨g, hg, hfg⟩ ↦ hfg ▸ ⟨g.property, (mem_dicksonKer_iff hQ g).mp hg⟩,
    fun ⟨hf, hev⟩ ↦ ⟨⟨f, hf⟩, (mem_dicksonKer_iff hQ ⟨f, hf⟩).mpr hev, rfl⟩⟩

/-- `dicksonKerSubgroup Q hQ` is contained in `orthogonalGroup Q`. -/
theorem dicksonKerSubgroup_le_orthogonalGroup (Q : QuadraticForm K V)
    (hQ : Q.polarBilin.Nondegenerate) : dicksonKerSubgroup Q hQ ≤ orthogonalGroup Q :=
  fun _ hf ↦ ((mem_dicksonKerSubgroup_iff hQ _).mp hf).1

/-- Every orthogonal transvection lies outside `dicksonKer Q hQ`. -/
theorem reflectionOrthogonal_notMem_dicksonKer {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (v : V) [Invertible (Q v)] :
    reflectionOrthogonal Q v ∉ dicksonKer Q hQ := by
  rw [mem_dicksonKer_iff_dicksonRank, dicksonRank_reflectionOrthogonal hQ]; exact one_ne_zero

/-- The Dickson kernel `dicksonKer Q hQ` has index `2` in `O(Q)` whenever `V` is nontrivial. -/
theorem index_dicksonKer [Nontrivial V] {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) :
    (dicksonKer Q hQ).index = 2 := by
  rw [dicksonKer_def, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (dicksonInvariant_surjective hQ),
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_eq_fintype_card, ZMod.card]

/-- The commutator subgroup of `O(Q)` is contained in `dicksonKer Q hQ`. -/
theorem commutator_le_dicksonKer {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) :
    commutator (orthogonalGroup Q) ≤ dicksonKer Q hQ := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨g, h, rfl⟩; simp [dicksonKer_def, commutatorElement_def]

end DicksonInvariant

section Witnesses

private lemma fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] fact_prime_two

/-- The four-dimensional hyperbolic quadratic form `Q(x) = x 0 * x 1 + x 2 * x 3` over `ZMod 2`. -/
def charTwoHyperbolicFormFour : QuadraticForm (ZMod 2) (Fin 4 → ZMod 2) :=
  QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 4) (1 : Fin 4) +
    QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (2 : Fin 4) (3 : Fin 4)

/-- Definitional formula for `QuadraticForm.charTwoHyperbolicFormFour`. -/
theorem charTwoHyperbolicFormFour_def : charTwoHyperbolicFormFour =
    QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 4) (1 : Fin 4) +
      QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (2 : Fin 4) (3 : Fin 4) := rfl

/-- Evaluating `charTwoHyperbolicFormFour` on `x` yields `x 0 * x 1 + x 2 * x 3`. -/
@[simp, grind =]
theorem charTwoHyperbolicFormFour_apply (x : Fin 4 → ZMod 2) :
    charTwoHyperbolicFormFour x = x 0 * x 1 + x 2 * x 3 := rfl

/-- The polar bilinear form of `QuadraticMap.charTwoHyperbolicForm` is nondegenerate. -/
theorem polarBilin_charTwoHyperbolicForm_nondegenerate :
    QuadraticMap.charTwoHyperbolicForm.polarBilin.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (QuadraticMap.isSymm_polarBilin QuadraticMap.charTwoHyperbolicForm).isRefl).mpr fun x hx ↦ ?_
  have h0 := hx ![0, 1]; have h1 := hx ![1, 0]
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
    QuadraticMap.charTwoHyperbolicForm_apply, Pi.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  ext i; fin_cases i
  · simpa [mul_add, add_mul] using h0
  · simpa [mul_add, add_mul] using h1

/-- Canonical `Invertible` instance for `charTwoHyperbolicForm ![1, 1] = 1`. -/
instance instInvertibleCharTwoHyperbolicFormOnes :
    Invertible (QuadraticMap.charTwoHyperbolicForm ![1, 1]) := ⟨1, by simp, by simp⟩

/-- On `Fin 2 → ZMod 2` with `charTwoHyperbolicForm`, `reflection _ ![1, 1]` swaps coordinates. -/
theorem reflection_charTwoHyperbolicForm_ones_apply (x : Fin 2 → ZMod 2) :
    reflection QuadraticMap.charTwoHyperbolicForm ![1, 1] x = ![x 1, x 0] := by
  rw [reflection_apply_charTwo, show ⅟(QuadraticMap.charTwoHyperbolicForm ![1, 1]) = 1 from rfl,
    one_mul, show QuadraticMap.charTwoHyperbolicForm.polarBilin ![1, 1] x = x 0 + x 1 by
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
        QuadraticMap.charTwoHyperbolicForm_apply, Pi.add_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring]
  ext i; fin_cases i
  · change x 0 + (x 0 + x 1) * 1 = x 1
    rw [mul_one, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · change x 1 + (x 0 + x 1) * 1 = x 0
    rw [mul_one, add_comm (x 0), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- On `Fin 2 → ZMod 2`, `dicksonKer` is trivial (`⊥`), has index `2`, and excludes the
coordinate-swap transvection. -/
theorem charTwoHyperbolicForm_dickson_witness :
    let hQ := polarBilin_charTwoHyperbolicForm_nondegenerate
    let r := reflectionOrthogonal QuadraticMap.charTwoHyperbolicForm ![1, 1]
    dicksonRank QuadraticMap.charTwoHyperbolicForm r = 1 ∧
      r ∉ dicksonKer QuadraticMap.charTwoHyperbolicForm hQ ∧
      (dicksonKer QuadraticMap.charTwoHyperbolicForm hQ).index = 2 ∧
      dicksonKer QuadraticMap.charTwoHyperbolicForm hQ = ⊥ := by
  let hQ := polarBilin_charTwoHyperbolicForm_nondegenerate
  refine ⟨dicksonRank_reflectionOrthogonal hQ ![1, 1],
    reflectionOrthogonal_notMem_dicksonKer hQ ![1, 1], index_dicksonKer hQ, eq_bot_iff.mpr ?_⟩
  intro g hg; rw [Subgroup.mem_bot]
  have hz2 (a : ZMod 2) : a = 0 ∨ a = 1 := by fin_cases a; exacts [Or.inl rfl, Or.inr rfl]
  have hg11 : (g : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2)) ![1, 1] = ![1, 1] := by
    set v := (g : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2)) ![1, 1]
    have hval : v 0 * v 1 = 1 := by
        simpa [v] using map_app_of_mem_orthogonalGroup g.property ![1, 1]
    have hv0 : v 0 = 1 := (hz2 (v 0)).elim (fun h ↦ by simp [h] at hval) id
    have hv1 : v 1 = 1 := by simpa [hv0] using hval
    ext i; fin_cases i <;> simp [hv0, hv1]
  have heq_on (a b : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2))
      (h1 : a ![1, 0] = b ![1, 0]) (h2 : a ![1, 1] = b ![1, 1]) : a = b := by
    ext x i
    have hx : x = (x 0 + x 1) • (![1, 0] : Fin 2 → ZMod 2) + x 1 • (![1, 1] : Fin 2 → ZMod 2) := by
      ext j; fin_cases j <;> simp [add_assoc, CharTwo.add_self_eq_zero]
    rw [hx, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]
  set u := (g : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2)) ![1, 0]
  have hQu : u 0 * u 1 = 0 := by simpa [u] using map_app_of_mem_orthogonalGroup g.property ![1, 0]
  rcases hz2 (u 0) with h0 | h0 <;> rcases hz2 (u 1) with h1 | h1
  · have hu0 : u = 0 := by ext i; fin_cases i <;> assumption
    have h0' := congrFun ((g : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2)).injective
      (hu0.trans (map_zero _).symm)) 0; simp at h0'
  · have hg_eq : g = reflectionOrthogonal QuadraticMap.charTwoHyperbolicForm ![1, 1] :=
      Subtype.ext <| heq_on _ _
        (by rw [coe_reflectionOrthogonal, reflection_charTwoHyperbolicForm_ones_apply]
            change u = ![0, 1]; ext i; fin_cases i <;> simp [h0, h1])
        (by rw [hg11, coe_reflectionOrthogonal, reflection_charTwoHyperbolicForm_ones_apply]; rfl)
    exact absurd (hg_eq ▸ hg) (reflectionOrthogonal_notMem_dicksonKer hQ ![1, 1])
  · exact Subtype.ext <|
      heq_on _ _ (by change u = ![1, 0]; ext i; fin_cases i <;> simp [h0, h1]) hg11
  · simp [h0, h1] at hQu

/-- The polar bilinear form of `charTwoHyperbolicFormFour` on `Fin 4 → ZMod 2` is nondegenerate. -/
theorem polarBilin_charTwoHyperbolicFormFour_nondegenerate :
    charTwoHyperbolicFormFour.polarBilin.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (QuadraticMap.isSymm_polarBilin charTwoHyperbolicFormFour).isRefl).mpr fun x hx ↦ ?_
  have h0 := hx ![0, 1, 0, 0]; have h1 := hx ![1, 0, 0, 0]
  have h2 := hx ![0, 0, 0, 1]; have h3 := hx ![0, 0, 1, 0]
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
    charTwoHyperbolicFormFour_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3
  ext i; fin_cases i
  · simpa [mul_add, add_mul] using h0
  · simpa [mul_add, add_mul] using h1
  · simpa [mul_add, add_mul] using h2
  · simpa [mul_add, add_mul] using h3

/-- Canonical `Invertible` instance for `charTwoHyperbolicFormFour ![1, 1, 0, 0] = 1`. -/
instance instInvertibleCharTwoHyperbolicFormFourFirst :
    Invertible (charTwoHyperbolicFormFour ![1, 1, 0, 0]) := ⟨1, by simp, by simp⟩

/-- Canonical `Invertible` instance for `charTwoHyperbolicFormFour ![0, 0, 1, 1] = 1`. -/
instance instInvertibleCharTwoHyperbolicFormFourSecond :
    Invertible (charTwoHyperbolicFormFour ![0, 0, 1, 1]) := ⟨1, by simp, by simp⟩

/-- On `Fin 4 → ZMod 2` with `charTwoHyperbolicFormFour`, `dicksonInvariant` is surjective,
`dicksonKer` has index `2`, excludes single transvections, and contains a nontrivial product of two
disjoint transvections. -/
theorem charTwoHyperbolicFormFour_dickson_witness :
    let hQ := polarBilin_charTwoHyperbolicFormFour_nondegenerate
    let r₁ := reflectionOrthogonal charTwoHyperbolicFormFour ![1, 1, 0, 0]
    let r₂ := reflectionOrthogonal charTwoHyperbolicFormFour ![0, 0, 1, 1]
    Function.Surjective (dicksonInvariant charTwoHyperbolicFormFour hQ) ∧
      (dicksonKer charTwoHyperbolicFormFour hQ).index = 2 ∧
      r₁ ∉ dicksonKer charTwoHyperbolicFormFour hQ ∧
      (r₁ * r₂ ∈ dicksonKer charTwoHyperbolicFormFour hQ ∧ r₁ * r₂ ≠ 1) := by
  let hQ := polarBilin_charTwoHyperbolicFormFour_nondegenerate
  refine ⟨dicksonInvariant_surjective hQ, index_dicksonKer hQ,
    reflectionOrthogonal_notMem_dicksonKer hQ ![1, 1, 0, 0], ?_, ?_⟩
  · rw [mem_dicksonKer_iff_dicksonRank, dicksonRank_mul hQ,
      dicksonRank_reflectionOrthogonal hQ, dicksonRank_reflectionOrthogonal hQ]; rfl
  · intro heq
    have hval := congrFun (congrArg (fun g : orthogonalGroup charTwoHyperbolicFormFour ↦
      ((g : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)) ![1, 0, 0, 0])) heq) 0
    have hpol1 : QuadraticMap.polar charTwoHyperbolicFormFour ![0, 0, 1, 1] ![1, 0, 0, 0] = 0 := by
      simp [QuadraticMap.polar]
    have hpol2 : QuadraticMap.polar charTwoHyperbolicFormFour ![1, 1, 0, 0] ![1, 0, 0, 0] = 1 := by
      simp [QuadraticMap.polar]
    simp only [Subgroup.coe_mul, mul_apply_eq_comp, Subgroup.coe_one, FunLike.coe_one_eq_id,
      id_eq, coe_reflectionOrthogonal] at hval
    rw [reflection_apply_of_polar_eq_zero _ _ hpol1, reflection_apply, hpol2] at hval
    change (1 : ZMod 2) - (1 * 1) * 1 = 1 at hval; simp at hval

end Witnesses

end QuadraticForm

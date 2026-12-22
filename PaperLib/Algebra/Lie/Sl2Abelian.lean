module

public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Algebra.Lie.Sl2.Basic

import Mathlib.Data.ZMod.Basic

/-!
# Abelian Subalgebra Dimension Bounds for `𝔰𝔩₂` and Vector Fields on `ℙ¹`

This module establishes dimension bounds for abelian Lie subalgebras of direct products, of
`𝔰𝔩₂(K)` and `𝔰𝔩₂(K) × 𝔰𝔩₂(K)` over any field `K` with `(2 : K) ≠ 0`, and of the Lie algebra of
global polynomial vector fields on the projective line `ℙ¹`:

1. **Product subadditivity and equivalence transfer**:
   `LieSubalgebra.finrank_le_add_of_prod_isLieAbelian` bounds the dimension of any
   finite-dimensional abelian Lie subalgebra of `L₁ × L₂` by the sum of the maximal abelian
   subalgebra dimensions in `L₁` and `L₂`; `LieSubalgebra.finrank_le_of_isLieAbelian_of_lieEquiv`
   and `LieSubalgebra.not_injective_of_isLieAbelian_of_lt_finrank` transfer bounds across Lie
   equivalences and injective Lie homomorphisms.
2. **Centralizers and abelian subalgebras of `𝔰𝔩₂(K)` for `(2 : K) ≠ 0`**:
   every element commuting with a nonzero `x : sl (Fin 2) K` lies in `K ∙ x`
   (`LieAlgebra.SpecialLinear.mem_span_singleton_of_lie_eq_zero`), yielding
   `finrank_le_one_of_isLieAbelian_sl_fin_two`, `finrank_le_two_of_isLieAbelian_sl_fin_two_prod`,
   and `not_injective_of_isLieAbelian_of_two_lt_finrank`.
3. **Sharpness witnesses**:
   `LieAlgebra.SpecialLinear.charTwoAbelianSubalgebra` exhibits a `2`-dimensional abelian
   subalgebra of `sl (Fin 2) (ZMod 2)` spanned by `I₂` and `E₀₁` (sharpness of `(2 : K) ≠ 0`);
   `slFinTwoAbelianLine` and `slFinTwoProdAbelianPlane` attain dimensions `1` and `2` in every
   characteristic.
4. **Global polynomial vector fields on `ℙ¹` and isomorphism with `𝔰𝔩₂`**:
   `LieAlgebra.ProjLineVectorField R` models `(a₀ + a₁ z + a₂ z²) ∂_z` under the Wronskian bracket.
   When `2` is invertible in `R`, `LieAlgebra.projLineVectorFieldEquivSl2` gives an explicit
   isomorphism `ProjLineVectorField R ≃ₗ⁅R⁆ sl (Fin 2) R`, yielding the `≤ 1` and `≤ 2` abelian
   subalgebra bounds for `ProjLineVectorField K` and its square when `(2 : K) ≠ 0`.

## Main declarations

* `LieSubalgebra.isLieAbelian_map`, `LieSubalgebra.finrank_map_eq_of_injective`,
  `LieSubalgebra.finrank_le_of_isLieAbelian_of_lieEquiv`,
  `LieSubalgebra.not_injective_of_isLieAbelian_of_lt_finrank`,
  `LieSubalgebra.finrank_le_add_of_prod_isLieAbelian`.
* `LieAlgebra.SpecialLinear.mem_span_singleton_of_lie_eq_zero`,
  `LieAlgebra.SpecialLinear.ker_ad_eq_span_singleton`,
  `LieAlgebra.SpecialLinear.finrank_ker_ad_sl_fin_two`,
  `LieAlgebra.SpecialLinear.finrank_le_one_of_isLieAbelian_sl_fin_two`,
  `LieAlgebra.SpecialLinear.finrank_le_two_of_isLieAbelian_sl_fin_two_prod`,
  `LieAlgebra.SpecialLinear.not_injective_of_isLieAbelian_of_one_lt_finrank`,
  `LieAlgebra.SpecialLinear.not_injective_of_isLieAbelian_of_two_lt_finrank`.
* `LieAlgebra.SpecialLinear.val_singleSubSingle_zmod_two`,
  `LieAlgebra.SpecialLinear.charTwoAbelianSubalgebra`,
  `LieAlgebra.SpecialLinear.finrank_charTwoAbelianSubalgebra`,
  `LieAlgebra.SpecialLinear.exists_isLieAbelian_finrank_eq_two_zmod_two`,
  `LieAlgebra.SpecialLinear.slFinTwoAbelianLine`,
  `LieAlgebra.SpecialLinear.finrank_slFinTwoAbelianLine`,
  `LieAlgebra.SpecialLinear.slFinTwoProdAbelianPlane`,
  `LieAlgebra.SpecialLinear.finrank_slFinTwoProdAbelianPlane`,
  `LieAlgebra.SpecialLinear.exists_isLieAbelian_finrank_eq_two_sl_fin_two_prod`.
* `LieAlgebra.ProjLineVectorField`, `LieAlgebra.ProjLineVectorField.toFunLinearEquiv`,
  `LieAlgebra.ProjLineVectorField.finrank_eq_three`,
  `LieAlgebra.ProjLineVectorField.d₀`, `LieAlgebra.ProjLineVectorField.d₁`,
  `LieAlgebra.ProjLineVectorField.d₂`, `LieAlgebra.ProjLineVectorField.not_isLieAbelian`,
  `LieAlgebra.projLineVectorFieldEquivSl2`, `LieAlgebra.projLineVectorFieldEquivSl2OfNeZero`,
  `LieAlgebra.finrank_le_one_of_isLieAbelian_projLineVectorField`,
  `LieAlgebra.finrank_le_two_of_isLieAbelian_projLineVectorField_prod`,
  `LieAlgebra.not_injective_of_isLieAbelian_of_two_lt_finrank_projLineVectorField_prod`.
-/

@[expose] public section

/-! ### Product subadditivity and equivalence transfer for abelian Lie subalgebras -/

namespace LieSubalgebra

section MapAbelian

variable {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
  [LieRing L₂] [LieAlgebra R L₂]

/-- The image of an abelian Lie subalgebra under any Lie algebra homomorphism is abelian. -/
theorem isLieAbelian_map (f : L₁ →ₗ⁅R⁆ L₂) (A : LieSubalgebra R L₁) [hA : IsLieAbelian A] :
    IsLieAbelian (A.map f) where
  trivial x y := by
    obtain ⟨a, ha, hax⟩ := x.property
    obtain ⟨b, hb, hby⟩ := y.property
    refine Subtype.ext ?_
    change ⁅x.val, y.val⁆ = 0
    have hax' : f a = x.val := hax
    have hby' : f b = y.val := hby
    rw [← hax', ← hby', ← LieHom.map_lie]
    have hab : ⁅a, b⁆ = 0 := congrArg Subtype.val (hA.trivial ⟨a, ha⟩ ⟨b, hb⟩)
    rw [hab, map_zero]

end MapAbelian

section ProductSubadditivity

variable {K L₁ L₂ : Type*} [Field K] [LieRing L₁] [LieAlgebra K L₁]
  [LieRing L₂] [LieAlgebra K L₂]

/-- An injective Lie homomorphism preserves the vector-space dimension of every Lie subalgebra. -/
theorem finrank_map_eq_of_injective (f : L₁ →ₗ⁅K⁆ L₂) (hf : Function.Injective f)
    (A : LieSubalgebra K L₁) :
    Module.finrank K (A.map f) = Module.finrank K A := by
  change Module.finrank K (A.toSubmodule.map f.toLinearMap) = Module.finrank K A.toSubmodule
  exact (Submodule.equivMapOfInjective f.toLinearMap hf A.toSubmodule).finrank_eq.symm

/-- Transfer an abelian subalgebra dimension bound backward along a Lie algebra equivalence. -/
theorem finrank_le_of_isLieAbelian_of_lieEquiv (e : L₁ ≃ₗ⁅K⁆ L₂) {d : ℕ}
    (h : ∀ B : LieSubalgebra K L₂, IsLieAbelian B → Module.finrank K B ≤ d)
    (A : LieSubalgebra K L₁) [IsLieAbelian A] :
    Module.finrank K A ≤ d := by
  rw [← finrank_map_eq_of_injective (e : L₁ →ₗ⁅K⁆ L₂) e.injective A]
  exact h (A.map (e : L₁ →ₗ⁅K⁆ L₂)) (isLieAbelian_map (e : L₁ →ₗ⁅K⁆ L₂) A)

/-- If every abelian Lie subalgebra of `L₂` has dimension at most `d`, then no abelian `K`-Lie
algebra `A` with `d < Module.finrank K A` admits an injective Lie homomorphism into `L₂`. -/
theorem not_injective_of_isLieAbelian_of_lt_finrank {A : Type*} [LieRing A] [LieAlgebra K A]
    [hA : IsLieAbelian A] {d : ℕ}
    (h : ∀ B : LieSubalgebra K L₂, IsLieAbelian B → Module.finrank K B ≤ d)
    (hdim : d < Module.finrank K A) (f : A →ₗ⁅K⁆ L₂) :
    ¬ Function.Injective f := by
  intro hf
  have htop_ab : IsLieAbelian (⊤ : LieSubalgebra K A) :=
    ⟨fun x y ↦ Subtype.ext (hA.trivial x.val y.val)⟩
  have hrange_ab : IsLieAbelian f.range := by
    rw [LieSubalgebra.map_top (f := f)]
    exact isLieAbelian_map f (⊤ : LieSubalgebra K A)
  have hle : Module.finrank K f.range ≤ d := h f.range hrange_ab
  have heq : Module.finrank K A = Module.finrank K f.range :=
    (LinearEquiv.ofInjective f.toLinearMap hf).finrank_eq
  omega

/-- **Product subadditivity for abelian Lie subalgebra dimensions.** If every abelian Lie
subalgebra of `L₁` has dimension at most `d₁` and every abelian Lie subalgebra of `L₂` has
dimension at most `d₂`, then every finite-dimensional abelian Lie subalgebra of `L₁ × L₂` has
dimension at most `d₁ + d₂`. -/
theorem finrank_le_add_of_prod_isLieAbelian (A : LieSubalgebra K (L₁ × L₂))
    [Module.Finite K A] [hA : IsLieAbelian A] {d₁ d₂ : ℕ}
    (h₁ : ∀ B : LieSubalgebra K L₁, IsLieAbelian B → Module.finrank K B ≤ d₁)
    (h₂ : ∀ B : LieSubalgebra K L₂, IsLieAbelian B → Module.finrank K B ≤ d₂) :
    Module.finrank K A ≤ d₁ + d₂ := by
  let f : A →ₗ⁅K⁆ L₁ := (LieHom.fst K L₁ L₂).comp A.incl
  have hrange_eq : LinearMap.range f.toLinearMap = (A.map (LieHom.fst K L₁ L₂)).toSubmodule := by
    ext x; simp [f, LieSubalgebra.mem_map]
  have hrange_le : Module.finrank K (LinearMap.range f.toLinearMap) ≤ d₁ := by
    rw [hrange_eq]
    exact h₁ (A.map (LieHom.fst K L₁ L₂)) (isLieAbelian_map (LieHom.fst K L₁ L₂) A)
  let K₁ : LieSubalgebra K A := (f.ker : LieSubalgebra K A)
  have hK₁_ab : IsLieAbelian K₁ := ⟨fun x y ↦ Subtype.ext (hA.trivial x.val y.val)⟩
  let g : K₁ →ₗ⁅K⁆ L₂ := (LieHom.snd K L₁ L₂).comp (A.incl.comp K₁.incl)
  have hg_inj : Function.Injective g := by
    intro x y hxy
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ hxy))
    exact (x.property : (x.val.val : L₁ × L₂).1 = 0).trans (y.property : (y.val.val : L₁ × L₂).1 =
      0).symm
  have hker_eq : Module.finrank K (LinearMap.ker f.toLinearMap) = Module.finrank K g.range :=
    (LinearEquiv.ofInjective g.toLinearMap hg_inj).finrank_eq
  have hg_range_ab : IsLieAbelian g.range := by
    have htop_ab : IsLieAbelian (⊤ : LieSubalgebra K K₁) :=
      ⟨fun x y ↦ Subtype.ext (hK₁_ab.trivial x.val y.val)⟩
    rw [LieSubalgebra.map_top (f := g)]
    exact isLieAbelian_map g (⊤ : LieSubalgebra K K₁)
  have hker_le : Module.finrank K (LinearMap.ker f.toLinearMap) ≤ d₂ := by
    rw [hker_eq]; exact h₂ g.range hg_range_ab
  have hrn := LinearMap.finrank_range_add_finrank_ker f.toLinearMap
  omega

end ProductSubadditivity

end LieSubalgebra

/-! ### Centralizers, abelian subalgebra bounds, and sharpness in `𝔰𝔩₂` -/

namespace LieAlgebra.SpecialLinear

section Sl2AbelianBounds

variable {K : Type*} [Field K]

private lemma slFinTwo_smul_eq_of_entries {x y : sl (Fin 2) K} {t : K}
    (h00 : t * x.val 0 0 = y.val 0 0) (h01 : t * x.val 0 1 = y.val 0 1)
    (h10 : t * x.val 1 0 = y.val 1 0) : t • x = y := by
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
  · exact h00
  · exact h01
  · exact h10
  · rw [TauCeti.val_one_one_eq_neg_val_zero_zero, TauCeti.val_one_one_eq_neg_val_zero_zero,
      mul_neg, h00]

/-- Every element of `sl (Fin 2) K` commuting with a nonzero element `x` lies in the line
`K ∙ x`, provided `(2 : K) ≠ 0`. -/
theorem mem_span_singleton_of_lie_eq_zero (h2 : (2 : K) ≠ 0)
    {x y : sl (Fin 2) K} (hx : x ≠ 0) (hxy : ⁅x, y⁆ = 0) :
    y ∈ Submodule.span K ({x} : Set (sl (Fin 2) K)) := by
  have hx11 : x.val 1 1 = -x.val 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero x
  have hy11 : y.val 1 1 = -y.val 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero y
  have hbr : x.val * y.val - y.val * x.val = 0 := congrArg Subtype.val hxy
  have h00 : x.val 0 1 * y.val 1 0 = x.val 1 0 * y.val 0 1 := by
    have h := congrFun (congrFun hbr 0) 0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h
    linear_combination h
  have h01 : x.val 0 0 * y.val 0 1 = x.val 0 1 * y.val 0 0 := by
    have h := congrFun (congrFun hbr 0) 1
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply,
      hx11, hy11] at h
    have h2m : (2 : K) * (x.val 0 0 * y.val 0 1 - x.val 0 1 * y.val 0 0) = 0 := by
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2m).resolve_left h2)
  have h10 : x.val 1 0 * y.val 0 0 = x.val 0 0 * y.val 1 0 := by
    have h := congrFun (congrFun hbr 1) 0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply,
      hx11, hy11] at h
    have h2m : (2 : K) * (x.val 1 0 * y.val 0 0 - x.val 0 0 * y.val 1 0) = 0 := by
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2m).resolve_left h2)
  have hne : x.val 0 0 ≠ 0 ∨ x.val 0 1 ≠ 0 ∨ x.val 1 0 ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨ha, hb, hc⟩ := h
    apply hx; refine Subtype.ext ?_; ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hx11]
  rw [Submodule.mem_span_singleton]
  rcases hne with ha | hb | hc
  · refine ⟨y.val 0 0 * (x.val 0 0)⁻¹, slFinTwo_smul_eq_of_entries ?_ ?_ ?_⟩
    · field_simp [ha]
    · field_simp [ha]; linear_combination -h01
    · field_simp [ha]; linear_combination h10
  · refine ⟨y.val 0 1 * (x.val 0 1)⁻¹, slFinTwo_smul_eq_of_entries ?_ ?_ ?_⟩
    · field_simp [hb]; linear_combination h01
    · field_simp [hb]
    · field_simp [hb]; linear_combination -h00
  · refine ⟨y.val 1 0 * (x.val 1 0)⁻¹, slFinTwo_smul_eq_of_entries ?_ ?_ ?_⟩
    · field_simp [hc]; linear_combination -h10
    · field_simp [hc]; linear_combination h00
    · field_simp [hc]

/-- The centralizer of any nonzero element `x` in `sl (Fin 2) K` is the line `K ∙ x`, provided
`(2 : K) ≠ 0`. -/
theorem ker_ad_eq_span_singleton (h2 : (2 : K) ≠ 0) {x : sl (Fin 2) K} (hx : x ≠ 0) :
    LinearMap.ker (LieAlgebra.ad K (sl (Fin 2) K) x) =
      Submodule.span K ({x} : Set (sl (Fin 2) K)) := by
  refine le_antisymm (fun y hy ↦ mem_span_singleton_of_lie_eq_zero h2 hx (LinearMap.mem_ker.mp hy))
    ?_
  rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, LieAlgebra.ad_apply, lie_self]

/-- The centralizer of any nonzero element in `sl (Fin 2) K` has dimension `1`, provided
`(2 : K) ≠ 0`. -/
theorem finrank_ker_ad_sl_fin_two (h2 : (2 : K) ≠ 0) {x : sl (Fin 2) K} (hx : x ≠ 0) :
    Module.finrank K (LinearMap.ker (LieAlgebra.ad K (sl (Fin 2) K) x)) = 1 := by
  rw [ker_ad_eq_span_singleton h2 hx, finrank_span_singleton hx]

/-- Every abelian Lie subalgebra of `sl (Fin 2) K` has dimension at most `1`, provided
`(2 : K) ≠ 0`. -/
theorem finrank_le_one_of_isLieAbelian_sl_fin_two (h2 : (2 : K) ≠ 0)
    (A : LieSubalgebra K (sl (Fin 2) K)) [hA : IsLieAbelian A] :
    Module.finrank K A ≤ 1 := by
  by_cases hbot : A = ⊥
  · subst hbot
    change Module.finrank K (⊥ : LieSubalgebra K (sl (Fin 2) K)).toSubmodule ≤ 1
    simp
  · obtain ⟨x, hxA, hx0⟩ : ∃ x ∈ A, x ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot (by
        ext y
        simp only [LieSubalgebra.mem_bot]
        exact ⟨h y, fun hy ↦ hy ▸ A.zero_mem⟩)
    have hle : A.toSubmodule ≤ Submodule.span K ({x} : Set (sl (Fin 2) K)) := fun y hy ↦
      mem_span_singleton_of_lie_eq_zero h2 hx0 (congrArg Subtype.val (hA.trivial ⟨x, hxA⟩ ⟨y, hy⟩))
    calc
      Module.finrank K A = Module.finrank K A.toSubmodule := rfl
      _ ≤ Module.finrank K (Submodule.span K ({x} : Set (sl (Fin 2) K))) :=
        Submodule.finrank_mono hle
      _ = 1 := finrank_span_singleton hx0

/-- Every abelian Lie subalgebra of `sl (Fin 2) K × sl (Fin 2) K` has dimension at most `2`,
provided `(2 : K) ≠ 0`. -/
theorem finrank_le_two_of_isLieAbelian_sl_fin_two_prod (h2 : (2 : K) ≠ 0)
    (A : LieSubalgebra K (sl (Fin 2) K × sl (Fin 2) K)) [IsLieAbelian A] :
    Module.finrank K A ≤ 2 := by
  have : Module.Finite K A :=
    Module.Finite.of_injective A.incl.toLinearMap Subtype.val_injective
  exact LieSubalgebra.finrank_le_add_of_prod_isLieAbelian A
    (fun B _ ↦ finrank_le_one_of_isLieAbelian_sl_fin_two h2 B)
    (fun B _ ↦ finrank_le_one_of_isLieAbelian_sl_fin_two h2 B)

/-- No abelian `K`-Lie algebra of dimension greater than `1` embeds into `sl (Fin 2) K`, provided
`(2 : K) ≠ 0`. -/
theorem not_injective_of_isLieAbelian_of_one_lt_finrank {A : Type*}
    [LieRing A] [LieAlgebra K A] [IsLieAbelian A] (h2 : (2 : K) ≠ 0)
    (hdim : 1 < Module.finrank K A) (f : A →ₗ⁅K⁆ sl (Fin 2) K) :
    ¬ Function.Injective f :=
  LieSubalgebra.not_injective_of_isLieAbelian_of_lt_finrank
    (fun B _ ↦ finrank_le_one_of_isLieAbelian_sl_fin_two h2 B) hdim f

/-- No abelian `K`-Lie algebra of dimension greater than `2` embeds into
`sl (Fin 2) K × sl (Fin 2) K`, provided `(2 : K) ≠ 0`. -/
theorem not_injective_of_isLieAbelian_of_two_lt_finrank {A : Type*}
    [LieRing A] [LieAlgebra K A] [IsLieAbelian A] (h2 : (2 : K) ≠ 0)
    (hdim : 2 < Module.finrank K A) (f : A →ₗ⁅K⁆ sl (Fin 2) K × sl (Fin 2) K) :
    ¬ Function.Injective f :=
  LieSubalgebra.not_injective_of_isLieAbelian_of_lt_finrank
    (fun B _ ↦ finrank_le_two_of_isLieAbelian_sl_fin_two_prod h2 B) hdim f

end Sl2AbelianBounds

/-! ### Sharpness witnesses -/

section Sharpness

private lemma lie_span_pair_eq_zero {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {u v : L} (huv : ⁅u, v⁆ = 0) {x y : L}
    (hx : x ∈ Submodule.span R ({u, v} : Set L))
    (hy : y ∈ Submodule.span R ({u, v} : Set L)) :
    ⁅x, y⁆ = 0 := by
  rw [Submodule.mem_span_pair] at hx hy
  obtain ⟨a, b, rfl⟩ := hx
  obtain ⟨c, d, rfl⟩ := hy
  have hvu : ⁅v, u⁆ = 0 := by rw [← lie_skew, huv, neg_zero]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, huv, hvu, smul_zero, add_zero]

private lemma finrank_span_pair_eq_two {R M : Type*} [CommRing R] [StrongRankCondition R]
    [AddCommGroup M] [Module R M] {u v : M} (hli : LinearIndependent R ![u, v]) :
    Module.finrank R (Submodule.span R ({u, v} : Set M)) = 2 := by
  have hset : ({u, v} : Set M) = Set.range ![u, v] := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  rw [hset, finrank_span_eq_card hli, Fintype.card_fin]

private lemma lie_charTwo_comm :
    ⁅singleSubSingle (0 : Fin 2) 1 (1 : ZMod 2),
      single (0 : Fin 2) 1 zero_ne_one (1 : ZMod 2)⁆ = 0 := by
  rw [TauCeti.lie_singleSubSingle_single]
  have h20 : (2 : ZMod 2) = 0 := by decide
  rw [h20, zero_smul]

/-- Over `ZMod 2`, the standard diagonal element `singleSubSingle 0 1 1` is the `2 × 2` identity
matrix `I₂`. -/
theorem val_singleSubSingle_zmod_two :
    (singleSubSingle (0 : Fin 2) 1 (1 : ZMod 2)).val = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit `2`-dimensional abelian Lie subalgebra of `sl (Fin 2) (ZMod 2)` spanned by `I₂`
(`singleSubSingle 0 1 1`) and `E₀₁` (`single 0 1 zero_ne_one 1`), witnessing that `(2 : K) ≠ 0`
is sharp in `finrank_le_one_of_isLieAbelian_sl_fin_two`. -/
def charTwoAbelianSubalgebra : LieSubalgebra (ZMod 2) (sl (Fin 2) (ZMod 2)) where
  __ := Submodule.span (ZMod 2)
    ({singleSubSingle (0 : Fin 2) 1 (1 : ZMod 2),
      single (0 : Fin 2) 1 zero_ne_one (1 : ZMod 2)} : Set (sl (Fin 2) (ZMod 2)))
  lie_mem' {x y} hx hy := by
    rw [lie_span_pair_eq_zero lie_charTwo_comm hx hy]
    exact Submodule.zero_mem _

@[simp]
theorem charTwoAbelianSubalgebra_toSubmodule :
    charTwoAbelianSubalgebra.toSubmodule =
      Submodule.span (ZMod 2)
        ({singleSubSingle (0 : Fin 2) 1 (1 : ZMod 2),
          single (0 : Fin 2) 1 zero_ne_one (1 : ZMod 2)} : Set (sl (Fin 2) (ZMod 2))) :=
  rfl

/-- `charTwoAbelianSubalgebra` is an abelian Lie subalgebra of `sl (Fin 2) (ZMod 2)`. -/
instance instIsLieAbelianCharTwoAbelianSubalgebra :
    IsLieAbelian charTwoAbelianSubalgebra :=
  ⟨fun x y ↦ Subtype.ext (lie_span_pair_eq_zero lie_charTwo_comm x.property y.property)⟩

/-- `charTwoAbelianSubalgebra` has `ZMod 2`-dimension `2`. -/
theorem finrank_charTwoAbelianSubalgebra :
    Module.finrank (ZMod 2) charTwoAbelianSubalgebra = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  change Module.finrank (ZMod 2) charTwoAbelianSubalgebra.toSubmodule = 2
  rw [charTwoAbelianSubalgebra_toSubmodule]
  refine finrank_span_pair_eq_two ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have h00 := congrFun (congrFun (congrArg Subtype.val hc) 0) 0
  have h01 := congrFun (congrFun (congrArg Subtype.val hc) 0) 1
  intro i
  fin_cases i
  · simpa using h00
  · simpa using h01

/-- Sharpness of `(2 : K) ≠ 0`: over `ZMod 2`, `sl (Fin 2) (ZMod 2)` admits a `2`-dimensional
abelian Lie subalgebra. -/
theorem exists_isLieAbelian_finrank_eq_two_zmod_two :
    ∃ A : LieSubalgebra (ZMod 2) (sl (Fin 2) (ZMod 2)),
      IsLieAbelian A ∧ Module.finrank (ZMod 2) A = 2 :=
  ⟨charTwoAbelianSubalgebra, instIsLieAbelianCharTwoAbelianSubalgebra,
    finrank_charTwoAbelianSubalgebra⟩

variable (K : Type*) [Field K]

/-- Explicit `1`-dimensional abelian Lie subalgebra `K ∙ E₀₁` of `sl (Fin 2) K` in arbitrary
characteristic. -/
def slFinTwoAbelianLine : LieSubalgebra K (sl (Fin 2) K) where
  __ := Submodule.span K ({single (0 : Fin 2) 1 zero_ne_one (1 : K)} : Set (sl (Fin 2) K))
  lie_mem' {x y} hx hy := by
    change x ∈ Submodule.span K _ at hx
    change y ∈ Submodule.span K _ at hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp

@[simp]
theorem slFinTwoAbelianLine_toSubmodule :
    (slFinTwoAbelianLine K).toSubmodule =
      Submodule.span K ({single (0 : Fin 2) 1 zero_ne_one (1 : K)} : Set (sl (Fin 2) K)) :=
  rfl

/-- `slFinTwoAbelianLine K` is abelian. -/
instance instIsLieAbelianSlFinTwoAbelianLine : IsLieAbelian (slFinTwoAbelianLine K) where
  trivial x y := by
    refine Subtype.ext ?_
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp y.property
    change ⁅x.val, y.val⁆ = 0
    rw [← ha, ← hb]
    simp

/-- `slFinTwoAbelianLine K` has dimension `1` over every field `K`. -/
theorem finrank_slFinTwoAbelianLine :
    Module.finrank K (slFinTwoAbelianLine K) = 1 := by
  refine finrank_span_singleton fun h0 ↦ ?_
  have h01 := congrFun (congrFun (congrArg Subtype.val h0) 0) 1
  simp at h01

/-- Explicit `2`-dimensional abelian Lie subalgebra of `sl (Fin 2) K × sl (Fin 2) K` spanned by
`(E₀₁, 0)` and `(0, E₀₁)`, valid over every field `K` (in all characteristics). -/
def slFinTwoProdAbelianPlane : LieSubalgebra K (sl (Fin 2) K × sl (Fin 2) K) where
  __ := Submodule.span K
    ({(single (0 : Fin 2) 1 zero_ne_one (1 : K), 0),
      (0, single (0 : Fin 2) 1 zero_ne_one (1 : K))} :
      Set (sl (Fin 2) K × sl (Fin 2) K))
  lie_mem' {x y} hx hy := by
    have hcomm :
        ⁅(single (0 : Fin 2) 1 zero_ne_one (1 : K), (0 : sl (Fin 2) K)),
          ((0 : sl (Fin 2) K), single (0 : Fin 2) 1 zero_ne_one (1 : K))⁆ = 0 := by simp
    rw [lie_span_pair_eq_zero hcomm hx hy]
    exact Submodule.zero_mem _

@[simp]
theorem slFinTwoProdAbelianPlane_toSubmodule :
    (slFinTwoProdAbelianPlane K).toSubmodule =
      Submodule.span K
        ({(single (0 : Fin 2) 1 zero_ne_one (1 : K), 0),
          (0, single (0 : Fin 2) 1 zero_ne_one (1 : K))} :
          Set (sl (Fin 2) K × sl (Fin 2) K)) :=
  rfl

/-- `slFinTwoProdAbelianPlane K` is abelian. -/
instance instIsLieAbelianSlFinTwoProdAbelianPlane :
    IsLieAbelian (slFinTwoProdAbelianPlane K) where
  trivial x y := by
    have hcomm :
        ⁅(single (0 : Fin 2) 1 zero_ne_one (1 : K), (0 : sl (Fin 2) K)),
          ((0 : sl (Fin 2) K), single (0 : Fin 2) 1 zero_ne_one (1 : K))⁆ = 0 := by simp
    exact Subtype.ext (lie_span_pair_eq_zero hcomm x.property y.property)

/-- `slFinTwoProdAbelianPlane K` has dimension `2` over every field `K`. -/
theorem finrank_slFinTwoProdAbelianPlane :
    Module.finrank K (slFinTwoProdAbelianPlane K) = 2 := by
  change Module.finrank K (slFinTwoProdAbelianPlane K).toSubmodule = 2
  rw [slFinTwoProdAbelianPlane_toSubmodule]
  refine finrank_span_pair_eq_two ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have h1 := congrFun (congrFun (congrArg (fun p : sl (Fin 2) K × sl (Fin 2) K ↦ p.1.val) hc) 0) 1
  have h2 := congrFun (congrFun (congrArg (fun p : sl (Fin 2) K × sl (Fin 2) K ↦ p.2.val) hc) 0) 1
  intro i
  fin_cases i
  · simpa using h1
  · simpa using h2

/-- Sharpness of the `≤ 2` bound: over every field `K`, `sl (Fin 2) K × sl (Fin 2) K` admits a
`2`-dimensional abelian Lie subalgebra. -/
theorem exists_isLieAbelian_finrank_eq_two_sl_fin_two_prod :
    ∃ A : LieSubalgebra K (sl (Fin 2) K × sl (Fin 2) K),
      IsLieAbelian A ∧ Module.finrank K A = 2 :=
  ⟨slFinTwoProdAbelianPlane K, instIsLieAbelianSlFinTwoProdAbelianPlane K,
    finrank_slFinTwoProdAbelianPlane K⟩

end Sharpness

end LieAlgebra.SpecialLinear

/-! ### Global polynomial vector fields on `ℙ¹` and isomorphism with `𝔰𝔩₂` -/

namespace LieAlgebra

/-- Global algebraic vector fields `(a₀ + a₁ z + a₂ z²) ∂_z` on the projective line `ℙ¹_R`,
endowed with the Wronskian Lie bracket. -/
@[ext]
structure ProjLineVectorField (R : Type*) where
  /-- Constant coefficient `a₀` of `(a₀ + a₁ z + a₂ z²) ∂_z`. -/
  a₀ : R
  /-- Linear coefficient `a₁` of `(a₀ + a₁ z + a₂ z²) ∂_z`. -/
  a₁ : R
  /-- Quadratic coefficient `a₂` of `(a₀ + a₁ z + a₂ z²) ∂_z`. -/
  a₂ : R

namespace ProjLineVectorField

section ModuleStructure

/-- Componentwise scalar multiplication on `ProjLineVectorField R`. -/
instance {S R : Type*} [SMul S R] : SMul S (ProjLineVectorField R) :=
  ⟨fun s u ↦ ⟨s • u.a₀, s • u.a₁, s • u.a₂⟩⟩

@[simp, grind =] theorem smul_a₀ {S R : Type*} [SMul S R] (s : S) (u : ProjLineVectorField R) :
    (s • u).a₀ = s • u.a₀ := rfl

@[simp, grind =] theorem smul_a₁ {S R : Type*} [SMul S R] (s : S) (u : ProjLineVectorField R) :
    (s • u).a₁ = s • u.a₁ := rfl

@[simp, grind =] theorem smul_a₂ {S R : Type*} [SMul S R] (s : S) (u : ProjLineVectorField R) :
    (s • u).a₂ = s • u.a₂ := rfl

variable {R : Type*} [AddCommGroup R]

/-- Zero vector field on `ℙ¹_R`. -/
instance : Zero (ProjLineVectorField R) := ⟨⟨0, 0, 0⟩⟩

/-- Componentwise addition of vector fields on `ℙ¹_R`. -/
instance : Add (ProjLineVectorField R) := ⟨fun u v ↦ ⟨u.a₀ + v.a₀, u.a₁ + v.a₁, u.a₂ + v.a₂⟩⟩

/-- Componentwise negation of vector fields on `ℙ¹_R`. -/
instance : Neg (ProjLineVectorField R) := ⟨fun u ↦ ⟨-u.a₀, -u.a₁, -u.a₂⟩⟩

/-- Componentwise subtraction of vector fields on `ℙ¹_R`. -/
instance : Sub (ProjLineVectorField R) := ⟨fun u v ↦ ⟨u.a₀ - v.a₀, u.a₁ - v.a₁, u.a₂ - v.a₂⟩⟩

@[simp, grind =] theorem zero_a₀ : (0 : ProjLineVectorField R).a₀ = 0 := rfl

@[simp, grind =] theorem zero_a₁ : (0 : ProjLineVectorField R).a₁ = 0 := rfl

@[simp, grind =] theorem zero_a₂ : (0 : ProjLineVectorField R).a₂ = 0 := rfl

@[simp, grind =] theorem add_a₀ (u v : ProjLineVectorField R) : (u + v).a₀ = u.a₀ + v.a₀ := rfl

@[simp, grind =] theorem add_a₁ (u v : ProjLineVectorField R) : (u + v).a₁ = u.a₁ + v.a₁ := rfl

@[simp, grind =] theorem add_a₂ (u v : ProjLineVectorField R) : (u + v).a₂ = u.a₂ + v.a₂ := rfl

@[simp, grind =] theorem neg_a₀ (u : ProjLineVectorField R) : (-u).a₀ = -u.a₀ := rfl

@[simp, grind =] theorem neg_a₁ (u : ProjLineVectorField R) : (-u).a₁ = -u.a₁ := rfl

@[simp, grind =] theorem neg_a₂ (u : ProjLineVectorField R) : (-u).a₂ = -u.a₂ := rfl

@[simp, grind =] theorem sub_a₀ (u v : ProjLineVectorField R) : (u - v).a₀ = u.a₀ - v.a₀ := rfl

@[simp, grind =] theorem sub_a₁ (u v : ProjLineVectorField R) : (u - v).a₁ = u.a₁ - v.a₁ := rfl

@[simp, grind =] theorem sub_a₂ (u v : ProjLineVectorField R) : (u - v).a₂ = u.a₂ - v.a₂ := rfl

/-- Componentwise additive commutative group structure on `ProjLineVectorField R`. -/
instance : AddCommGroup (ProjLineVectorField R) :=
  Function.Injective.addCommGroup (fun u : ProjLineVectorField R ↦ (u.a₀, u.a₁, u.a₂))
    (fun u v h ↦ by
      cases u; cases v
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `S`-module structure on `ProjLineVectorField R`. -/
instance {S : Type*} [Semiring S] [Module S R] : Module S (ProjLineVectorField R) where
  one_smul u := by ext <;> simp
  mul_smul r s u := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r u v := by ext <;> simp [smul_add]
  add_smul r s u := by ext <;> simp [add_smul]
  zero_smul u := by ext <;> simp

end ModuleStructure

section LieStructure

variable {R : Type*} [CommRing R]

/-- The Wronskian Lie bracket on global vector fields on `ℙ¹_R`:
`[(a₀ + a₁ z + a₂ z²) ∂_z, (b₀ + b₁ z + b₂ z²) ∂_z] = ((a₀ b₁ - b₀ a₁) + 2(a₀ b₂ - b₀ a₂) z +
(a₁ b₂ - b₁ a₂) z²) ∂_z`. -/
instance : Bracket (ProjLineVectorField R) (ProjLineVectorField R) where
  bracket u v :=
    ⟨u.a₀ * v.a₁ - v.a₀ * u.a₁,
     2 * (u.a₀ * v.a₂ - v.a₀ * u.a₂),
     u.a₁ * v.a₂ - v.a₁ * u.a₂⟩

@[simp, grind =] theorem lie_a₀ (u v : ProjLineVectorField R) :
    ⁅u, v⁆.a₀ = u.a₀ * v.a₁ - v.a₀ * u.a₁ := rfl

@[simp, grind =] theorem lie_a₁ (u v : ProjLineVectorField R) :
    ⁅u, v⁆.a₁ = 2 * (u.a₀ * v.a₂ - v.a₀ * u.a₂) := rfl

@[simp, grind =] theorem lie_a₂ (u v : ProjLineVectorField R) :
    ⁅u, v⁆.a₂ = u.a₁ * v.a₂ - v.a₁ * u.a₂ := rfl

/-- Lie ring structure on `ProjLineVectorField R` under the Wronskian bracket. -/
instance : LieRing (ProjLineVectorField R) where
  add_lie u v w := by ext <;> simp <;> ring
  lie_add u v w := by ext <;> simp <;> ring
  lie_self u := by ext <;> simp
  leibniz_lie u v w := by ext <;> simp <;> ring

/-- `R`-Lie algebra structure on `ProjLineVectorField R`. -/
instance : LieAlgebra R (ProjLineVectorField R) where
  lie_smul r u v := by ext <;> simp <;> ring

variable (R)

/-- `R`-linear equivalence identifying `ProjLineVectorField R` with coordinate triples
`Fin 3 → R`. -/
def toFunLinearEquiv : ProjLineVectorField R ≃ₗ[R] (Fin 3 → R) where
  toFun u := ![u.a₀, u.a₁, u.a₂]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

@[simp] theorem toFunLinearEquiv_apply (u : ProjLineVectorField R) :
    toFunLinearEquiv R u = ![u.a₀, u.a₁, u.a₂] := rfl

@[simp] theorem toFunLinearEquiv_symm_apply (v : Fin 3 → R) :
    (toFunLinearEquiv R).symm v = ⟨v 0, v 1, v 2⟩ := rfl

/-- `ProjLineVectorField R` is a free `R`-module of rank `3`. -/
instance : Module.Free R (ProjLineVectorField R) :=
  Module.Free.of_equiv (toFunLinearEquiv R).symm

/-- `ProjLineVectorField R` is a finite `R`-module. -/
instance : Module.Finite R (ProjLineVectorField R) :=
  Module.Finite.equiv (toFunLinearEquiv R).symm

/-- `ProjLineVectorField R` is nontrivial whenever `R` is nontrivial. -/
instance [Nontrivial R] : Nontrivial (ProjLineVectorField R) :=
  (toFunLinearEquiv R).symm.injective.nontrivial

/-- `ProjLineVectorField R` has rank `3` over every commutative ring with strong rank condition. -/
theorem finrank_eq_three [StrongRankCondition R] :
    Module.finrank R (ProjLineVectorField R) = 3 := by
  rw [(toFunLinearEquiv R).finrank_eq, Module.finrank_fin_fun]

/-- The translation vector field `∂_z`. -/
def d₀ : ProjLineVectorField R := ⟨1, 0, 0⟩

/-- The Euler scaling vector field `z ∂_z`. -/
def d₁ : ProjLineVectorField R := ⟨0, 1, 0⟩

/-- The special conformal vector field `z² ∂_z`. -/
def d₂ : ProjLineVectorField R := ⟨0, 0, 1⟩

@[simp] theorem lie_d₀_d₁ : ⁅d₀ R, d₁ R⁆ = d₀ R := by ext <;> simp [d₀, d₁]

@[simp] theorem lie_d₀_d₂ : ⁅d₀ R, d₂ R⁆ = (2 : R) • d₁ R := by ext <;> simp [d₀, d₁, d₂]

@[simp] theorem lie_d₁_d₂ : ⁅d₁ R, d₂ R⁆ = d₂ R := by ext <;> simp [d₁, d₂]

/-- Over any nontrivial commutative ring, `ProjLineVectorField R` is non-abelian (in every
characteristic, since `⁅∂_z, z ∂_z⁆ = ∂_z ≠ 0`). -/
theorem not_isLieAbelian [Nontrivial R] : ¬ IsLieAbelian (ProjLineVectorField R) := by
  intro h
  have h0 : (d₀ R).a₀ = (0 : ProjLineVectorField R).a₀ :=
    congrArg ProjLineVectorField.a₀ ((lie_d₀_d₁ R).symm.trans (h.trivial (d₀ R) (d₁ R)))
  exact one_ne_zero h0

end LieStructure

end ProjLineVectorField

section ProjLineEquivSl2

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- Explicit `R`-Lie algebra isomorphism identifying global polynomial vector fields
`(a₀ + a₁ z + a₂ z²) ∂_z` on `ℙ¹_R` with `sl (Fin 2) R`, sending
`⟨a₀, a₁, a₂⟩` to the trace-zero matrix with entries `(⅟2 * a₁, -a₂; a₀, -(⅟2 * a₁))`. -/
def projLineVectorFieldEquivSl2 :
    ProjLineVectorField R ≃ₗ⁅R⁆ SpecialLinear.sl (Fin 2) R where
  toFun u :=
    ⟨(Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => ⅟2 * u.a₁
        | 0, 1 => -u.a₂
        | 1, 0 => u.a₀
        | 1, 1 => -(⅟2 * u.a₁) : Matrix (Fin 2) (Fin 2) R), by
      simp [SpecialLinear.mem_sl_iff, Matrix.trace_fin_two]⟩
  invFun A := ⟨A.val 1 0, 2 * A.val 0 0, -A.val 0 1⟩
  left_inv u := by
    ext
    · rfl
    · change 2 * (⅟2 * u.a₁) = u.a₁
      rw [← mul_assoc, mul_invOf_self, one_mul]
    · change -(-u.a₂) = u.a₂; ring
  right_inv A := by
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j
    · change ⅟2 * (2 * A.val 0 0) = A.val 0 0
      rw [← mul_assoc, invOf_mul_self, one_mul]
    · change -(-A.val 0 1) = A.val 0 1; ring
    · rfl
    · change -(⅟2 * (2 * A.val 0 0)) = A.val 1 1
      rw [← mul_assoc, invOf_mul_self, one_mul, TauCeti.val_one_one_eq_neg_val_zero_zero]
  map_add' u v := by
    refine Subtype.ext ?_; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r u := by
    refine Subtype.ext ?_; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_lie' {u v} := by
    have h2 : (⅟2 : R) + ⅟2 = 1 := by rw [← two_mul, mul_invOf_self]
    refine Subtype.ext ?_; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, SpecialLinear.sl_bracket, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        ProjLineVectorField.lie_a₀, ProjLineVectorField.lie_a₁, ProjLineVectorField.lie_a₂]
    · rw [← mul_assoc, invOf_mul_self, one_mul]; ring
    · calc -(u.a₁ * v.a₂ - v.a₁ * u.a₂) = 1 * (v.a₁ * u.a₂ - u.a₁ * v.a₂) := by ring
        _ = (⅟2 + ⅟2) * (v.a₁ * u.a₂ - u.a₁ * v.a₂) := by rw [h2]
        _ = _ := by ring
    · calc u.a₀ * v.a₁ - v.a₀ * u.a₁ = 1 * (u.a₀ * v.a₁ - v.a₀ * u.a₁) := by ring
        _ = (⅟2 + ⅟2) * (u.a₀ * v.a₁ - v.a₀ * u.a₁) := by rw [h2]
        _ = _ := by ring
    · rw [← mul_assoc, invOf_mul_self, one_mul]; ring

@[simp] theorem projLineVectorFieldEquivSl2_val_zero_zero (u : ProjLineVectorField R) :
    (projLineVectorFieldEquivSl2 R u).val 0 0 = ⅟2 * u.a₁ := rfl

@[simp] theorem projLineVectorFieldEquivSl2_val_zero_one (u : ProjLineVectorField R) :
    (projLineVectorFieldEquivSl2 R u).val 0 1 = -u.a₂ := rfl

@[simp] theorem projLineVectorFieldEquivSl2_val_one_zero (u : ProjLineVectorField R) :
    (projLineVectorFieldEquivSl2 R u).val 1 0 = u.a₀ := rfl

@[simp] theorem projLineVectorFieldEquivSl2_val_one_one (u : ProjLineVectorField R) :
    (projLineVectorFieldEquivSl2 R u).val 1 1 = -(⅟2 * u.a₁) := rfl

@[simp] theorem projLineVectorFieldEquivSl2_symm_a₀ (A : SpecialLinear.sl (Fin 2) R) :
    ((projLineVectorFieldEquivSl2 R).symm A).a₀ = A.val 1 0 := rfl

@[simp] theorem projLineVectorFieldEquivSl2_symm_a₁ (A : SpecialLinear.sl (Fin 2) R) :
    ((projLineVectorFieldEquivSl2 R).symm A).a₁ = 2 * A.val 0 0 := rfl

@[simp] theorem projLineVectorFieldEquivSl2_symm_a₂ (A : SpecialLinear.sl (Fin 2) R) :
    ((projLineVectorFieldEquivSl2 R).symm A).a₂ = -A.val 0 1 := rfl

end ProjLineEquivSl2

section ProjLineFieldBounds

variable {K : Type*} [Field K]

/-- Field specialization of `projLineVectorFieldEquivSl2` from the hypothesis `(2 : K) ≠ 0`. -/
noncomputable def projLineVectorFieldEquivSl2OfNeZero (h2 : (2 : K) ≠ 0) :
    ProjLineVectorField K ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K :=
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  projLineVectorFieldEquivSl2 K

@[simp] theorem projLineVectorFieldEquivSl2OfNeZero_val_zero_zero (h2 : (2 : K) ≠ 0)
    (u : ProjLineVectorField K) :
    (projLineVectorFieldEquivSl2OfNeZero h2 u).val 0 0 = (2 : K)⁻¹ * u.a₁ := rfl

@[simp] theorem projLineVectorFieldEquivSl2OfNeZero_val_zero_one (h2 : (2 : K) ≠ 0)
    (u : ProjLineVectorField K) :
    (projLineVectorFieldEquivSl2OfNeZero h2 u).val 0 1 = -u.a₂ := rfl

@[simp] theorem projLineVectorFieldEquivSl2OfNeZero_val_one_zero (h2 : (2 : K) ≠ 0)
    (u : ProjLineVectorField K) :
    (projLineVectorFieldEquivSl2OfNeZero h2 u).val 1 0 = u.a₀ := rfl

@[simp] theorem projLineVectorFieldEquivSl2OfNeZero_val_one_one (h2 : (2 : K) ≠ 0)
    (u : ProjLineVectorField K) :
    (projLineVectorFieldEquivSl2OfNeZero h2 u).val 1 1 = -((2 : K)⁻¹ * u.a₁) := rfl

@[simp] theorem projLineVectorFieldEquivSl2OfNeZero_symm_a₀ (h2 : (2 : K) ≠ 0)
    (A : SpecialLinear.sl (Fin 2) K) :
    ((projLineVectorFieldEquivSl2OfNeZero h2).symm A).a₀ = A.val 1 0 := rfl

@[simp] theorem projLineVectorFieldEquivSl2OfNeZero_symm_a₁ (h2 : (2 : K) ≠ 0)
    (A : SpecialLinear.sl (Fin 2) K) :
    ((projLineVectorFieldEquivSl2OfNeZero h2).symm A).a₁ = 2 * A.val 0 0 := rfl

@[simp] theorem projLineVectorFieldEquivSl2OfNeZero_symm_a₂ (h2 : (2 : K) ≠ 0)
    (A : SpecialLinear.sl (Fin 2) K) :
    ((projLineVectorFieldEquivSl2OfNeZero h2).symm A).a₂ = -A.val 0 1 := rfl

/-- Every abelian Lie subalgebra of `ProjLineVectorField K` has dimension at most `1`, provided
`(2 : K) ≠ 0`. -/
theorem finrank_le_one_of_isLieAbelian_projLineVectorField (h2 : (2 : K) ≠ 0)
    (A : LieSubalgebra K (ProjLineVectorField K)) [IsLieAbelian A] :
    Module.finrank K A ≤ 1 :=
  LieSubalgebra.finrank_le_of_isLieAbelian_of_lieEquiv
    (projLineVectorFieldEquivSl2OfNeZero h2)
    (fun B _ ↦ SpecialLinear.finrank_le_one_of_isLieAbelian_sl_fin_two h2 B) A

/-- Every abelian Lie subalgebra of `ProjLineVectorField K × ProjLineVectorField K` has dimension
at most `2`, provided `(2 : K) ≠ 0`. -/
theorem finrank_le_two_of_isLieAbelian_projLineVectorField_prod (h2 : (2 : K) ≠ 0)
    (A : LieSubalgebra K (ProjLineVectorField K × ProjLineVectorField K)) [IsLieAbelian A] :
    Module.finrank K A ≤ 2 := by
  have : Module.Finite K A :=
    Module.Finite.of_injective A.incl.toLinearMap Subtype.val_injective
  exact LieSubalgebra.finrank_le_add_of_prod_isLieAbelian A
    (fun B _ ↦ finrank_le_one_of_isLieAbelian_projLineVectorField h2 B)
    (fun B _ ↦ finrank_le_one_of_isLieAbelian_projLineVectorField h2 B)

/-- No abelian `K`-Lie algebra of dimension greater than `2` embeds into
`ProjLineVectorField K × ProjLineVectorField K`, provided `(2 : K) ≠ 0`. -/
theorem not_injective_of_isLieAbelian_of_two_lt_finrank_projLineVectorField_prod {A : Type*}
    [LieRing A] [LieAlgebra K A] [IsLieAbelian A] (h2 : (2 : K) ≠ 0)
    (hdim : 2 < Module.finrank K A)
    (f : A →ₗ⁅K⁆ ProjLineVectorField K × ProjLineVectorField K) :
    ¬ Function.Injective f :=
  LieSubalgebra.not_injective_of_isLieAbelian_of_lt_finrank
    (fun B _ ↦ finrank_le_two_of_isLieAbelian_projLineVectorField_prod h2 B) hdim f

end ProjLineFieldBounds

end LieAlgebra

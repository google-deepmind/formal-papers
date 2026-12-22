module

public import PaperLib.InformationTheory.Quantum.SymplecticPoset
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Quadratic Extension `E / F`, Trace-Alternating Form, and Hermitian Duality

Relative `q`-power Frobenius involution `PaperLib.FiniteField.quadraticFrobenius`, coordinate
equivalence `PaperLib.FiniteField.quadraticCoordEquiv`, poset-isometric `F`-linear equivalence
`PaperLib.QuantumInformation.symplecticToQuadraticEquiv` from `(J → F) × (J → F)` to `J → E`,
trace-alternating form `PaperLib.FiniteField.traceAlternatingForm` and its orthogonal dual
`PaperLib.AddSubgroup.traceAlternatingDual`, identification of the Hermitian dual
`RingEquiv.galoisDual` with `PaperLib.AddSubgroup.traceAlternatingDual`
(`PaperLib.FiniteField.coe_galoisDual_eq_traceAlternatingDual`), and unconditional existence of
quadratic extensions over arbitrary finite fields
(`PaperLib.FiniteField.exists_quadraticExtension`).

## Main declarations

- `PaperLib.FiniteField.quadraticFrobenius`, `PaperLib.FiniteField.quadraticFrobenius_apply`,
  `PaperLib.FiniteField.quadraticFrobenius_involutive`,
  `PaperLib.FiniteField.quadraticFrobenius_eq_self_iff`,
  `PaperLib.FiniteField.quadraticFrobenius_sub_ne_zero`.
- `PaperLib.FiniteField.quadraticCoordMap_bijective`,
  `PaperLib.FiniteField.quadraticCoordEquiv`,
  `PaperLib.FiniteField.quadraticCoordEquiv_symm_apply`,
  `PaperLib.FiniteField.quadraticCoordEquiv_apply_add_smul`,
  `PaperLib.FiniteField.algebraMap_add_smul_eq_zero_iff`.
- `PaperLib.QuantumInformation.symplecticToQuadraticEquiv`,
  `PaperLib.QuantumInformation.symplecticToQuadraticEquiv_apply`,
  `PaperLib.QuantumInformation.symplecticToQuadraticEquiv_symm_apply`,
  `PaperLib.QuantumInformation.support_symplecticToQuadraticEquiv`,
  `PaperLib.QuantumInformation.posetWeight_symplecticToQuadraticEquiv`,
  `PaperLib.QuantumInformation.posetDist_symplecticToQuadraticEquiv`,
  `PaperLib.QuantumInformation.posetMinDist_image_symplecticToQuadraticEquiv`.
- `PaperLib.FiniteField.traceAlternatingForm`, `PaperLib.FiniteField.traceAlternatingForm_def`,
  `PaperLib.FiniteField.traceAlternatingForm_eq_neg_traceSymplecticForm`,
  `PaperLib.FiniteField.traceAlternatingForm_self`,
  `PaperLib.FiniteField.traceAlternatingForm_skew`,
  `PaperLib.FiniteField.traceAlternatingForm_add_right`,
  `PaperLib.FiniteField.traceAlternatingForm_neg_right`.
- `PaperLib.AddSubgroup.traceAlternatingDual`,
  `PaperLib.AddSubgroup.mem_traceAlternatingDual_iff`,
  `PaperLib.AddSubgroup.symplecticDual_eq_comap_traceAlternatingDual`,
  `PaperLib.AddSubgroup.symplecticDual_comap_eq_comap_traceAlternatingDual`.
- `PaperLib.FiniteField.coe_galoisDual_eq_traceAlternatingDual`,
  `PaperLib.FiniteField.toAddSubgroup_galoisDual_eq_traceAlternatingDual`,
  `PaperLib.FiniteField.galoisDual_le_iff_symplecticCode_le_symplecticDual`,
  `PaperLib.FiniteField.exists_quadraticExtension`.

## References

* Mahir Bilen Can, *MDS Stabilizer Poset Codes*, arXiv:2410.20993 (2024) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib.FiniteField

open _root_.FiniteField

section QuadraticFrobenius

/-- Relative `q`-power Frobenius automorphism `x ↦ x ^ Fintype.card F` of a finite field
extension `E / F`. -/
@[expose]
noncomputable def quadraticFrobenius (F E : Type*) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] : E ≃ₐ[F] E :=
  _root_.FiniteField.frobeniusAlgEquivOfAlgebraic F E

/-- Evaluation of `PaperLib.FiniteField.quadraticFrobenius` as the `Fintype.card F`-th power. -/
@[simp]
theorem quadraticFrobenius_apply (F E : Type*) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (x : E) :
    quadraticFrobenius F E x = x ^ Fintype.card F :=
  rfl

/-- In a degree-`2` extension of finite fields `E / F`, `quadraticFrobenius F E` is an involution.
-/
theorem quadraticFrobenius_involutive (F E : Type*) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (hEF : Module.finrank F E = 2) :
    Function.Involutive (quadraticFrobenius F E) := by
  intro x
  have := Fintype.ofFinite E
  rw [quadraticFrobenius_apply, quadraticFrobenius_apply, ← pow_mul, ← sq, ← hEF,
    ← Module.card_eq_pow_finrank (K := F) (V := E), _root_.FiniteField.pow_card]

private lemma pow_card_eq_self_iff (F E : Type*) [Field F] [Fintype F]
    [Field E] [Algebra F E] (x : E) :
    x ^ Fintype.card F = x ↔ x ∈ Set.range (algebraMap F E) := by
  classical
  constructor
  · intro hx
    set q := Fintype.card F
    have hq : 1 < q := Fintype.one_lt_card
    let P : Polynomial E := Polynomial.X ^ q - Polynomial.X
    have hP0 : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq
    have hPdeg : P.natDegree = q := Polynomial.natDegree_X_pow_sub_X hq
    let S₀ : Finset E := Finset.univ.image (algebraMap F E)
    have hS₀_card : S₀.card = q := by
      rw [Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ]
    have hsub : S₀ ⊆ P.roots.toFinset := by
      intro y hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
        _root_.FiniteField.pow_card, sub_self]
    have hcard_le : P.roots.toFinset.card ≤ S₀.card :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans_eq
        (hPdeg.trans hS₀_card.symm))
    have heq : S₀ = P.roots.toFinset := Finset.eq_of_subset_of_card_le hsub hcard_le
    have hx_mem : x ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hx, sub_self]
    rw [← heq] at hx_mem
    simp only [S₀, Finset.mem_image, Finset.mem_univ, true_and] at hx_mem
    exact hx_mem
  · rintro ⟨a, rfl⟩
    rw [← map_pow, _root_.FiniteField.pow_card]

/-- An element `x : E` is fixed by `quadraticFrobenius F E` if and only if `x` lies in `F`. -/
theorem quadraticFrobenius_eq_self_iff (F E : Type*) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (x : E) :
    quadraticFrobenius F E x = x ↔ x ∈ Set.range (algebraMap F E) :=
  pow_card_eq_self_iff F E x

/-- For any `γ ∈ E \ F`, the Frobenius difference `γ ^ Fintype.card F - γ` is nonzero. -/
theorem quadraticFrobenius_sub_ne_zero (F E : Type*) [Field F] [Fintype F]
    [Field E] [Algebra F E] {γ : E} (hγ : γ ∉ Set.range (algebraMap F E)) :
    γ ^ Fintype.card F - γ ≠ 0 :=
  sub_ne_zero.mpr (mt (pow_card_eq_self_iff F E γ).mp hγ)

/-- In a degree-`2` field extension `E / F` with `γ ∉ F`, `(a, b) ↦ a + b • γ` is bijective. -/
theorem quadraticCoordMap_bijective (F E : Type*) [Field F]
    [Field E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E)) :
    Function.Bijective
      ({ toFun := fun ab : F × F ↦ algebraMap F E ab.1 + ab.2 • γ
         map_add' := fun ab₁ ab₂ ↦ by simp [add_smul]; abel
         map_smul' := fun c ab ↦ by simp [Algebra.smul_def]; ring } : (F × F) →ₗ[F] E) := by
  let φ : (F × F) →ₗ[F] E :=
    { toFun := fun ab ↦ algebraMap F E ab.1 + ab.2 • γ
      map_add' := fun ab₁ ab₂ ↦ by simp [add_smul]; abel
      map_smul' := fun c ab ↦ by simp [Algebra.smul_def]; ring }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    change algebraMap F E a + b • γ = 0 at hab
    have hb : b = 0 := by
      by_contra hb0
      refine hγ ⟨-b⁻¹ * a, ?_⟩
      have h1 : b • γ = -algebraMap F E a := eq_neg_of_add_eq_zero_right hab
      calc algebraMap F E (-b⁻¹ * a)
          = (-b⁻¹) • algebraMap F E a := by simp [Algebra.smul_def]
        _ = b⁻¹ • (-algebraMap F E a) := by rw [neg_smul, smul_neg]
        _ = b⁻¹ • (b • γ) := by rw [h1]
        _ = γ := by rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
    subst hb
    rw [zero_smul, add_zero] at hab
    exact Prod.ext ((algebraMap F E).injective (by simpa using hab)) rfl
  have _ : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  have hfin : Module.finrank F (F × F) = Module.finrank F E := by
    rw [Module.finrank_prod, Module.finrank_self, hEF]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- `F`-linear coordinate equivalence `E ≃ₗ[F] F × F` with respect to the basis `{1, γ}` for any
`γ ∈ E \ F` in a quadratic extension `[E : F] = 2`. -/
@[expose]
noncomputable def quadraticCoordEquiv (F E : Type*) [Field F]
    [Field E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E)) :
    E ≃ₗ[F] F × F :=
  (LinearEquiv.ofBijective
    { toFun := fun ab ↦ algebraMap F E ab.1 + ab.2 • γ
      map_add' := fun ab₁ ab₂ ↦ by simp [add_smul]; abel
      map_smul' := fun c ab ↦ by simp [Algebra.smul_def]; ring }
    (quadraticCoordMap_bijective F E hEF hγ)).symm

/-- Inverse of `quadraticCoordEquiv` sends `(a, b)` to `algebraMap F E a + b • γ`. -/
theorem quadraticCoordEquiv_symm_apply (F E : Type*) [Field F]
    [Field E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E)) (ab : F × F) :
    (quadraticCoordEquiv F E hEF hγ).symm ab = algebraMap F E ab.1 + ab.2 • γ :=
  rfl

/-- `quadraticCoordEquiv` recovers the `{1, γ}`-coordinates `(a, b)` of `algebraMap F E a + b • γ`.
-/
theorem quadraticCoordEquiv_apply_add_smul (F E : Type*) [Field F]
    [Field E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E)) (a b : F) :
    quadraticCoordEquiv F E hEF hγ (algebraMap F E a + b • γ) = (a, b) := by
  rw [← quadraticCoordEquiv_symm_apply F E hEF hγ (a, b), LinearEquiv.apply_symm_apply]

/-- Linear independence of `{1, γ}` over `F`: `algebraMap F E a + b • γ = 0 ↔ a = 0 ∧ b = 0`. -/
theorem algebraMap_add_smul_eq_zero_iff (F E : Type*) [Field F]
    [Field E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E)) (a b : F) :
    algebraMap F E a + b • γ = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h0 := congrArg (quadraticCoordEquiv F E hEF hγ) h
    rw [quadraticCoordEquiv_apply_add_smul, map_zero] at h0
    exact Prod.ext_iff.mp h0
  · rintro ⟨rfl, rfl⟩
    simp

end QuadraticFrobenius

end PaperLib.FiniteField

namespace PaperLib.QuantumInformation

section SymplecticToQuadraticEquiv

open PosetCode

/-- Canonical `F`-linear equivalence `((J → F) × (J → F)) ≃ₗ[F] (J → E)` sending
`(a, b) ↦ (j ↦ algebraMap F E (a j) + b j • γ)`. -/
@[expose]
noncomputable def symplecticToQuadraticEquiv (F E : Type*) [Field F]
    [Field E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E)) (J : Type*) :
    ((J → F) × (J → F)) ≃ₗ[F] (J → E) where
  toFun u j := algebraMap F E (u.1 j) + u.2 j • γ
  invFun v :=
    (fun j ↦ (PaperLib.FiniteField.quadraticCoordEquiv F E hEF hγ (v j)).1,
     fun j ↦ (PaperLib.FiniteField.quadraticCoordEquiv F E hEF hγ (v j)).2)
  left_inv u := by
    ext j <;> simp [PaperLib.FiniteField.quadraticCoordEquiv_apply_add_smul]
  right_inv v := by
    ext j
    exact (PaperLib.FiniteField.quadraticCoordEquiv F E hEF hγ).symm_apply_apply (v j)
  map_add' u₁ u₂ := by ext j; simp [add_smul]; abel
  map_smul' c u := by ext j; simp [Algebra.smul_def]; ring

/-- Coordinate evaluation of `symplecticToQuadraticEquiv`. -/
@[simp]
theorem symplecticToQuadraticEquiv_apply (F E : Type*) [Field F]
    [Field E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E)) (J : Type*)
    (u : (J → F) × (J → F)) (j : J) :
    symplecticToQuadraticEquiv F E hEF hγ J u j = algebraMap F E (u.1 j) + u.2 j • γ :=
  rfl

/-- Inverse evaluation of `symplecticToQuadraticEquiv` via `quadraticCoordEquiv`. -/
@[simp]
theorem symplecticToQuadraticEquiv_symm_apply (F E : Type*) [Field F]
    [Field E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E)) (J : Type*) (v : J → E) :
    (symplecticToQuadraticEquiv F E hEF hγ J).symm v =
      (fun j ↦ (PaperLib.FiniteField.quadraticCoordEquiv F E hEF hγ (v j)).1,
       fun j ↦ (PaperLib.FiniteField.quadraticCoordEquiv F E hEF hγ (v j)).2) :=
  rfl

/-- Support of `symplecticToQuadraticEquiv` equals the union of the two component supports. -/
theorem support_symplecticToQuadraticEquiv (F E : Type*) [Field F]
    [Field E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E)) (J : Type*) (w : (J → F) × (J → F)) :
    Function.support (symplecticToQuadraticEquiv F E hEF hγ J w) =
      Function.support w.1 ∪ Function.support w.2 := by
  ext j
  simp only [Function.mem_support, symplecticToQuadraticEquiv_apply, Set.mem_union, ne_eq,
    PaperLib.FiniteField.algebraMap_add_smul_eq_zero_iff F E hEF hγ, not_and_or]

/-- `symplecticToQuadraticEquiv` preserves `P`-weight (`posetWeight` vs `symplecticPosetWeight`). -/
theorem posetWeight_symplecticToQuadraticEquiv (F E : Type*) [Field F]
    [Field E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E)) {J : Type*} (P : PartialOrder J)
    (w : (J → F) × (J → F)) :
    posetWeight P (symplecticToQuadraticEquiv F E hEF hγ J w) =
      symplecticPosetWeight P w := by
  rw [posetWeight_def, posetSupport_def, support_symplecticToQuadraticEquiv,
    symplecticPosetWeight_def]

/-- `symplecticToQuadraticEquiv` is an isometry between `symplecticPosetDist` and `posetDist`. -/
theorem posetDist_symplecticToQuadraticEquiv (F E : Type*) [Field F]
    [Field E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E)) {J : Type*} (P : PartialOrder J)
    (u v : (J → F) × (J → F)) :
    posetDist P (symplecticToQuadraticEquiv F E hEF hγ J u)
        (symplecticToQuadraticEquiv F E hEF hγ J v) =
      symplecticPosetDist P u v := by
  rw [posetDist_def, ← map_sub, posetWeight_symplecticToQuadraticEquiv, symplecticPosetDist_def]

/-- `symplecticToQuadraticEquiv` preserves minimum `P`-distance on arbitrary subsets. -/
theorem posetMinDist_image_symplecticToQuadraticEquiv (F E : Type*) [Field F]
    [Field E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E)) {J : Type*} [Fintype J]
    (P : PartialOrder J) (C : Set ((J → F) × (J → F))) :
    posetMinDist P (symplecticToQuadraticEquiv F E hEF hγ J '' C) =
      symplecticPosetMinDist P C := by
  classical
  by_cases hnt : C.Nontrivial
  · rw [posetMinDist_eq_sInf_of_nontrivial P
        (hnt.image (symplecticToQuadraticEquiv F E hEF hγ J).injective),
      symplecticPosetMinDist_eq_sInf_of_nontrivial P hnt]
    congr 1; ext d
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv, rfl⟩
      exact ⟨u, hu, v, hv, fun h ↦ huv (congrArg _ h),
        (posetDist_symplecticToQuadraticEquiv F E hEF hγ P u v).symm⟩
    · rintro ⟨u, hu, v, hv, huv, rfl⟩
      exact ⟨_, Set.mem_image_of_mem _ hu, _, Set.mem_image_of_mem _ hv,
        (symplecticToQuadraticEquiv F E hEF hγ J).injective.ne huv,
        posetDist_symplecticToQuadraticEquiv F E hEF hγ P u v⟩
  · rw [posetMinDist_def, symplecticPosetMinDist_def]
    have hnt_img : ¬ (symplecticToQuadraticEquiv F E hEF hγ J '' C).Nontrivial := by
      rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv⟩
      exact hnt ⟨u, hu, v, hv, fun h ↦ huv (congrArg _ h)⟩
    by_cases hne : C.Nonempty
    · have hne_img : (symplecticToQuadraticEquiv F E hEF hγ J '' C).Nonempty :=
        Set.image_nonempty.mpr hne
      simp only [hnt, ↓reduceIte, hnt_img, hne, hne_img]
    · have hne_img : ¬ (symplecticToQuadraticEquiv F E hEF hγ J '' C).Nonempty :=
        fun h ↦ hne (Set.image_nonempty.mp h)
      simp only [hnt, ↓reduceIte, hnt_img, hne, hne_img]

end SymplecticToQuadraticEquiv

end PaperLib.QuantumInformation

namespace PaperLib.FiniteField

open _root_.FiniteField

section TraceAlternatingForm

/-- Trace-alternating form on `J → E` associated to a quadratic extension `E / F` with relative
Frobenius `σ = quadraticFrobenius F E` and generator `γ ∉ F`:
`⟨v, w⟩_alt = ∑ j, Tr_{F/𝔽_p}(Tr_{E/F}((v j * σ (w j)) / (γ^q - γ)))`. -/
@[expose]
noncomputable def traceAlternatingForm (p : ℕ) [Fact p.Prime] (F E : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    (J : Type*) [Fintype J] (v w : J → E) : ZMod p :=
  let _ := hEF
  let _ := hγ
  ∑ j : J, Algebra.trace (ZMod p) F
    (Algebra.trace F E ((v j * quadraticFrobenius F E (w j)) / (γ ^ Fintype.card F - γ)))

/-- Definitional unfolding of `PaperLib.FiniteField.traceAlternatingForm`. -/
theorem traceAlternatingForm_def (p : ℕ) [Fact p.Prime] (F E : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    (J : Type*) [Fintype J] (v w : J → E) :
    traceAlternatingForm p F E hEF hγ J v w =
      ∑ j : J, Algebra.trace (ZMod p) F
        (Algebra.trace F E ((v j * quadraticFrobenius F E (w j)) / (γ ^ Fintype.card F - γ))) :=
  rfl

private lemma trace_quadratic_coord_pairing (F E : Type*) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E)) (a₁ b₁ a₂ b₂ : F) :
    Algebra.trace F E
        (((algebraMap F E a₁ + b₁ • γ) *
            quadraticFrobenius F E (algebraMap F E a₂ + b₂ • γ)) /
          (γ ^ Fintype.card F - γ)) =
      -(b₁ * a₂ - a₁ * b₂) := by
  set q := Fintype.card F
  set δ := γ ^ q - γ
  have hδ : δ ≠ 0 := quadraticFrobenius_sub_ne_zero F E hγ
  set σ := quadraticFrobenius F E
  set x := algebraMap F E a₁ + b₁ • γ
  set y := algebraMap F E a₂ + b₂ • γ
  apply (algebraMap F E).injective
  have htr : algebraMap F E (Algebra.trace F E ((x * σ y) / δ)) =
      (x * σ y) / δ + σ ((x * σ y) / δ) := by
    rw [_root_.FiniteField.algebraMap_trace_eq_sum_pow F E ((x * σ y) / δ), hEF,
      Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_one,
      Nat.card_eq_fintype_card]
    rfl
  have hinv : σ (σ y) = y := quadraticFrobenius_involutive F E hEF y
  have hinvγ : σ (σ γ) = γ := quadraticFrobenius_involutive F E hEF γ
  have hσδ : σ δ = -δ := by
    change σ (σ γ - γ) = -(σ γ - γ)
    rw [map_sub, hinvγ]; ring
  have hσ_term : σ ((x * σ y) / δ) = (σ x * y) / (-δ) := by
    rw [map_div₀, map_mul, hinv, hσδ]
  have hσx : σ x = algebraMap F E a₁ + b₁ • σ γ := by
    simp only [x, map_add, AlgEquiv.commutes, map_smul]
  have hσy : σ y = algebraMap F E a₂ + b₂ • σ γ := by
    simp only [y, map_add, AlgEquiv.commutes, map_smul]
  have hnum : x * σ y - σ x * y = algebraMap F E (-(b₁ * a₂ - a₁ * b₂)) * δ := by
    rw [hσx, hσy, show δ = σ γ - γ from rfl]
    simp only [x, y, Algebra.smul_def, map_neg, map_sub, map_mul]
    ring
  rw [htr, hσ_term, div_neg, ← sub_eq_add_neg, ← sub_div, hnum, mul_div_cancel_right₀ _ hδ]

/-- Under `symplecticToQuadraticEquiv`, `traceAlternatingForm` equals
`-PaperLib.Matrix.traceSymplecticForm`. -/
theorem traceAlternatingForm_eq_neg_traceSymplecticForm (p : ℕ) [Fact p.Prime] (F E : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    (J : Type*) [Fintype J] (u₁ u₂ : (J → F) × (J → F)) :
    traceAlternatingForm p F E hEF hγ J
        (PaperLib.QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J u₁)
        (PaperLib.QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J u₂) =
      -PaperLib.Matrix.traceSymplecticForm p u₁ u₂ := by
  rw [traceAlternatingForm_def]
  simp_rw [PaperLib.QuantumInformation.symplecticToQuadraticEquiv_apply,
    trace_quadratic_coord_pairing F E hEF hγ,
    map_neg, map_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
    ← _root_.Matrix.quditSymplecticTrace_def, PaperLib.Matrix.traceSymplecticForm_def,
    _root_.Matrix.quditSymplecticTrace_comm p u₁.1 u₂.2]

/-- `traceAlternatingForm` is alternating (`⟨v, v⟩_alt = 0`). -/
@[simp]
theorem traceAlternatingForm_self (p : ℕ) [Fact p.Prime] (F E : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    (J : Type*) [Fintype J] (v : J → E) :
    traceAlternatingForm p F E hEF hγ J v v = 0 := by
  obtain ⟨u, rfl⟩ :=
    (PaperLib.QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).surjective v
  rw [traceAlternatingForm_eq_neg_traceSymplecticForm,
    PaperLib.Matrix.traceSymplecticForm_self, neg_zero]

/-- Skew-symmetry of `traceAlternatingForm`. -/
theorem traceAlternatingForm_skew (p : ℕ) [Fact p.Prime] (F E : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    (J : Type*) [Fintype J] (v w : J → E) :
    traceAlternatingForm p F E hEF hγ J v w =
      -traceAlternatingForm p F E hEF hγ J w v := by
  obtain ⟨u₁, rfl⟩ :=
    (PaperLib.QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).surjective v
  obtain ⟨u₂, rfl⟩ :=
    (PaperLib.QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).surjective w
  rw [traceAlternatingForm_eq_neg_traceSymplecticForm,
    traceAlternatingForm_eq_neg_traceSymplecticForm,
    PaperLib.Matrix.traceSymplecticForm_skew p u₁ u₂]

/-- Additivity of `traceAlternatingForm` in its second argument. -/
theorem traceAlternatingForm_add_right (p : ℕ) [Fact p.Prime] (F E : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    (J : Type*) [Fintype J] (v w₁ w₂ : J → E) :
    traceAlternatingForm p F E hEF hγ J v (w₁ + w₂) =
      traceAlternatingForm p F E hEF hγ J v w₁ +
        traceAlternatingForm p F E hEF hγ J v w₂ := by
  simp only [traceAlternatingForm_def, Pi.add_apply, map_add, mul_add, add_div,
    Finset.sum_add_distrib]

/-- Negation rule for `traceAlternatingForm` in its second argument. -/
theorem traceAlternatingForm_neg_right (p : ℕ) [Fact p.Prime] (F E : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    (J : Type*) [Fintype J] (v w : J → E) :
    traceAlternatingForm p F E hEF hγ J v (-w) =
      -traceAlternatingForm p F E hEF hγ J v w := by
  simp only [traceAlternatingForm_def, Pi.neg_apply, map_neg, mul_neg, neg_div,
    Finset.sum_neg_distrib]

end TraceAlternatingForm

end PaperLib.FiniteField

namespace PaperLib.AddSubgroup

open PaperLib.FiniteField PaperLib.QuantumInformation

section TraceAlternatingDual

/-- Orthogonal complement of an additive subgroup `C ≤ J → E` under
`PaperLib.FiniteField.traceAlternatingForm`. -/
noncomputable def traceAlternatingDual (p : ℕ) [Fact p.Prime] (F E : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    {J : Type*} [Fintype J] (C : AddSubgroup (J → E)) :
    AddSubgroup (J → E) where
  carrier := {w | ∀ v ∈ C, traceAlternatingForm p F E hEF hγ J v w = 0}
  zero_mem' := fun v _ ↦ by
    rw [traceAlternatingForm_def]
    simp
  add_mem' := fun hv₁ hv₂ v hv ↦ by
    rw [traceAlternatingForm_add_right, hv₁ v hv, hv₂ v hv, add_zero]
  neg_mem' := fun hv v hvC ↦ by
    rw [traceAlternatingForm_neg_right, hv v hvC, neg_zero]

/-- Membership criterion for `PaperLib.AddSubgroup.traceAlternatingDual`. -/
@[grind =]
theorem mem_traceAlternatingDual_iff (p : ℕ) [Fact p.Prime] (F E : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    {J : Type*} [Fintype J] (C : AddSubgroup (J → E)) (w : J → E) :
    w ∈ traceAlternatingDual p F E hEF hγ C ↔
      ∀ v ∈ C, traceAlternatingForm p F E hEF hγ J v w = 0 :=
  Iff.rfl

/-- Symplectic dual of `C` equals the preimage under `symplecticToQuadraticEquiv` of the
trace-alternating dual of the image of `C`. -/
theorem symplecticDual_eq_comap_traceAlternatingDual (p : ℕ) [Fact p.Prime] (F E : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    {J : Type*} [Fintype J] (C : AddSubgroup ((J → F) × (J → F))) :
    symplecticDual p C =
      (traceAlternatingDual p F E hEF hγ
        (C.map (symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.toAddMonoidHom)).comap
        (symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.toAddMonoidHom := by
  ext u₂
  have he : ∀ x,
      (symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.toAddMonoidHom x =
        symplecticToQuadraticEquiv F E hEF hγ J x :=
    fun _ ↦ rfl
  simp only [mem_symplecticDual_iff, _root_.AddSubgroup.mem_comap, he, mem_traceAlternatingDual_iff,
    _root_.AddSubgroup.mem_map, forall_exists_index, and_imp]
  constructor
  · rintro h _ u₁ hu₁ rfl
    rw [traceAlternatingForm_eq_neg_traceSymplecticForm, h u₁ hu₁, neg_zero]
  · intro h u₁ hu₁
    have h0 := h _ u₁ hu₁ rfl
    rw [traceAlternatingForm_eq_neg_traceSymplecticForm, neg_eq_zero] at h0
    exact h0

/-- Symplectic dual of the preimage of `D` under `symplecticToQuadraticEquiv` equals the preimage
of `traceAlternatingDual` of `D`. -/
theorem symplecticDual_comap_eq_comap_traceAlternatingDual (p : ℕ) [Fact p.Prime] (F E : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    {J : Type*} [Fintype J] (D : AddSubgroup (J → E)) :
    symplecticDual p
        (D.comap (symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.toAddMonoidHom) =
      (traceAlternatingDual p F E hEF hγ D).comap
        (symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.toAddMonoidHom := by
  rw [symplecticDual_eq_comap_traceAlternatingDual p F E hEF hγ
    (D.comap (symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.toAddMonoidHom),
    _root_.AddSubgroup.map_comap_eq_self_of_surjective
      (symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.surjective]

end TraceAlternatingDual

end PaperLib.AddSubgroup

namespace PaperLib.FiniteField

open _root_.FiniteField

section HermitianDualBridge

/-- For any `E`-linear code `D : Submodule E (J → E)`, its Hermitian dual
`RingEquiv.galoisDual (PaperLib.FiniteField.quadraticFrobenius F E).toRingEquiv D` has the exact
same carrier set as `PaperLib.AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup`. -/
theorem coe_galoisDual_eq_traceAlternatingDual (p : ℕ) [Fact p.Prime] (F E : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    {J : Type*} [Fintype J] (D : Submodule E (J → E)) :
    (RingEquiv.galoisDual (quadraticFrobenius F E).toRingEquiv D : Set (J → E)) =
      (PaperLib.AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup : Set (J → E)) := by
  let _ : Algebra (ZMod p) E := ((algebraMap F E).comp (algebraMap (ZMod p) F)).toAlgebra
  let _ : IsScalarTower (ZMod p) F E := IsScalarTower.of_algebraMap_eq' rfl
  set δ := γ ^ Fintype.card F - γ
  have hδ : δ ≠ 0 := quadraticFrobenius_sub_ne_zero F E hγ
  have htr_eq : ∀ v w : J → E,
      traceAlternatingForm p F E hEF hγ J v w =
        Algebra.trace (ZMod p) E ((∑ j : J, v j * quadraticFrobenius F E (w j)) / δ) := by
    intro v w
    rw [traceAlternatingForm_def]
    simp_rw [Algebra.trace_trace (R := ZMod p) (S := F) (T := E)]
    rw [← map_sum, ← Finset.sum_div]
  ext w
  simp only [SetLike.mem_coe, RingEquiv.mem_galoisDual,
    PaperLib.AddSubgroup.mem_traceAlternatingDual_iff, Submodule.mem_toAddSubgroup]
  change (∀ x ∈ D, ∑ i : J, x i * quadraticFrobenius F E (w i) = 0) ↔
    ∀ v ∈ D, traceAlternatingForm p F E hEF hγ J v w = 0
  constructor
  · intro hw v hv
    rw [htr_eq v w, hw v hv, zero_div, map_zero]
  · intro hw v hv
    refine (traceForm_nondegenerate (ZMod p) E).2
      (∑ j : J, v j * quadraticFrobenius F E (w j)) fun c ↦ ?_
    have hsmul : (c * δ) • v ∈ D := D.smul_mem (c * δ) hv
    have h0 := hw ((c * δ) • v) hsmul
    rw [htr_eq] at h0
    have hsum : (∑ j : J, ((c * δ) • v) j * quadraticFrobenius F E (w j)) / δ =
        c * ∑ j : J, v j * quadraticFrobenius F E (w j) := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [mul_div_assoc, mul_div_cancel_left₀ _ hδ]
    rw [hsum] at h0
    rw [Algebra.traceForm_apply]
    exact h0

/-- Additive-subgroup equality between the Hermitian dual `RingEquiv.galoisDual` and
`PaperLib.AddSubgroup.traceAlternatingDual` of an `E`-linear code `D`. -/
theorem toAddSubgroup_galoisDual_eq_traceAlternatingDual (p : ℕ) [Fact p.Prime] (F E : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    {J : Type*} [Fintype J] (D : Submodule E (J → E)) :
    (RingEquiv.galoisDual (quadraticFrobenius F E).toRingEquiv D).toAddSubgroup =
      PaperLib.AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup :=
  SetLike.coe_injective (coe_galoisDual_eq_traceAlternatingDual p F E hEF hγ D)

/-- An `E`-linear code `D` is Hermitian self-orthogonal if and only if its symplectic coordinate
preimage under `symplecticToQuadraticEquiv` is symplectically self-orthogonal. -/
theorem galoisDual_le_iff_symplecticCode_le_symplecticDual (p : ℕ) [Fact p.Prime] (F E : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    {J : Type*} [Fintype J] (D : Submodule E (J → E)) :
    D ≤ RingEquiv.galoisDual (quadraticFrobenius F E).toRingEquiv D ↔
      D.toAddSubgroup.comap
          (PaperLib.QuantumInformation.symplecticToQuadraticEquiv
            F E hEF hγ J).toAddEquiv.toAddMonoidHom ≤
        PaperLib.AddSubgroup.symplecticDual p
          (D.toAddSubgroup.comap
            (PaperLib.QuantumInformation.symplecticToQuadraticEquiv
              F E hEF hγ J).toAddEquiv.toAddMonoidHom) := by
  rw [PaperLib.AddSubgroup.symplecticDual_comap_eq_comap_traceAlternatingDual
      p F E hEF hγ D.toAddSubgroup,
    ← toAddSubgroup_galoisDual_eq_traceAlternatingDual p F E hEF hγ D]
  have hsurj : Function.Surjective
      (PaperLib.QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv :=
    (PaperLib.QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.surjective
  constructor
  · intro hle u hu
    exact hle hu
  · intro hle w hw
    obtain ⟨u, rfl⟩ := hsurj w
    exact hle hw

universe u

/-- Unconditional existence of a quadratic extension `E / F` in the same universe `Type u` with a
primitive element `γ ∉ F` over any finite field `F : Type u`. -/
theorem exists_quadraticExtension (F : Type u) [Field F] [Finite F] :
    ∃ (E : Type u) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
      Module.finrank F E = 2 ∧ ∃ γ : E, γ ∉ Set.range (algebraMap F E) := by
  classical
  let q := ringChar F
  have hq : Nat.Prime q := CharP.char_is_prime F q
  have : Fact q.Prime := ⟨hq⟩
  have : CharP F q := ringChar.charP F
  let f : Polynomial F := Polynomial.X ^ ((Nat.card F) ^ 2) - Polynomial.X
  let E : Type u := Polynomial.SplittingField f
  let _ : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  let E₀ := _root_.FiniteField.Extension F q 2
  let e : E₀ ≃ₐ[F] E := Polynomial.IsSplittingField.algEquiv E₀ f
  have hfinE : Module.finrank F E = 2 := by
    rw [← e.toLinearEquiv.finrank_eq, _root_.FiniteField.finrank_extension F q 2]
  have hnot_surj : ¬ Function.Surjective (algebraMap F E) := fun hsurj ↦ by
    have htop : Submodule.span F {(1 : E)} = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      obtain ⟨c, rfl⟩ := hsurj x
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have hle : Module.finrank F E ≤ 1 := by
      rw [← finrank_top F E, ← htop]
      exact (finrank_span_le_card _).trans (by simp)
    omega
  obtain ⟨γ, hγ⟩ : ∃ γ : E, γ ∉ Set.range (algebraMap F E) := by
    by_contra hall
    push Not at hall
    exact hnot_surj hall
  exact ⟨E, inferInstance, inferInstance, inferInstance, hfinE, γ, hγ⟩

end HermitianDualBridge

end PaperLib.FiniteField

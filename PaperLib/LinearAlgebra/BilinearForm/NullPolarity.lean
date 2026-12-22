module

public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian
public import PaperLib.LinearAlgebra.BilinearForm.Reflexive
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Null Polarities and the Alternating Bilinear Representation Theorem

This module formalizes abstract null polarities on vector spaces over arbitrary fields (including
characteristic `2`) and proves the bidirectional correspondence between null polarities and
nondegenerate alternating bilinear forms under standard Lean axioms.

1. **Null polarities (`LinearMap.BilinForm.IsNullPolarity`)**: maps
   `H : Submodule F V → Submodule F V` sending every one-dimensional subspace `X` to a hyperplane
   `H X` containing `X`, satisfying incidence symmetry `Y ≤ H X ↔ X ≤ H Y` and injectivity
   `H X = H Y → X = Y` on one-dimensional subspaces, with automatic finite-dimensionality and
   exclusion of dimension `1`.
2. **Orthogonality of nondegenerate alternating forms**: over any finite-dimensional `F`-vector
   space `V`, `B.orthogonal` is a null polarity whenever `B.IsAlt` and `B.Nondegenerate`; for
   `4 ≤ Module.finrank F V`, every hyperplane `B.orthogonal X` (`Module.finrank F X = 1`) is the
   union of the two-dimensional `B`-isotropic subspaces containing `X`, whereas at
   `Module.finrank F V = 2` no two-dimensional `B`-isotropic subspace exists.
3. **Null polarity representation theorem**: every null polarity `H` on `V` is realized on all
   one-dimensional subspaces as `B.orthogonal` for a nondegenerate alternating bilinear form
   `B : LinearMap.BilinForm F V`, proved by strong induction via hyperbolic plane splitting and
   relative scalar rigidity; consequently `Even (Module.finrank F V)`.
4. **Characteristic-`2` witnesses**: positive benchmark `symplecticFinFour (ZMod 2)` on
   `Fin 4 → ZMod 2` and non-existence benchmark on `Fin 3 → ZMod 2`.

## Main declarations

- **Null polarity predicate & basic API**: `LinearMap.BilinForm.IsNullPolarity`,
  `LinearMap.BilinForm.isNullPolarity_def`, `LinearMap.BilinForm.isNullPolarity_iff`,
  `LinearMap.BilinForm.IsNullPolarity.finrank_add_one`,
  `LinearMap.BilinForm.IsNullPolarity.le_self`, `LinearMap.BilinForm.IsNullPolarity.le_comm`,
  `LinearMap.BilinForm.IsNullPolarity.eq_of_eq`, `LinearMap.BilinForm.IsNullPolarity.congr`,
  `LinearMap.BilinForm.IsNullPolarity.finiteDimensional`,
  `LinearMap.BilinForm.IsNullPolarity.ne_one_finrank`.
- **Alternating forms & isotropic planes**:
  `LinearMap.BilinForm.IsAlt.isNullPolarity_orthogonal`,
  `LinearMap.BilinForm.IsAlt.isIsotropic_sup_iff_le_orthogonal`,
  `LinearMap.BilinForm.IsAlt.orthogonal_eq_biUnion_isotropic_planes`,
  `LinearMap.BilinForm.isEmpty_isotropic_planes_of_finrank_eq_two`,
  `LinearMap.BilinForm.nondegenerate_skewSymmFinTwo`.
- **Representation theorem & parity**:
  `LinearMap.BilinForm.exists_isAlt_nondegenerate_of_isNullPolarity`,
  `LinearMap.BilinForm.isNullPolarity_iff_exists_isAlt_nondegenerate`,
  `LinearMap.BilinForm.IsNullPolarity.even_finrank`.
- **Benchmarks**: `LinearMap.BilinForm.symplecticFinFour`,
  `LinearMap.BilinForm.isAlt_symplecticFinFour`,
  `LinearMap.BilinForm.nondegenerate_symplecticFinFour`,
  `LinearMap.BilinForm.isNullPolarity_orthogonal_symplecticFinFour`,
  `LinearMap.BilinForm.isNullPolarity_orthogonal_symplecticFinFour_zmod_two`,
  `LinearMap.BilinForm.exists_isNullPolarity_fin_four_zmod_two`,
  `LinearMap.BilinForm.not_exists_isNullPolarity_fin_three_zmod_two`.

## References

* Michael Braun, Dean Crnković, Maarten De Boeck, Vedrana Mikulić Crnković, Andrea Švob,
  *$q$-Analogs of strongly regular graphs*, arXiv:2105.14525 (2021) (source licensed under CC BY
  4.0).
-/

public section

universe u v

namespace LinearMap.BilinForm

open PaperLib.LinearMap.BilinForm

section Basic

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- A map `H : Submodule F V → Submodule F V` is a *null polarity* on `V` if on all
one-dimensional subspaces `X, Y : Submodule F V` (`Module.finrank F X = 1`,
`Module.finrank F Y = 1`):
1. `H X` has codimension `1` in the finite-dimensional sense
   `Module.finrank F (H X) + 1 = Module.finrank F V`;
2. `X ≤ H X` (nullity / self-incidence);
3. `Y ≤ H X ↔ X ≤ H Y` (polarity symmetry);
4. `H X = H Y → X = Y` (injectivity on one-dimensional subspaces). -/
def IsNullPolarity (H : Submodule F V → Submodule F V) : Prop :=
  (∀ X : Submodule F V, Module.finrank F X = 1 →
    Module.finrank F (H X) + 1 = Module.finrank F V) ∧
  (∀ X : Submodule F V, Module.finrank F X = 1 → X ≤ H X) ∧
  (∀ X Y : Submodule F V, Module.finrank F X = 1 → Module.finrank F Y = 1 →
    (Y ≤ H X ↔ X ≤ H Y)) ∧
  (∀ X Y : Submodule F V, Module.finrank F X = 1 → Module.finrank F Y = 1 →
    H X = H Y → X = Y)

/-- Explicit definition of `LinearMap.BilinForm.IsNullPolarity`. -/
theorem isNullPolarity_def (H : Submodule F V → Submodule F V) :
    IsNullPolarity H =
      ((∀ X : Submodule F V, Module.finrank F X = 1 →
        Module.finrank F (H X) + 1 = Module.finrank F V) ∧
      (∀ X : Submodule F V, Module.finrank F X = 1 → X ≤ H X) ∧
      (∀ X Y : Submodule F V, Module.finrank F X = 1 → Module.finrank F Y = 1 →
        (Y ≤ H X ↔ X ≤ H Y)) ∧
      (∀ X Y : Submodule F V, Module.finrank F X = 1 → Module.finrank F Y = 1 →
        H X = H Y → X = Y)) := by
  rfl

/-- Unfolding equivalence for `LinearMap.BilinForm.IsNullPolarity`. -/
@[simp, grind =] theorem isNullPolarity_iff {H : Submodule F V → Submodule F V} :
    IsNullPolarity H ↔
      (∀ X : Submodule F V, Module.finrank F X = 1 →
        Module.finrank F (H X) + 1 = Module.finrank F V) ∧
      (∀ X : Submodule F V, Module.finrank F X = 1 → X ≤ H X) ∧
      (∀ X Y : Submodule F V, Module.finrank F X = 1 → Module.finrank F Y = 1 →
        (Y ≤ H X ↔ X ≤ H Y)) ∧
      (∀ X Y : Submodule F V, Module.finrank F X = 1 → Module.finrank F Y = 1 →
        H X = H Y → X = Y) := by
  rfl

/-- Under a null polarity `H`, the image `H X` of every one-dimensional subspace `X` satisfies
`Module.finrank F (H X) + 1 = Module.finrank F V`. -/
theorem IsNullPolarity.finrank_add_one {H : Submodule F V → Submodule F V}
    (hH : IsNullPolarity H) {X : Submodule F V} (hX : Module.finrank F X = 1) :
    Module.finrank F (H X) + 1 = Module.finrank F V :=
  hH.1 X hX

/-- Under a null polarity `H`, every one-dimensional subspace `X` satisfies `X ≤ H X`. -/
theorem IsNullPolarity.le_self {H : Submodule F V → Submodule F V}
    (hH : IsNullPolarity H) {X : Submodule F V} (hX : Module.finrank F X = 1) :
    X ≤ H X :=
  hH.2.1 X hX

/-- Incidence symmetry of a null polarity `H` on one-dimensional subspaces: `Y ≤ H X ↔ X ≤ H Y`. -/
theorem IsNullPolarity.le_comm {H : Submodule F V → Submodule F V}
    (hH : IsNullPolarity H) {X Y : Submodule F V}
    (hX : Module.finrank F X = 1) (hY : Module.finrank F Y = 1) :
    Y ≤ H X ↔ X ≤ H Y :=
  hH.2.2.1 X Y hX hY

/-- Injectivity of a null polarity `H` on one-dimensional subspaces: `H X = H Y → X = Y`. -/
theorem IsNullPolarity.eq_of_eq {H : Submodule F V → Submodule F V}
    (hH : IsNullPolarity H) {X Y : Submodule F V}
    (hX : Module.finrank F X = 1) (hY : Module.finrank F Y = 1) (hXY : H X = H Y) :
    X = Y :=
  hH.2.2.2 X Y hX hY hXY

/-- `IsNullPolarity` depends only on the values of `H` at one-dimensional subspaces. -/
theorem IsNullPolarity.congr {H H' : Submodule F V → Submodule F V}
    (hH : IsNullPolarity H)
    (h : ∀ X : Submodule F V, Module.finrank F X = 1 → H X = H' X) :
    IsNullPolarity H' := by
  refine ⟨fun X hX ↦ h X hX ▸ hH.finrank_add_one hX,
    fun X hX ↦ h X hX ▸ hH.le_self hX,
    fun X Y hX hY ↦ ?_, fun X Y hX hY hXY ↦ ?_⟩
  · rw [← h X hX, ← h Y hY]; exact hH.le_comm hX hY
  · exact hH.eq_of_eq hX hY ((h X hX).trans (hXY.trans (h Y hY).symm))

/-- Any vector space carrying a null polarity is automatically finite-dimensional. -/
theorem IsNullPolarity.finiteDimensional {H : Submodule F V → Submodule F V}
    (hH : IsNullPolarity H) : FiniteDimensional F V := by
  rcases subsingleton_or_nontrivial V with hSub | hNontriv
  · exact inferInstance
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hdim := hH.finrank_add_one (finrank_span_singleton hv)
    exact Module.finite_of_finrank_pos (by omega)

/-- No one-dimensional vector space admits a null polarity (`Module.finrank F V ≠ 1`). -/
theorem IsNullPolarity.ne_one_finrank {H : Submodule F V → Submodule F V}
    (hH : IsNullPolarity H) : Module.finrank F V ≠ 1 := by
  intro h1
  have : FiniteDimensional F V := hH.finiteDimensional
  have htop : Module.finrank F (⊤ : Submodule F V) = 1 := by rw [finrank_top, h1]
  have h0 : Module.finrank F (H ⊤) = 0 := by
    have := hH.finrank_add_one htop
    omega
  have hbot : H ⊤ = ⊥ := Submodule.finrank_eq_zero.mp h0
  have htop_bot : (⊤ : Submodule F V) = ⊥ := le_bot_iff.mp (hbot ▸ hH.le_self htop)
  rw [← finrank_top, htop_bot, finrank_bot] at h1
  exact zero_ne_one h1

end Basic

section Forward

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

private lemma exists_span_singleton_of_finrank_eq_one {X : Submodule F V}
    (hX : Module.finrank F X = 1) : ∃ v : V, v ≠ 0 ∧ X = F ∙ v := by
  obtain ⟨⟨v, hvX⟩, hv0, hvspan⟩ := (finrank_eq_one_iff' (K := F) (V := X)).mp hX
  refine ⟨v, fun h0 ↦ hv0 (Subtype.ext h0),
    le_antisymm (fun x hx ↦ ?_) ((Submodule.span_singleton_le_iff_mem v X).mpr hvX)⟩
  obtain ⟨c, hc⟩ := hvspan ⟨x, hx⟩
  exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩

private lemma isIsotropic_of_finrank_eq_one {B : LinearMap.BilinForm F V} (hAlt : B.IsAlt)
    {X : Submodule F V} (hX : Module.finrank F X = 1) : IsIsotropic B X := by
  obtain ⟨v, -, rfl⟩ := exists_span_singleton_of_finrank_eq_one hX
  rw [isIsotropic_span_iff]
  rintro x ⟨rfl⟩ y ⟨rfl⟩
  exact hAlt v

/-- For an alternating bilinear form `B` and one-dimensional subspaces `X, Y : Submodule F V`,
`X ⊔ Y` is `B`-isotropic if and only if `Y ≤ B.orthogonal X`. -/
theorem IsAlt.isIsotropic_sup_iff_le_orthogonal {B : LinearMap.BilinForm F V} (hAlt : B.IsAlt)
    {X Y : Submodule F V} (hX : Module.finrank F X = 1) (hY : Module.finrank F Y = 1) :
    IsIsotropic B (X ⊔ Y) ↔ Y ≤ B.orthogonal X := by
  constructor
  · intro hIso y hy x hx
    exact isIsotropic_iff_forall.mp hIso x (Submodule.mem_sup_left hx)
      y (Submodule.mem_sup_right hy)
  · intro hYX
    rw [isIsotropic_iff_forall]
    intro u hu w hw
    rcases Submodule.mem_sup.mp hu with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
    rcases Submodule.mem_sup.mp hw with ⟨x₂, hx₂, y₂, hy₂, rfl⟩
    have hxIso := isIsotropic_iff_forall.mp (isIsotropic_of_finrank_eq_one hAlt hX)
    have hyIso := isIsotropic_iff_forall.mp (isIsotropic_of_finrank_eq_one hAlt hY)
    have hxy : B x₁ y₂ = 0 := hYX hy₂ x₁ hx₁
    have hyx : B y₁ x₂ = 0 := hAlt.isRefl x₂ y₁ (hYX hy₁ x₂ hx₂)
    simp [map_add, hxIso x₁ hx₁ x₂ hx₂, hyIso y₁ hy₁ y₂ hy₂, hxy, hyx]

/-- If `B : LinearMap.BilinForm F V` is alternating and nondegenerate on a finite-dimensional
`F`-vector space `V`, then `B.orthogonal` is a null polarity on `V`. -/
theorem IsAlt.isNullPolarity_orthogonal [FiniteDimensional F V]
    {B : LinearMap.BilinForm F V} (hAlt : B.IsAlt) (hNd : B.Nondegenerate) :
    IsNullPolarity B.orthogonal := by
  refine ⟨fun X hX ↦ ?_, fun X hX ↦ ?_, fun X Y _ _ ↦ ?_, fun X Y _ _ hXY ↦ ?_⟩
  · have h := B.finrank_add_finrank_orthogonal hAlt.isRefl X
    rw [B.orthogonal_top_eq_bot hNd, inf_bot_eq, finrank_bot, add_zero, hX, add_comm] at h
    exact h
  · exact isIsotropic_iff_le.mp (isIsotropic_of_finrank_eq_one hAlt hX)
  · constructor
    · intro hYX x hx y hy
      exact hAlt.isRefl x y (hYX hy x hx)
    · intro hXY y hy x hx
      exact hAlt.isRefl y x (hXY hx y hy)
  · rw [← B.orthogonal_orthogonal hNd hAlt.isRefl X, ← B.orthogonal_orthogonal hNd hAlt.isRefl Y,
      hXY]

/-- For a nondegenerate alternating bilinear form `B` on a space of dimension at least `4`, the
orthogonal hyperplane `B.orthogonal X` of any one-dimensional subspace `X` is the union of all
two-dimensional `B`-isotropic subspaces `P` containing `X`. -/
theorem IsAlt.orthogonal_eq_biUnion_isotropic_planes
    {B : LinearMap.BilinForm F V} (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    (hdim : 4 ≤ Module.finrank F V) {X : Submodule F V} (hX : Module.finrank F X = 1) :
    (B.orthogonal X : Set V) =
      ⋃ (P : Submodule F V) (_ : Module.finrank F P = 2 ∧ IsIsotropic B P ∧ X ≤ P),
        (P : Set V) := by
  have : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have hNP := hAlt.isNullPolarity_orthogonal hNd
  ext w
  simp only [SetLike.mem_coe, Set.mem_iUnion]
  constructor
  · intro hw
    have hfinOrth : 3 ≤ Module.finrank F (B.orthogonal X) := by
      have := hNP.finrank_add_one hX
      omega
    have hnotle : ¬ B.orthogonal X ≤ X := fun hle ↦ by
      have := Submodule.finrank_mono hle
      omega
    obtain ⟨u₀, hu₀_orth, hu₀_not⟩ := Set.not_subset.mp hnotle
    have hex : ∃ u : V, u ∈ B.orthogonal X ∧ u ∉ X ∧ w ∈ X ⊔ (F ∙ u) := by
      by_cases hwX : w ∈ X
      · exact ⟨u₀, hu₀_orth, hu₀_not, Submodule.mem_sup_left hwX⟩
      · exact ⟨w, hw, hwX, Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)⟩
    obtain ⟨u, hu_orth, hu_not, hwP⟩ := hex
    have hu0 : u ≠ 0 := fun h0 ↦ hu_not (h0 ▸ X.zero_mem)
    have hu1 : Module.finrank F (F ∙ u) = 1 := finrank_span_singleton hu0
    have hinf : X ⊓ (F ∙ u) = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      rcases Submodule.mem_span_singleton.mp hy.2 with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd (by simpa [hc] using X.smul_mem c⁻¹ hy.1) hu_not
    have hP2 : Module.finrank F ↥(X ⊔ (F ∙ u)) = 2 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq X (F ∙ u)
      rw [hinf, finrank_bot, add_zero, hX, hu1] at hsup
      exact hsup
    have hPiso : IsIsotropic B (X ⊔ (F ∙ u)) :=
      (hAlt.isIsotropic_sup_iff_le_orthogonal hX hu1).mpr
        ((Submodule.span_singleton_le_iff_mem u (B.orthogonal X)).mpr hu_orth)
    exact ⟨X ⊔ (F ∙ u), ⟨hP2, hPiso, le_sup_left⟩, hwP⟩
  · rintro ⟨P, ⟨-, hPiso, hXP⟩, hwP⟩
    exact B.orthogonal_le hXP (isIsotropic_iff_le.mp hPiso hwP)

/-- Dimension-`2` sharpness: for a nondegenerate bilinear form `B` on a two-dimensional vector
space `V`, there are no two-dimensional `B`-isotropic subspaces. -/
theorem isEmpty_isotropic_planes_of_finrank_eq_two
    {B : LinearMap.BilinForm F V} (hNd : B.Nondegenerate) (hdim : Module.finrank F V = 2) :
    {P : Submodule F V | Module.finrank F P = 2 ∧ IsIsotropic B P} = ∅ := by
  have : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  ext P
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hP2, hPiso⟩
  have hPtop : P = ⊤ := Submodule.eq_top_of_finrank_eq (hP2.trans hdim.symm)
  rw [hPtop, isIsotropic_iff_le, B.orthogonal_top_eq_bot hNd] at hPiso
  have htop_bot : (⊤ : Submodule F V) = ⊥ := le_bot_iff.mp hPiso
  rw [← finrank_top, htop_bot, finrank_bot] at hdim
  exact absurd hdim (by decide)

end Forward

/-- Over any field `F`, the standard two-dimensional alternating form `skewSymmFinTwo F` on
`Fin 2 → F` is nondegenerate. -/
theorem nondegenerate_skewSymmFinTwo (F : Type u) [Field F] :
    (skewSymmFinTwo F).Nondegenerate := by
  constructor
  · intro x hx
    have h0 : x 0 = 0 := by simpa using hx ![0, 1]
    have h1 : x 1 = 0 := by simpa using hx ![1, 0]
    ext i; fin_cases i <;> assumption
  · intro y hy
    have h0 : y 0 = 0 := by simpa using hy ![0, 1]
    have h1 : y 1 = 0 := by simpa using hy ![1, 0]
    ext i; fin_cases i <;> assumption

section Representation

variable {F : Type u} [Field F]

private lemma IsNullPolarity.mem_self {V : Type v} [AddCommGroup V] [Module F V]
    {H : Submodule F V → Submodule F V} (hH : IsNullPolarity H) {x : V} (hx : x ≠ 0) :
    x ∈ H (F ∙ x) :=
  hH.le_self (finrank_span_singleton hx) (Submodule.mem_span_singleton_self x)

private lemma IsNullPolarity.mem_comm {V : Type v} [AddCommGroup V] [Module F V]
    {H : Submodule F V → Submodule F V} (hH : IsNullPolarity H)
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    y ∈ H (F ∙ x) ↔ x ∈ H (F ∙ y) := by
  rw [← Submodule.span_singleton_le_iff_mem y, ← Submodule.span_singleton_le_iff_mem x]
  exact hH.le_comm (finrank_span_singleton hx) (finrank_span_singleton hy)

private lemma exists_notMem_of_ne_top {V : Type v} [AddCommGroup V] [Module F V]
    {W : Submodule F V} (hW : W ≠ ⊤) : ∃ x : V, x ∉ W := by
  by_contra! h
  exact hW (Submodule.eq_top_iff'.mpr h)

private lemma mem_orthogonal_span_singleton_iff {M : Type*} [AddCommGroup M] [Module F M]
    {B : LinearMap.BilinForm F M} {v w : M} :
    w ∈ B.orthogonal (F ∙ v) ↔ B v w = 0 := by
  constructor
  · exact fun hw ↦ hw v (Submodule.mem_span_singleton_self v)
  · intro hvw y hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    simp [hvw]

private lemma isAlt_prod {M₁ M₂ : Type*} [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂] {B₁ : LinearMap.BilinForm F M₁}
    {B₂ : LinearMap.BilinForm F M₂} (h₁ : B₁.IsAlt) (h₂ : B₂.IsAlt) :
    (B₁.prod B₂).IsAlt := fun p ↦ by
  simp [prod_apply, h₁ p.1, h₂ p.2]

private lemma isAlt_congr {M₁ M₂ : Type*} [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂] {B : LinearMap.BilinForm F M₁} (hB : B.IsAlt)
    (e : M₁ ≃ₗ[F] M₂) : (B.congr e).IsAlt := fun x ↦ by
  simp [congr_apply, hB (e.symm x)]

private lemma nondegenerate_smul {M : Type*} [AddCommGroup M] [Module F M]
    {B : LinearMap.BilinForm F M} (hNd : B.Nondegenerate) {c : F} (hc : c ≠ 0) :
    (c • B).Nondegenerate := by
  constructor
  · intro x hx
    exact hNd.1 x fun y ↦ (mul_eq_zero.mp (by simpa using hx y)).resolve_left hc
  · intro y hy
    exact hNd.2 y fun x ↦ (mul_eq_zero.mp (by simpa using hy x)).resolve_left hc

private lemma coeff_zero_of_mem_inf_hyperplanes {V : Type v} [AddCommGroup V] [Module F V]
    {H : Submodule F V → Submodule F V} (hH : IsNullPolarity H)
    {e₁ e₂ : V} (he₁ : e₁ ≠ 0) (he₂ : e₂ ∉ H (F ∙ e₁))
    {a b : F} (hmem : a • e₁ + b • e₂ ∈ H (F ∙ e₁) ⊓ H (F ∙ e₂)) :
    a = 0 ∧ b = 0 := by
  have he₂0 : e₂ ≠ 0 := fun h0 ↦ he₂ (h0 ▸ (H (F ∙ e₁)).zero_mem)
  have he₁_not : e₁ ∉ H (F ∙ e₂) := fun h12 ↦ he₂ ((hH.mem_comm he₁ he₂0).mpr h12)
  have hb_mem : b • e₂ ∈ H (F ∙ e₁) := by
    simpa using (H (F ∙ e₁)).sub_mem hmem.1 ((H (F ∙ e₁)).smul_mem a (hH.mem_self he₁))
  have hb : b = 0 := by
    by_contra hb0
    exact he₂ (by simpa [hb0] using (H (F ∙ e₁)).smul_mem b⁻¹ hb_mem)
  have ha_mem : a • e₁ ∈ H (F ∙ e₂) := by simpa [hb] using hmem.2
  have ha : a = 0 := by
    by_contra ha0
    exact he₁_not (by simpa [ha0] using (H (F ∙ e₂)).smul_mem a⁻¹ ha_mem)
  exact ⟨ha, hb⟩

private lemma split_hyperbolic_plane {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {H : Submodule F V → Submodule F V} (hH : IsNullPolarity H)
    {m : ℕ} (hdim : Module.finrank F V = m + 2) :
    ∃ (e₁ e₂ : V), e₁ ≠ 0 ∧ e₂ ∉ H (F ∙ e₁) ∧
      Module.finrank F ↥((F ∙ e₁) ⊔ (F ∙ e₂)) = 2 ∧
      Module.finrank F ↥(H (F ∙ e₁) ⊓ H (F ∙ e₂)) = m ∧
      ((F ∙ e₁) ⊔ (F ∙ e₂)) ⊓ (H (F ∙ e₁) ⊓ H (F ∙ e₂)) = ⊥ ∧
      ((F ∙ e₁) ⊔ (F ∙ e₂)) ⊔ (H (F ∙ e₁) ⊓ H (F ∙ e₂)) = ⊤ := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  obtain ⟨e₁, he₁⟩ := exists_ne (0 : V)
  have hX₁ : Module.finrank F (F ∙ e₁) = 1 := finrank_span_singleton he₁
  have hHX₁ : Module.finrank F (H (F ∙ e₁)) = m + 1 := by
    have := hH.finrank_add_one hX₁
    omega
  have hne_top : H (F ∙ e₁) ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, hdim] at hHX₁
    omega
  obtain ⟨e₂, he₂⟩ := exists_notMem_of_ne_top hne_top
  have he₂0 : e₂ ≠ 0 := fun h0 ↦ he₂ (h0 ▸ (H (F ∙ e₁)).zero_mem)
  have hX₂ : Module.finrank F (F ∙ e₂) = 1 := finrank_span_singleton he₂0
  have hHX₂ : Module.finrank F (H (F ∙ e₂)) = m + 1 := by
    have := hH.finrank_add_one hX₂
    omega
  have he₁_not : e₁ ∉ H (F ∙ e₂) := fun h12 ↦ he₂ ((hH.mem_comm he₁ he₂0).mpr h12)
  set P : Submodule F V := (F ∙ e₁) ⊔ (F ∙ e₂)
  set U : Submodule F V := H (F ∙ e₁) ⊓ H (F ∙ e₂)
  have hX₁X₂_inf : (F ∙ e₁) ⊓ (F ∙ e₂) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rcases Submodule.mem_span_singleton.mp hv.1 with ⟨a, rfl⟩
    by_cases ha : a = 0
    · simp [ha]
    · have he₁_X₂ : e₁ ∈ F ∙ e₂ := by simpa [ha] using (F ∙ e₂).smul_mem a⁻¹ hv.2
      exact absurd (hH.le_self hX₂ he₁_X₂) he₁_not
  have hP2 : Module.finrank F P = 2 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ e₁) (F ∙ e₂)
    rw [hX₁X₂_inf, finrank_bot, add_zero, hX₁, hX₂] at hsup
    exact hsup
  have hPU_inf : P ⊓ U = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rcases Submodule.mem_sup.mp hv.1 with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv₁ with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv₂ with ⟨b, rfl⟩
    obtain ⟨rfl, rfl⟩ := coeff_zero_of_mem_inf_hyperplanes hH he₁ he₂ hv.2
    simp
  have hlt : H (F ∙ e₁) < H (F ∙ e₁) ⊔ H (F ∙ e₂) :=
    lt_of_le_of_ne le_sup_left fun heq ↦
      he₂ (heq ▸ Submodule.mem_sup_right (hH.mem_self he₂0))
  have hsupH : Module.finrank F ↥(H (F ∙ e₁) ⊔ H (F ∙ e₂)) = m + 2 := by
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := Submodule.finrank_le (H (F ∙ e₁) ⊔ H (F ∙ e₂))
    omega
  have hUm : Module.finrank F U = m := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (H (F ∙ e₁)) (H (F ∙ e₂))
    rw [hsupH, hHX₁, hHX₂] at h
    change (m + 2) + Module.finrank F U = (m + 1) + (m + 1) at h
    omega
  have hPU_sup : P ⊔ U = ⊤ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P U
    rw [hPU_inf, finrank_bot, add_zero, hP2, hUm] at h
    exact Submodule.eq_top_of_finrank_eq (by omega)
  exact ⟨e₁, e₂, he₁, he₂, hP2, hUm, hPU_inf, hPU_sup⟩

private noncomputable def coordEquiv {V : Type v} [AddCommGroup V] [Module F V]
    {H : Submodule F V → Submodule F V} (hH : IsNullPolarity H)
    {e₁ e₂ : V} (he₁ : e₁ ≠ 0) (he₂ : e₂ ∉ H (F ∙ e₁))
    {U : Submodule F V} (hU : U = H (F ∙ e₁) ⊓ H (F ∙ e₂))
    (hPU_sup : ((F ∙ e₁) ⊔ (F ∙ e₂)) ⊔ U = ⊤) :
    ((Fin 2 → F) × U) ≃ₗ[F] V :=
  LinearEquiv.ofBijective
    { toFun := fun p ↦ p.1 0 • e₁ + p.1 1 • e₂ + (p.2 : V)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Submodule.coe_add]
        abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
          Submodule.coe_smul, RingHom.id_apply, smul_add] }
    ⟨fun p q hpq ↦ by
      change p.1 0 • e₁ + p.1 1 • e₂ + (p.2 : V) = q.1 0 • e₁ + q.1 1 • e₂ + (q.2 : V) at hpq
      have hdiff : (p.1 0 - q.1 0) • e₁ + (p.1 1 - q.1 1) • e₂ = ((q.2 - p.2 : U) : V) := by
        calc (p.1 0 - q.1 0) • e₁ + (p.1 1 - q.1 1) • e₂
            = (p.1 0 • e₁ + p.1 1 • e₂ + (p.2 : V)) -
              (q.1 0 • e₁ + q.1 1 • e₂ + (q.2 : V)) + ((q.2 : V) - (p.2 : V)) := by
                simp [sub_smul]; abel
          _ = ((q.2 - p.2 : U) : V) := by rw [hpq, sub_self, zero_add, Submodule.coe_sub]
      have hmem : (p.1 0 - q.1 0) • e₁ + (p.1 1 - q.1 1) • e₂ ∈ H (F ∙ e₁) ⊓ H (F ∙ e₂) := by
        rw [hdiff, ← hU]; exact (q.2 - p.2).property
      obtain ⟨h0, h1⟩ := coeff_zero_of_mem_inf_hyperplanes hH he₁ he₂ hmem
      have hc : p.1 = q.1 := by
        ext i; fin_cases i
        · exact sub_eq_zero.mp h0
        · exact sub_eq_zero.mp h1
      have hu : p.2 = q.2 := by
        apply Subtype.ext
        have : ((q.2 - p.2 : U) : V) = 0 := by rw [← hdiff, h0, h1, zero_smul, zero_smul, add_zero]
        exact (sub_eq_zero.mp (by simpa [Submodule.coe_sub] using this)).symm
      exact Prod.ext hc hu,
    fun v ↦ by
      have hv : v ∈ ((F ∙ e₁) ⊔ (F ∙ e₂)) ⊔ U := hPU_sup ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hv with ⟨p, hp, u, hu, rfl⟩
      rcases Submodule.mem_sup.mp hp with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hv₁ with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hv₂ with ⟨b, rfl⟩
      exact ⟨(![a, b], ⟨u, hu⟩), rfl⟩⟩

private lemma coordEquiv_apply {V : Type v} [AddCommGroup V] [Module F V]
    {H : Submodule F V → Submodule F V} (hH : IsNullPolarity H)
    {e₁ e₂ : V} (he₁ : e₁ ≠ 0) (he₂ : e₂ ∉ H (F ∙ e₁))
    {U : Submodule F V} (hU : U = H (F ∙ e₁) ⊓ H (F ∙ e₂))
    (hPU_sup : ((F ∙ e₁) ⊔ (F ∙ e₂)) ⊔ U = ⊤) (p : (Fin 2 → F) × U) :
    coordEquiv hH he₁ he₂ hU hPU_sup p = p.1 0 • e₁ + p.1 1 • e₂ + (p.2 : V) := rfl

private lemma restrict_subspace_isNullPolarity {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {H : Submodule F V → Submodule F V} (hH : IsNullPolarity H)
    {m : ℕ} (hdim : Module.finrank F V = m + 2)
    {e₁ e₂ : V} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0)
    {U : Submodule F V} (hU : U = H (F ∙ e₁) ⊓ H (F ∙ e₂))
    (hP2 : Module.finrank F ↥((F ∙ e₁) ⊔ (F ∙ e₂)) = 2)
    (hUm : Module.finrank F U = m)
    (hPU_inf : ((F ∙ e₁) ⊔ (F ∙ e₂)) ⊓ U = ⊥)
    (hPU_sup : ((F ∙ e₁) ⊔ (F ∙ e₂)) ⊔ U = ⊤) :
    IsNullPolarity (fun Y : Submodule F U ↦ (H (Y.map U.subtype)).comap U.subtype) ∧
    ∀ Y : Submodule F U, Module.finrank F Y = 1 →
      H (Y.map U.subtype) =
        ((F ∙ e₁) ⊔ (F ∙ e₂)) ⊔ ((H (Y.map U.subtype)).comap U.subtype).map U.subtype := by
  set P : Submodule F V := (F ∙ e₁) ⊔ (F ∙ e₂)
  set H_U : Submodule F U → Submodule F U := fun Y ↦ (H (Y.map U.subtype)).comap U.subtype
  have hX₁ : Module.finrank F (F ∙ e₁) = 1 := finrank_span_singleton he₁
  have hX₂ : Module.finrank F (F ∙ e₂) = 1 := finrank_span_singleton he₂
  have hfin_map : ∀ Y : Submodule F U, Module.finrank F (Y.map U.subtype) = Module.finrank F Y :=
    fun Y ↦ LinearEquiv.finrank_eq (Y.equivMapOfInjective U.subtype U.subtype_injective).symm
  have hmap_HU : ∀ Y : Submodule F U, (H_U Y).map U.subtype = H (Y.map U.subtype) ⊓ U := by
    intro Y; ext x; simp [H_U, and_comm]
  have hdecomp : ∀ Y : Submodule F U, Module.finrank F Y = 1 →
      H (Y.map U.subtype) = P ⊔ (H_U Y).map U.subtype := by
    intro Y hY
    have hY' : Module.finrank F (Y.map U.subtype) = 1 := (hfin_map Y).trans hY
    have hYU : Y.map U.subtype ≤ H (F ∙ e₁) ⊓ H (F ∙ e₂) := hU ▸ Submodule.map_subtype_le U Y
    have hX₁Y : F ∙ e₁ ≤ H (Y.map U.subtype) :=
      (hH.le_comm hX₁ hY').mp (hYU.trans inf_le_left)
    have hX₂Y : F ∙ e₂ ≤ H (Y.map U.subtype) :=
      (hH.le_comm hX₂ hY').mp (hYU.trans inf_le_right)
    have hPY : P ≤ H (Y.map U.subtype) := sup_le hX₁Y hX₂Y
    rw [hmap_HU Y]
    apply le_antisymm
    · intro v hv
      have hvtop : v ∈ P ⊔ U := hPU_sup ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hvtop with ⟨p, hp, u, hu, rfl⟩
      have huH : u ∈ H (Y.map U.subtype) := by
        simpa using (H (Y.map U.subtype)).sub_mem hv (hPY hp)
      exact Submodule.mem_sup.mpr ⟨p, hp, u, ⟨huH, hu⟩, rfl⟩
    · exact sup_le hPY inf_le_left
  refine ⟨⟨fun Y hY ↦ ?_, fun Y hY ↦ ?_, fun Y₁ Y₂ hY₁ hY₂ ↦ ?_, fun Y₁ Y₂ hY₁ hY₂ hEq ↦ ?_⟩,
    hdecomp⟩
  · have hY' : Module.finrank F (Y.map U.subtype) = 1 := (hfin_map Y).trans hY
    have hHY' : Module.finrank F (H (Y.map U.subtype)) + 1 = m + 2 :=
      (hH.finrank_add_one hY').trans hdim
    have hinf0 : P ⊓ (H_U Y).map U.subtype = ⊥ := by
      rw [eq_bot_iff, hmap_HU Y]
      exact fun x hx ↦ hPU_inf ▸ ⟨hx.1, hx.2.2⟩
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq P ((H_U Y).map U.subtype)
    rw [← hdecomp Y hY, hinf0, finrank_bot, add_zero, hP2, hfin_map (H_U Y)] at hsup
    omega
  · rw [← Submodule.map_le_iff_le_comap]
    exact hH.le_self ((hfin_map Y).trans hY)
  · simp only [H_U, ← Submodule.map_le_iff_le_comap]
    exact hH.le_comm ((hfin_map Y₁).trans hY₁) ((hfin_map Y₂).trans hY₂)
  · have hY₁' : Module.finrank F (Y₁.map U.subtype) = 1 := (hfin_map Y₁).trans hY₁
    have hY₂' : Module.finrank F (Y₂.map U.subtype) = 1 := (hfin_map Y₂).trans hY₂
    have hHeq : H (Y₁.map U.subtype) = H (Y₂.map U.subtype) := by
      rw [hdecomp Y₁ hY₁, hdecomp Y₂ hY₂, hEq]
    exact Submodule.map_injective_of_injective U.subtype_injective (hH.eq_of_eq hY₁' hY₂' hHeq)

private lemma exists_pointwise_scalar {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {H : Submodule F V → Submodule F V} (hH : IsNullPolarity H)
    {e₁ e₂ : V} (he₁ : e₁ ≠ 0) (he₂ : e₂ ∉ H (F ∙ e₁))
    {U : Submodule F V} (hU : U = H (F ∙ e₁) ⊓ H (F ∙ e₂))
    {B_U : LinearMap.BilinForm F U} (hBU_alt : B_U.IsAlt) (hBU_nd : B_U.Nondegenerate)
    (hU_mem : ∀ (u x : U), u ≠ 0 → ∀ a b : F,
      a • e₁ + b • e₂ + (x : V) ∈ H (F ∙ (u : V)) ↔ B_U u x = 0)
    {u : U} (hu : u ≠ 0) (he₁u_ne : e₁ + (u : V) ≠ 0) :
    ∃ α : F, α ≠ 0 ∧ ∀ (a b : F) (x : U),
      a • e₁ + b • e₂ + (x : V) ∈ H (F ∙ (e₁ + (u : V))) ↔ b + α * B_U u x = 0 := by
  have he₂0 : e₂ ≠ 0 := fun h0 ↦ he₂ (h0 ▸ (H (F ∙ e₁)).zero_mem)
  have he₁_not : e₁ ∉ H (F ∙ e₂) := fun h12 ↦ he₂ ((hH.mem_comm he₁ he₂0).mpr h12)
  set X_u : Submodule F V := F ∙ (e₁ + (u : V))
  have hXu : Module.finrank F X_u = 1 := finrank_span_singleton he₁u_ne
  have hu_mem : (u : V) ∈ H (F ∙ e₁) ⊓ H (F ∙ e₂) := by rw [← hU]; exact u.property
  have he₁_in : e₁ ∈ H X_u :=
    (hH.mem_comm he₁u_ne he₁).mpr ((H (F ∙ e₁)).add_mem (hH.mem_self he₁) hu_mem.1)
  have he₂_notin : e₂ ∉ H X_u := fun he₂_in ↦ by
    have he₁u_HX₂ : e₁ + (u : V) ∈ H (F ∙ e₂) := (hH.mem_comm he₁u_ne he₂0).mp he₂_in
    exact he₁_not (by simpa using (H (F ∙ e₂)).sub_mem he₁u_HX₂ hu_mem.2)
  have hw_mem : ∀ w : U, (w : V) ∈ H X_u ↔ B_U u w = 0 := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp [(H X_u).zero_mem]
    · have hwV : (w : V) ≠ 0 := Submodule.coe_eq_zero.not.mpr hw
      rw [hH.mem_comm he₁u_ne hwV]
      have h10 := hU_mem w u hw 1 0
      simp only [one_smul, zero_smul, add_zero] at h10
      rw [h10]
      exact ⟨hBU_alt.isRefl w u, hBU_alt.isRefl u w⟩
  have hsup_top : H X_u ⊔ (F ∙ e₂) = ⊤ := by
    have hlt : H X_u < H X_u ⊔ (F ∙ e₂) :=
      lt_of_le_of_ne le_sup_left fun heq ↦
        he₂_notin (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self e₂))
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := Submodule.finrank_le (H X_u ⊔ (F ∙ e₂))
    have h3 := hH.finrank_add_one hXu
    exact Submodule.eq_top_of_finrank_eq (by omega)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : U, B_U u v₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (hBU_nd.1 u h)
  set v : U := (B_U u v₀)⁻¹ • v₀
  have hBuv : B_U u v = 1 := by simp [v, inv_mul_cancel₀ hv₀]
  have hv_top : (v : V) ∈ H X_u ⊔ (F ∙ e₂) := hsup_top ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp hv_top with ⟨h, hh, q, hq, hv_eq⟩
  rcases Submodule.mem_span_singleton.mp hq with ⟨α, rfl⟩
  have hh_mem : -(α • e₂) + (v : V) ∈ H X_u := by
    have : -(α • e₂) + (v : V) = h := by rw [← hv_eq]; abel
    exact this ▸ hh
  have hα0 : α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul, neg_zero, zero_add, hw_mem v, hBuv] at hh_mem
    exact one_ne_zero hh_mem
  refine ⟨α, hα0, fun a b x ↦ ?_⟩
  set x' : U := x - B_U u x • v
  have hx'_mem : (x' : V) ∈ H X_u := by
    rw [hw_mem]
    simp [x', map_sub, map_smul, hBuv]
  have hbase : a • e₁ + B_U u x • (-(α • e₂) + (v : V)) + (x' : V) ∈ H X_u :=
    (H X_u).add_mem ((H X_u).add_mem ((H X_u).smul_mem a he₁_in)
      ((H X_u).smul_mem (B_U u x) hh_mem)) hx'_mem
  have hident : a • e₁ + b • e₂ + (x : V) =
      (a • e₁ + B_U u x • (-(α • e₂) + (v : V)) + (x' : V)) +
        (b + α * B_U u x) • e₂ := by
    simp only [x', Submodule.coe_sub, Submodule.coe_smul, smul_add, smul_neg, add_smul,
      mul_comm α, mul_smul]
    abel
  rw [hident, (H X_u).add_mem_iff_right hbase]
  constructor
  · intro hsmul
    by_contra hne
    exact he₂_notin (by simpa [hne] using (H X_u).smul_mem (b + α * B_U u x)⁻¹ hsmul)
  · intro hzero
    simp [hzero]

private lemma exists_relative_scalar {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {H : Submodule F V → Submodule F V} (hH : IsNullPolarity H)
    {e₁ e₂ : V} (he₁ : e₁ ≠ 0) (he₂ : e₂ ∉ H (F ∙ e₁))
    {U : Submodule F V} (hU : U = H (F ∙ e₁) ⊓ H (F ∙ e₂))
    (hPU_sup : ((F ∙ e₁) ⊔ (F ∙ e₂)) ⊔ U = ⊤)
    (hUdim : 2 ≤ Module.finrank F U)
    {B_U : LinearMap.BilinForm F U} (hBU_alt : B_U.IsAlt) (hBU_nd : B_U.Nondegenerate)
    (hU_mem : ∀ (u x : U), u ≠ 0 → ∀ a b : F,
      a • e₁ + b • e₂ + (x : V) ∈ H (F ∙ (u : V)) ↔ B_U u x = 0) :
    ∃ α₀ : F, α₀ ≠ 0 ∧ ∀ (u : U), u ≠ 0 → ∀ (a b : F) (x : U),
      a • e₁ + b • e₂ + (x : V) ∈ H (F ∙ (e₁ + (u : V))) ↔ b + α₀ * B_U u x = 0 := by
  set Φ := coordEquiv hH he₁ he₂ hU hPU_sup
  have he₁u_ne_of : ∀ u : U, e₁ + (u : V) ≠ 0 := fun u h0 ↦ by
    have hΦ : Φ (![1, 0], u) = Φ 0 := by
      rw [map_zero, ← h0, coordEquiv_apply]
      simp
    have h10 : (![1, 0] : Fin 2 → F) = 0 := congrArg Prod.fst (Φ.injective hΦ)
    exact one_ne_zero (congrFun h10 0)
  have hpointwise : ∀ u : U, u ≠ 0 → ∃ α : F, α ≠ 0 ∧ ∀ (a b : F) (x : U),
      a • e₁ + b • e₂ + (x : V) ∈ H (F ∙ (e₁ + (u : V))) ↔ b + α * B_U u x = 0 :=
    fun u hu ↦ exists_pointwise_scalar hH he₁ he₂ hU hBU_alt hBU_nd hU_mem hu (he₁u_ne_of u)
  have hindep_eq : ∀ {u₁ u₂ : U} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
      (hneq : (F ∙ u₁ : Submodule F U) ≠ F ∙ u₂) {α₁ α₂ : F}
      (h₁ : ∀ (a b : F) (x : U),
        a • e₁ + b • e₂ + (x : V) ∈ H (F ∙ (e₁ + (u₁ : V))) ↔ b + α₁ * B_U u₁ x = 0)
      (h₂ : ∀ (a b : F) (x : U),
        a • e₁ + b • e₂ + (x : V) ∈ H (F ∙ (e₁ + (u₂ : V))) ↔ b + α₂ * B_U u₂ x = 0),
      α₁ = α₂ := by
    intro u₁ u₂ hu₁ hu₂ hneq α₁ α₂ h₁ h₂
    have hdiff_ne : u₁ - u₂ ≠ 0 := fun h0 ↦ hneq (by rw [sub_eq_zero.mp h0])
    have hspan_diff : (F ∙ (u₁ - u₂) : Submodule F U) ≠ F ∙ u₁ := fun heq ↦ by
      have hmem : u₁ - u₂ ∈ (F ∙ u₁ : Submodule F U) :=
        heq ▸ Submodule.mem_span_singleton_self (u₁ - u₂)
      have hu₂_mem : u₂ ∈ (F ∙ u₁ : Submodule F U) := by
        simpa using (F ∙ u₁ : Submodule F U).sub_mem (Submodule.mem_span_singleton_self u₁) hmem
      have hle : (F ∙ u₂ : Submodule F U) ≤ F ∙ u₁ :=
        (Submodule.span_singleton_le_iff_mem u₂ (F ∙ u₁)).mpr hu₂_mem
      have hreq := Submodule.eq_of_le_of_finrank_eq hle
        ((finrank_span_singleton hu₂).trans (finrank_span_singleton hu₁).symm)
      exact hneq hreq.symm
    have hBU_np := hBU_alt.isNullPolarity_orthogonal hBU_nd
    have horth_not_le : ¬ B_U.orthogonal (F ∙ (u₁ - u₂)) ≤ B_U.orthogonal (F ∙ u₁) := fun hle ↦ by
      have hd₁ := hBU_np.finrank_add_one (finrank_span_singleton hdiff_ne)
      have hd₂ := hBU_np.finrank_add_one (finrank_span_singleton hu₁)
      have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
      exact hspan_diff (hBU_np.eq_of_eq (finrank_span_singleton hdiff_ne)
        (finrank_span_singleton hu₁) heq)
    obtain ⟨x, hx_diff, hx_not⟩ := Set.not_subset.mp horth_not_le
    have hBdiff : B_U (u₁ - u₂) x = 0 := mem_orthogonal_span_singleton_iff.mp hx_diff
    have hBu_eq : B_U u₁ x = B_U u₂ x :=
      sub_eq_zero.mp (by simpa [LinearMap.map_sub₂] using hBdiff)
    have hBu₁_ne : B_U u₁ x ≠ 0 :=
      fun h0 ↦ hx_not (mem_orthogonal_span_singleton_iff.mpr h0)
    have hx_ne : x ≠ 0 := fun h0 ↦ hBu₁_ne (by simp [h0])
    let b : F := -(α₁ * B_U u₁ x)
    let z : V := (0 : F) • e₁ + b • e₂ + (x : V)
    have hz_ne : z ≠ 0 := fun h0 ↦ by
      have hΦ : Φ (![0, b], x) = Φ 0 := by
        rw [map_zero, ← h0, coordEquiv_apply]
        simp [z]
      exact hx_ne (congrArg Prod.snd (Φ.injective hΦ))
    have hdiffV_ne : ((u₁ - u₂ : U) : V) ≠ 0 := Submodule.coe_eq_zero.not.mpr hdiff_ne
    have hz_in_1 : z ∈ H (F ∙ (e₁ + (u₁ : V))) := (h₁ 0 b x).mpr (by simp [b])
    have hz_in_diff : z ∈ H (F ∙ ((u₁ - u₂ : U) : V)) :=
      (hU_mem (u₁ - u₂) x hdiff_ne 0 b).mpr hBdiff
    have h1_in_z : e₁ + (u₁ : V) ∈ H (F ∙ z) :=
      (hH.mem_comm (he₁u_ne_of u₁) hz_ne).mp hz_in_1
    have hdiff_in_z : ((u₁ - u₂ : U) : V) ∈ H (F ∙ z) :=
      (hH.mem_comm hdiffV_ne hz_ne).mp hz_in_diff
    have h2_in_z : e₁ + (u₂ : V) ∈ H (F ∙ z) := by
      have hsub := (H (F ∙ z)).sub_mem h1_in_z hdiff_in_z
      have hident : (e₁ + (u₁ : V)) - ((u₁ - u₂ : U) : V) = e₁ + (u₂ : V) := by
        rw [Submodule.coe_sub]; abel
      exact hident ▸ hsub
    have hz_in_2 : z ∈ H (F ∙ (e₁ + (u₂ : V))) :=
      (hH.mem_comm (he₁u_ne_of u₂) hz_ne).mpr h2_in_z
    have hrel : b + α₂ * B_U u₂ x = 0 := (h₂ 0 b x).mp hz_in_2
    rw [← hBu_eq] at hrel
    have hmul : (α₂ - α₁) * B_U u₁ x = 0 := by
      calc (α₂ - α₁) * B_U u₁ x = -(α₁ * B_U u₁ x) + α₂ * B_U u₁ x := by ring
        _ = b + α₂ * B_U u₁ x := rfl
        _ = 0 := hrel
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hBu₁_ne)).symm
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
  obtain ⟨α₀, hα₀, h₀⟩ := hpointwise u₀ hu₀
  refine ⟨α₀, hα₀, fun u hu a b x ↦ ?_⟩
  obtain ⟨α, -, hα⟩ := hpointwise u hu
  suffices hα_eq : α = α₀ by rw [← hα_eq]; exact hα a b x
  by_cases hspan : (F ∙ u : Submodule F U) = F ∙ u₀
  · have hne_top : (F ∙ u₀ : Submodule F U) ≠ ⊤ := fun htop ↦ by
      have h1 : Module.finrank F (F ∙ u₀ : Submodule F U) = 1 := finrank_span_singleton hu₀
      rw [htop, finrank_top] at h1
      omega
    obtain ⟨u₃, hu₃_not⟩ := exists_notMem_of_ne_top hne_top
    have hu₃ : u₃ ≠ 0 := fun h0 ↦ hu₃_not (h0 ▸ (F ∙ u₀ : Submodule F U).zero_mem)
    obtain ⟨α₃, -, h₃⟩ := hpointwise u₃ hu₃
    have hneq₀ : (F ∙ u₃ : Submodule F U) ≠ F ∙ u₀ := fun heq ↦
      hu₃_not (heq ▸ Submodule.mem_span_singleton_self u₃)
    have hneq₁ : (F ∙ u : Submodule F U) ≠ F ∙ u₃ := hspan ▸ hneq₀.symm
    exact (hindep_eq hu hu₃ hneq₁ hα h₃).trans (hindep_eq hu₃ hu₀ hneq₀ h₃ h₀)
  · exact hindep_eq hu hu₀ hspan hα h₀

private lemma assemble_form_from_subspace {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {H : Submodule F V → Submodule F V} (hH : IsNullPolarity H)
    {e₁ e₂ : V} (he₁ : e₁ ≠ 0) (he₂ : e₂ ∉ H (F ∙ e₁))
    {U : Submodule F V} (hU_def : U = H (F ∙ e₁) ⊓ H (F ∙ e₂))
    (hPU_sup : ((F ∙ e₁) ⊔ (F ∙ e₂)) ⊔ U = ⊤)
    {B_U : LinearMap.BilinForm F U} (hBU_alt : B_U.IsAlt) (hBU_nd : B_U.Nondegenerate)
    (hU_mem : ∀ (u x : U), u ≠ 0 → ∀ a b : F,
      a • e₁ + b • e₂ + (x : V) ∈ H (F ∙ (u : V)) ↔ B_U u x = 0)
    {α₀ : F} (hα₀ : α₀ ≠ 0)
    (hrel : ∀ (u : U), u ≠ 0 → ∀ (a b : F) (x : U),
      a • e₁ + b • e₂ + (x : V) ∈ H (F ∙ (e₁ + (u : V))) ↔ b + α₀ * B_U u x = 0) :
    ∃ B : LinearMap.BilinForm F V, B.IsAlt ∧ B.Nondegenerate ∧
      ∀ X : Submodule F V, Module.finrank F X = 1 → H X = B.orthogonal X := by
  set Φ := coordEquiv hH he₁ he₂ hU_def hPU_sup
  have hdecomp_vec : ∀ v : V,
      v = (Φ.symm v).1 0 • e₁ + (Φ.symm v).1 1 • e₂ + ((Φ.symm v).2 : V) := fun v ↦ by
    conv_lhs => rw [← Φ.apply_symm_apply v]
    exact coordEquiv_apply hH he₁ he₂ hU_def hPU_sup (Φ.symm v)
  set B_U' : LinearMap.BilinForm F U := α₀ • B_U
  set B : LinearMap.BilinForm F V := ((skewSymmFinTwo F).prod B_U').congr Φ
  have hB_alt : B.IsAlt :=
    isAlt_congr (isAlt_prod (isAlt_skewSymmFinTwo F) fun u ↦ by simp [B_U', hBU_alt u]) Φ
  have hB_nd : B.Nondegenerate :=
    (nondegenerate_congr_iff Φ).mpr (nondegenerate_prod_iff.mpr
      ⟨nondegenerate_skewSymmFinTwo F, nondegenerate_smul hBU_nd hα₀⟩)
  have hB_np := hB_alt.isNullPolarity_orthogonal hB_nd
  have hB_eval : ∀ (a₁ b₁ : F) (u₁ : U) (a₂ b₂ : F) (u₂ : U),
      B (a₁ • e₁ + b₁ • e₂ + (u₁ : V)) (a₂ • e₁ + b₂ • e₂ + (u₂ : V)) =
        (a₁ * b₂ - b₁ * a₂) + α₀ * B_U u₁ u₂ := by
    intro a₁ b₁ u₁ a₂ b₂ u₂
    have h₁ : Φ (![a₁, b₁], u₁) = a₁ • e₁ + b₁ • e₂ + (u₁ : V) := rfl
    have h₂ : Φ (![a₂, b₂], u₂) = a₂ • e₁ + b₂ • e₂ + (u₂ : V) := rfl
    rw [← h₁, ← h₂, congr_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    simp [prod_apply, B_U']
  have hsubA : ∀ (a : F) (u : U), a • e₁ + (u : V) ≠ 0 →
      H (F ∙ (a • e₁ + (u : V))) = B.orthogonal (F ∙ (a • e₁ + (u : V))) := by
    intro a u hne
    by_cases ha : a = 0
    · subst ha
      have hu : u ≠ 0 := by intro hu0; apply hne; simp [hu0]
      rw [zero_smul, zero_add]
      ext w
      let c := (Φ.symm w).1
      let x := (Φ.symm w).2
      have hw : w = c 0 • e₁ + c 1 • e₂ + (x : V) := hdecomp_vec w
      rw [hw, hU_mem u x hu (c 0) (c 1), mem_orthogonal_span_singleton_iff]
      have h0u : (u : V) = (0 : F) • e₁ + (0 : F) • e₂ + (u : V) := by simp
      have hBw : B (u : V) (c 0 • e₁ + c 1 • e₂ + (x : V)) = α₀ * B_U u x := by
        conv_lhs => rw [h0u]
        rw [hB_eval 0 0 u (c 0) (c 1) x]
        ring
      rw [hBw, mul_eq_zero, or_iff_right hα₀]
    · set u' : U := a⁻¹ • u
      have hsmul : a • (e₁ + (u' : V)) = a • e₁ + (u : V) := by
        simp [u', smul_add, smul_smul, mul_inv_cancel₀ ha]
      have hspan : F ∙ (a • e₁ + (u : V)) = F ∙ (e₁ + (u' : V)) := by
        rw [← hsmul]
        exact Submodule.span_singleton_smul_eq (Units.mk0 a ha).isUnit _
      rw [hspan]
      by_cases hu' : u' = 0
      · have he₁_eq : e₁ + (u' : V) = e₁ := by simp [hu']
        rw [he₁_eq]
        have hX₁ : Module.finrank F (F ∙ e₁) = 1 := finrank_span_singleton he₁
        have hle : B.orthogonal (F ∙ e₁) ≤ H (F ∙ e₁) := by
          intro w hw
          let c := (Φ.symm w).1
          let x := (Φ.symm w).2
          have hw' : w = c 0 • e₁ + c 1 • e₂ + (x : V) := hdecomp_vec w
          have he₁' : e₁ = (1 : F) • e₁ + (0 : F) • e₂ + ((0 : U) : V) := by simp
          have hc1 : c 1 = 0 := by
            have hBw : B e₁ (c 0 • e₁ + c 1 • e₂ + (x : V)) = 0 := by
              rw [← hw']; exact mem_orthogonal_span_singleton_iff.mp hw
            nth_rw 1 [he₁'] at hBw
            rw [hB_eval 1 0 0 (c 0) (c 1) x] at hBw
            simpa using hBw
          rw [hw', hc1, zero_smul, add_zero]
          have hx_mem : (x : V) ∈ H (F ∙ e₁) ⊓ H (F ∙ e₂) := by rw [← hU_def]; exact x.property
          exact (H (F ∙ e₁)).add_mem
            ((H (F ∙ e₁)).smul_mem (c 0) (hH.mem_self he₁)) hx_mem.1
        exact (Submodule.eq_of_le_of_finrank_eq hle (by
          have h1 := hB_np.finrank_add_one hX₁
          have h2 := hH.finrank_add_one hX₁
          omega)).symm
      · ext w
        let c := (Φ.symm w).1
        let x := (Φ.symm w).2
        have hw' : w = c 0 • e₁ + c 1 • e₂ + (x : V) := hdecomp_vec w
        rw [hw', hrel u' hu' (c 0) (c 1) x, mem_orthogonal_span_singleton_iff]
        have he₁u' : e₁ + (u' : V) = (1 : F) • e₁ + (0 : F) • e₂ + (u' : V) := by simp
        have hBw : B (e₁ + (u' : V)) (c 0 • e₁ + c 1 • e₂ + (x : V)) =
            c 1 + α₀ * B_U u' x := by
          nth_rw 1 [he₁u']
          rw [hB_eval 1 0 u' (c 0) (c 1) x]
          ring
        rw [hBw]
  have hdualA : ∀ {z : V}, z ≠ 0 → ∀ (a : F) (x : U),
      a • e₁ + (x : V) ∈ B.orthogonal (F ∙ z) → a • e₁ + (x : V) ∈ H (F ∙ z) := by
    intro z hz a x hw_orth
    let w : V := a • e₁ + (x : V)
    by_cases hw0 : w = 0
    · change w ∈ H (F ∙ z)
      rw [hw0]
      exact (H (F ∙ z)).zero_mem
    · have hzw : z ∈ B.orthogonal (F ∙ w) := (hB_np.mem_comm hz hw0).mp hw_orth
      rw [← hsubA a x hw0] at hzw
      exact (hH.mem_comm hw0 hz).mp hzw
  refine ⟨B, hB_alt, hB_nd, fun X hX ↦ ?_⟩
  obtain ⟨z, hz0, rfl⟩ := exists_span_singleton_of_finrank_eq_one hX
  let c := (Φ.symm z).1
  let u := (Φ.symm z).2
  have hz_eq : z = c 0 • e₁ + c 1 • e₂ + (u : V) := hdecomp_vec z
  by_cases hc1 : c 1 = 0
  · have hz_eq0 : z = c 0 • e₁ + (u : V) := by rw [hz_eq, hc1, zero_smul, add_zero]
    rw [hz_eq0]
    exact hsubA (c 0) u (hz_eq0 ▸ hz0)
  · set a' : F := (c 1)⁻¹ * c 0
    set u' : U := (c 1)⁻¹ • u
    set z' : V := a' • e₁ + (1 : F) • e₂ + (u' : V)
    have hsmul : c 1 • z' = z := by
      rw [hz_eq]
      simp [z', a', u', smul_add, smul_smul, mul_inv_cancel₀ hc1, mul_inv_cancel_left₀ hc1]
    have hspan : F ∙ z = F ∙ z' := by
      rw [← hsmul]
      exact Submodule.span_singleton_smul_eq (Units.mk0 (c 1) hc1).isUnit z'
    have hz'0 : z' ≠ 0 := fun h0 ↦ hz0 (by rw [← hsmul, h0, smul_zero])
    have hz'1 : Module.finrank F (F ∙ z') = 1 := finrank_span_singleton hz'0
    rw [hspan]
    have hle : B.orthogonal (F ∙ z') ≤ H (F ∙ z') := by
      intro v hv
      let d := (Φ.symm v).1
      let y := (Φ.symm v).2
      have hv_eq : v = d 0 • e₁ + d 1 • e₂ + (y : V) := hdecomp_vec v
      set w : V := (d 0 - d 1 * a') • e₁ + ((y - d 1 • u' : U) : V)
      have hw_sub : w = v - d 1 • z' := by
        rw [hv_eq]
        simp only [w, z', Submodule.coe_sub, Submodule.coe_smul, sub_smul, mul_smul,
          one_smul, smul_add]
        abel
      have hw_orth : w ∈ B.orthogonal (F ∙ z') := by
        rw [hw_sub]
        exact (B.orthogonal (F ∙ z')).sub_mem hv
          ((B.orthogonal (F ∙ z')).smul_mem (d 1) (hB_np.mem_self hz'0))
      have hw_H : w ∈ H (F ∙ z') := hdualA hz'0 (d 0 - d 1 * a') (y - d 1 • u') hw_orth
      have hv_sum : v = w + d 1 • z' := by rw [hw_sub, sub_add_cancel]
      rw [hv_sum]
      exact (H (F ∙ z')).add_mem hw_H ((H (F ∙ z')).smul_mem (d 1) (hH.mem_self hz'0))
    exact (Submodule.eq_of_le_of_finrank_eq hle (by
      have h1 := hB_np.finrank_add_one hz'1
      have h2 := hH.finrank_add_one hz'1
      omega)).symm

private theorem exists_isAlt_nondegenerate_aux :
    ∀ (n : ℕ) {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      {H : Submodule F V → Submodule F V},
      Module.finrank F V = n → IsNullPolarity H →
      ∃ B : LinearMap.BilinForm F V, B.IsAlt ∧ B.Nondegenerate ∧
        ∀ X : Submodule F V, Module.finrank F X = 1 → H X = B.orthogonal X := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ _ H hdim hH
    match n with
    | 0 =>
      have : Subsingleton V := (Module.finrank_zero_iff (R := F) (M := V)).mp hdim
      refine ⟨0, fun _ ↦ rfl, ⟨fun x _ ↦ Subsingleton.elim x 0, fun y _ ↦ Subsingleton.elim y 0⟩,
        fun X hX ↦ ?_⟩
      rw [(Module.finrank_zero_iff (R := F) (M := X)).mpr inferInstance] at hX
      exact absurd hX zero_ne_one
    | 1 =>
      exact absurd hdim hH.ne_one_finrank
    | m + 2 =>
      obtain ⟨e₁, e₂, he₁, he₂, hP2, hUm, hPU_inf, hPU_sup⟩ :=
        split_hyperbolic_plane hH hdim
      have he₂0 : e₂ ≠ 0 := fun h0 ↦ he₂ (h0 ▸ (H (F ∙ e₁)).zero_mem)
      set U : Submodule F V := H (F ∙ e₁) ⊓ H (F ∙ e₂) with hU_def
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · set Φ := coordEquiv hH he₁ he₂ hU_def hPU_sup
        have : Subsingleton U := (Module.finrank_zero_iff (R := F) (M := U)).mp hUm
        set B : LinearMap.BilinForm F V :=
          ((skewSymmFinTwo F).prod (0 : LinearMap.BilinForm F U)).congr Φ
        have hB_alt : B.IsAlt :=
          isAlt_congr (isAlt_prod (isAlt_skewSymmFinTwo F) fun _ ↦ rfl) Φ
        have hB_nd : B.Nondegenerate :=
          (nondegenerate_congr_iff Φ).mpr (nondegenerate_prod_iff.mpr
            ⟨nondegenerate_skewSymmFinTwo F,
              ⟨fun x _ ↦ Subsingleton.elim x 0, fun y _ ↦ Subsingleton.elim y 0⟩⟩)
        have hB_np := hB_alt.isNullPolarity_orthogonal hB_nd
        refine ⟨B, hB_alt, hB_nd, fun X hX ↦ ?_⟩
        have hHX_eq : X = H X := Submodule.eq_of_le_of_finrank_eq (hH.le_self hX) (by
          have := hH.finrank_add_one hX; omega)
        have hBX_eq : X = B.orthogonal X := Submodule.eq_of_le_of_finrank_eq (hB_np.le_self hX) (by
          have := hB_np.finrank_add_one hX; omega)
        exact hHX_eq.symm.trans hBX_eq
      · obtain ⟨hHU, hdecomp⟩ :=
          restrict_subspace_isNullPolarity hH hdim he₁ he₂0 hU_def hP2 hUm hPU_inf hPU_sup
        have hm_ne_one : m ≠ 1 := hUm ▸ hHU.ne_one_finrank
        have hUdim : 2 ≤ Module.finrank F U := by omega
        obtain ⟨B_U, hBU_alt, hBU_nd, hBU_orth⟩ := ih m (by omega) hUm hHU
        have hU_mem : ∀ (u x : U), u ≠ 0 → ∀ a b : F,
            a • e₁ + b • e₂ + (x : V) ∈ H (F ∙ (u : V)) ↔ B_U u x = 0 := by
          intro u x hu a b
          have hmap_u : (F ∙ u).map U.subtype = F ∙ (u : V) := by simp [Submodule.map_span]
          have hu1 : Module.finrank F (F ∙ u) = 1 := finrank_span_singleton hu
          have hp_mem : a • e₁ + b • e₂ ∈ H (F ∙ (u : V)) := by
            rw [← hmap_u, hdecomp (F ∙ u) hu1]
            exact Submodule.mem_sup_left (Submodule.mem_sup.mpr
              ⟨a • e₁, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩,
               b • e₂, Submodule.mem_span_singleton.mpr ⟨b, rfl⟩, rfl⟩)
          rw [(H (F ∙ (u : V))).add_mem_iff_right hp_mem, ← hmap_u]
          change x ∈ (H ((F ∙ u).map U.subtype)).comap U.subtype ↔ B_U u x = 0
          rw [hBU_orth (F ∙ u) hu1]
          exact mem_orthogonal_span_singleton_iff
        obtain ⟨α₀, hα₀, hrel⟩ :=
          exists_relative_scalar hH he₁ he₂ hU_def hPU_sup hUdim hBU_alt hBU_nd hU_mem
        exact assemble_form_from_subspace hH he₁ he₂ hU_def hPU_sup hBU_alt hBU_nd hU_mem hα₀ hrel

/-- **Null polarity representation theorem**: over any field `F` (including characteristic `2`),
every null polarity `H : Submodule F V → Submodule F V` on an `F`-vector space `V` is induced on
all one-dimensional subspaces by a nondegenerate alternating bilinear form
`B : LinearMap.BilinForm F V`. -/
theorem exists_isAlt_nondegenerate_of_isNullPolarity {V : Type v} [AddCommGroup V] [Module F V]
    {H : Submodule F V → Submodule F V} (hH : IsNullPolarity H) :
    ∃ B : LinearMap.BilinForm F V, B.IsAlt ∧ B.Nondegenerate ∧
      ∀ X : Submodule F V, Module.finrank F X = 1 → H X = B.orthogonal X := by
  have := hH.finiteDimensional
  exact exists_isAlt_nondegenerate_aux (Module.finrank F V) rfl hH

/-- Bidirectional characterization of null polarities on a finite-dimensional `F`-vector space `V`:
`H` is a null polarity if and only if `H` agrees on all one-dimensional subspaces with
`B.orthogonal` for some nondegenerate alternating bilinear form `B : LinearMap.BilinForm F V`. -/
theorem isNullPolarity_iff_exists_isAlt_nondegenerate {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {H : Submodule F V → Submodule F V} :
    IsNullPolarity H ↔
      ∃ B : LinearMap.BilinForm F V, B.IsAlt ∧ B.Nondegenerate ∧
        ∀ X : Submodule F V, Module.finrank F X = 1 → H X = B.orthogonal X :=
  ⟨exists_isAlt_nondegenerate_of_isNullPolarity,
    fun ⟨_, hAlt, hNd, hEq⟩ ↦
      (hAlt.isNullPolarity_orthogonal hNd).congr fun X hX ↦ (hEq X hX).symm⟩

/-- Every vector space admitting a null polarity has even finite dimension. -/
theorem IsNullPolarity.even_finrank {V : Type v} [AddCommGroup V] [Module F V]
    {H : Submodule F V → Submodule F V} (hH : IsNullPolarity H) :
    Even (Module.finrank F V) := by
  have := hH.finiteDimensional
  obtain ⟨B, hAlt, hNd, -⟩ := exists_isAlt_nondegenerate_of_isNullPolarity hH
  exact hAlt.even_finrank hNd

end Representation

section Benchmarks

/-- Standard four-dimensional alternating symplectic bilinear form on `Fin 4 → R`, given by
`(x 0 * y 1 - x 1 * y 0) + (x 2 * y 3 - x 3 * y 2)`. -/
def symplecticFinFour (R : Type u) [CommRing R] : LinearMap.BilinForm R (Fin 4 → R) :=
  LinearMap.mk₂ R
    (fun x y : Fin 4 → R ↦ (x 0 * y 1 - x 1 * y 0) + (x 2 * y 3 - x 3 * y 2))
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)

/-- Explicit `LinearMap.mk₂` definition of `LinearMap.BilinForm.symplecticFinFour`. -/
theorem symplecticFinFour_def (R : Type u) [CommRing R] :
    symplecticFinFour R =
      LinearMap.mk₂ R
        (fun x y : Fin 4 → R ↦ (x 0 * y 1 - x 1 * y 0) + (x 2 * y 3 - x 3 * y 2))
        (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
        (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring) := by
  rfl

/-- Coordinate formula for `LinearMap.BilinForm.symplecticFinFour`. -/
@[simp, grind =] theorem symplecticFinFour_apply {R : Type u} [CommRing R]
    (x y : Fin 4 → R) :
    symplecticFinFour R x y = (x 0 * y 1 - x 1 * y 0) + (x 2 * y 3 - x 3 * y 2) := by
  rfl

/-- `symplecticFinFour R` is alternating over every commutative ring `R`. -/
theorem isAlt_symplecticFinFour (R : Type u) [CommRing R] :
    (symplecticFinFour R).IsAlt := fun _ ↦ by simp [mul_comm]

/-- `symplecticFinFour F` is nondegenerate over every field `F`. -/
theorem nondegenerate_symplecticFinFour (F : Type u) [Field F] :
    (symplecticFinFour F).Nondegenerate := by
  constructor
  · intro x hx
    have h0 : x 0 = 0 := by simpa using hx ![0, 1, 0, 0]
    have h1 : x 1 = 0 := by simpa using hx ![1, 0, 0, 0]
    have h2 : x 2 = 0 := by simpa using hx ![0, 0, 0, 1]
    have h3 : x 3 = 0 := by simpa using hx ![0, 0, 1, 0]
    ext i; fin_cases i <;> assumption
  · intro y hy
    have h0 : y 0 = 0 := by simpa using hy ![0, 1, 0, 0]
    have h1 : y 1 = 0 := by simpa using hy ![1, 0, 0, 0]
    have h2 : y 2 = 0 := by simpa using hy ![0, 0, 0, 1]
    have h3 : y 3 = 0 := by simpa using hy ![0, 0, 1, 0]
    ext i; fin_cases i <;> assumption

/-- Over any field `F`, `(symplecticFinFour F).orthogonal` is a null polarity on `Fin 4 → F`. -/
theorem isNullPolarity_orthogonal_symplecticFinFour (F : Type u) [Field F] :
    IsNullPolarity (symplecticFinFour F).orthogonal :=
  (isAlt_symplecticFinFour F).isNullPolarity_orthogonal (nondegenerate_symplecticFinFour F)

/-- Characteristic-`2` positive benchmark: `(symplecticFinFour (ZMod 2)).orthogonal` is a null
polarity on `Fin 4 → ZMod 2`. -/
theorem isNullPolarity_orthogonal_symplecticFinFour_zmod_two :
    IsNullPolarity (symplecticFinFour (ZMod 2)).orthogonal :=
  isNullPolarity_orthogonal_symplecticFinFour (ZMod 2)

/-- Characteristic-`2` existence benchmark: `Fin 4 → ZMod 2` carries a null polarity. -/
theorem exists_isNullPolarity_fin_four_zmod_two :
    ∃ H : Submodule (ZMod 2) (Fin 4 → ZMod 2) → Submodule (ZMod 2) (Fin 4 → ZMod 2),
      IsNullPolarity H :=
  ⟨(symplecticFinFour (ZMod 2)).orthogonal,
    isNullPolarity_orthogonal_symplecticFinFour_zmod_two⟩

/-- Characteristic-`2` odd-dimension negative benchmark: `Fin 3 → ZMod 2` carries no null
polarity. -/
theorem not_exists_isNullPolarity_fin_three_zmod_two :
    ¬ ∃ H : Submodule (ZMod 2) (Fin 3 → ZMod 2) → Submodule (ZMod 2) (Fin 3 → ZMod 2),
      IsNullPolarity H := by
  rintro ⟨H, hH⟩
  have heven := hH.even_finrank
  rw [Module.finrank_fin_fun (ZMod 2)] at heven
  exact absurd heven (by decide)

end Benchmarks

end LinearMap.BilinForm

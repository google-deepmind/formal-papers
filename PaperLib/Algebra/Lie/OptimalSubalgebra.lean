module


public import TauCeti.Algebra.Lie.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.Algebra.Lie.Orthogonal.Killing

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Optimal Subalgebra Systems, `SO(3)` Adjoint Action on `so(3)`, and `aff₁` Killing Form

Reusable Layer 3 Lie-algebraic infrastructure on canonical `Mathlib` and `TauCeti` carriers:
1. Product Lie equivalences (`LieEquiv.prodCongr`) with functorial `@[simp]` laws.
2. General conjugacy (`LieSubalgebra.IsAutSubgroup`, `LieSubalgebra.AreConjugateUnder`) and
   Ovsiannikov optimal subalgebra systems (`LieSubalgebra.IsOptimalSubalgebraSystem`,
   `isOptimalSubalgebraSystem_iff_existsUnique`), plus one-dimensional subalgebras and optimal
   vector systems (`LieAlgebra.oneDimSubalgebra`, `LieAlgebra.oneDimSubalgebras`,
   `LieAlgebra.IsOptimalOneDimSystem`, `isOptimalOneDimSystem_iff_isOptimalSubalgebraSystem`).
3. Canonical `so(3) = LieAlgebra.Orthogonal.so (Fin 3) R`: `soThreeBasis` via
   `TauCeti.soThreeEquiv`, cyclic bracket formulas, perfectness, non-solvability, exact Killing
   form `-2 * (u ⬝ᵥ v)` (matrix `-2 • 1`), `isKilling_so_three`, `isSemisimple_so_three`,
   `SO(3)` inner automorphisms `soThreeRotEquiv` (`X ↦ Q X Qᵀ`),
   real axis rotations `rotMat0`/`1`/`2`/`rotAxis` with `s = 0` derivatives `-⁅eᵢ, x⁆`,
   two-rotation sphere transitivity, `soThreeInnerAutSet`/`prodSoThreeInnerAutSet`, positive and
   negative optimal-system witnesses, and refutations that `ad eᵢ` is injective or a Lie morphism.
4. Two-dimensional affine Lie algebra `TauCeti.LieAlgebra.AffineLine K`: bases `basis` and
   `negDilationBasis`, derived series (`translationIdeal`, `⊥`), solvability, non-abelianness,
   exact Killing form `u.1 * v.1` (`diag(1, 0)` in both bases), and failure of `IsKilling`.

## Main declarations

* `LieEquiv.prodCongr`; `LieSubalgebra.IsAutSubgroup`, `LieSubalgebra.AreConjugateUnder`,
  `LieSubalgebra.IsOptimalSubalgebraSystem`, `isOptimalSubalgebraSystem_iff_existsUnique`.
* `LieAlgebra.oneDimSubalgebra`, `LieAlgebra.oneDimSubalgebras`,
  `LieAlgebra.IsOptimalOneDimSystem`, `isOptimalOneDimSystem_iff_isOptimalSubalgebraSystem`.
* `LieAlgebra.Orthogonal.soThreeBasis`, `derivedSeries_so_three`, `not_isSolvable_so_three`,
  `killingForm_soThreeEquiv`, `toMatrix_killingForm_soThreeBasis`, `isKilling_so_three`,
  `isSemisimple_so_three`, `soThreeRotEquiv`, `coe_soThreeRotEquiv_eq_conj`, `soThreeInnerAutSet`,
  `prodSoThreeInnerAutSet`, `rotMat0`, `rotMat1`, `rotMat2`, `rotAxis`,
  `hasDerivAt_rotAxis_mulVec`, `hasDerivAt_coe_soThreeRotEquiv_rotAxis`,
  `exists_mem_so3_mulVec_eq_firstAxis`, `isOptimalOneDimSystem_so_three`,
  `ad_soThreeBasis_not_map_lie`.
* `TauCeti.LieAlgebra.AffineLine.basis`, `negDilationBasis`, `derivedSeries_one`,
  `derivedSeries_two`, `instIsSolvable`, `killingForm_apply`, `toMatrix_killingForm_basis`,
  `not_isKilling`.

## References

* Davood Farrokhi, Rohollah Bakhshandeh-Chamazkoti, Mehdi Nadjafikhah, *On the invariance
  properties of Vaidya-Bonner geodesics via symmetry operators*, arXiv:2103.03838 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix Module

/-! ### Product Lie equivalences -/

namespace LieEquiv

variable {R L₁ L₂ L₁' L₂' L₁'' L₂'' : Type*} [CommRing R]
  [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
  [LieRing L₁'] [LieAlgebra R L₁'] [LieRing L₂'] [LieAlgebra R L₂']
  [LieRing L₁''] [LieAlgebra R L₁''] [LieRing L₂''] [LieAlgebra R L₂'']

@[simp] theorem prodCongr_refl :
    (LieEquiv.refl (R := R) (L₁ := L₁)).prodCongr (LieEquiv.refl (R := R) (L₁ := L₂)) =
      LieEquiv.refl := LieEquiv.ext fun _ ↦ by simp

@[simp] theorem prodCongr_trans (e₁ : L₁ ≃ₗ⁅R⁆ L₁') (e₂ : L₂ ≃ₗ⁅R⁆ L₂')
    (f₁ : L₁' ≃ₗ⁅R⁆ L₁'') (f₂ : L₂' ≃ₗ⁅R⁆ L₂'') :
    (e₁.prodCongr e₂).trans (f₁.prodCongr f₂) = (e₁.trans f₁).prodCongr (e₂.trans f₂) :=
  LieEquiv.ext fun _ ↦ by simp

@[simp] theorem toLieHom_prodCongr (e₁ : L₁ ≃ₗ⁅R⁆ L₁') (e₂ : L₂ ≃ₗ⁅R⁆ L₂') :
    ((e₁.prodCongr e₂ : (L₁ × L₂) ≃ₗ⁅R⁆ (L₁' × L₂')) : (L₁ × L₂) →ₗ⁅R⁆ (L₁' × L₂')) =
      (e₁ : L₁ →ₗ⁅R⁆ L₁').prodMap (e₂ : L₂ →ₗ⁅R⁆ L₂') := LieHom.ext fun _ ↦ by simp

end LieEquiv

/-! ### Conjugacy and Ovsiannikov optimal subalgebra systems -/

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A set `G` of Lie automorphisms is an automorphism subgroup when it contains `refl` and is
closed under `.symm` and `.trans`. -/
def IsAutSubgroup (G : Set (L ≃ₗ⁅R⁆ L)) : Prop :=
  LieEquiv.refl ∈ G ∧ (∀ g ∈ G, g.symm ∈ G) ∧ (∀ g ∈ G, ∀ h ∈ G, g.trans h ∈ G)

theorem isAutSubgroup_def (G : Set (L ≃ₗ⁅R⁆ L)) :
    IsAutSubgroup G ↔
      LieEquiv.refl ∈ G ∧ (∀ g ∈ G, g.symm ∈ G) ∧ (∀ g ∈ G, ∀ h ∈ G, g.trans h ∈ G) := Iff.rfl

theorem IsAutSubgroup.refl_mem {G : Set (L ≃ₗ⁅R⁆ L)} (hG : IsAutSubgroup G) :
    LieEquiv.refl ∈ G := hG.1

theorem IsAutSubgroup.symm_mem {G : Set (L ≃ₗ⁅R⁆ L)} (hG : IsAutSubgroup G)
    {g : L ≃ₗ⁅R⁆ L} (hg : g ∈ G) : g.symm ∈ G := hG.2.1 g hg

theorem IsAutSubgroup.trans_mem {G : Set (L ≃ₗ⁅R⁆ L)} (hG : IsAutSubgroup G)
    {g h : L ≃ₗ⁅R⁆ L} (hg : g ∈ G) (hh : h ∈ G) : g.trans h ∈ G := hG.2.2 g hg h hh

/-- The full automorphism set `Set.univ` is an automorphism subgroup. -/
theorem isAutSubgroup_univ : IsAutSubgroup (Set.univ : Set (L ≃ₗ⁅R⁆ L)) :=
  ⟨trivial, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- The trivial automorphism set `{LieEquiv.refl}` is an automorphism subgroup. -/
theorem isAutSubgroup_singleton_refl : IsAutSubgroup ({LieEquiv.refl} : Set (L ≃ₗ⁅R⁆ L)) :=
  ⟨rfl, by rintro _ rfl; rfl, by rintro _ rfl _ rfl; exact LieEquiv.ext fun _ ↦ rfl⟩

/-- The empty set of automorphisms is not an automorphism subgroup. -/
theorem not_isAutSubgroup_empty : ¬ IsAutSubgroup (∅ : Set (L ≃ₗ⁅R⁆ L)) := fun h ↦ h.1

/-- Two Lie subalgebras `H₁, H₂ ≤ L` are conjugate under `G` if some `g ∈ G` maps `H₁` onto `H₂`. -/
def AreConjugateUnder (G : Set (L ≃ₗ⁅R⁆ L)) (H₁ H₂ : LieSubalgebra R L) : Prop :=
  ∃ g ∈ G, H₁.map (g : L →ₗ⁅R⁆ L) = H₂

theorem areConjugateUnder_iff (G : Set (L ≃ₗ⁅R⁆ L)) (H₁ H₂ : LieSubalgebra R L) :
    AreConjugateUnder G H₁ H₂ ↔ ∃ g ∈ G, H₁.map (g : L →ₗ⁅R⁆ L) = H₂ := Iff.rfl

theorem areConjugateUnder_mono {G G' : Set (L ≃ₗ⁅R⁆ L)} (hGG' : G ⊆ G')
    {H₁ H₂ : LieSubalgebra R L} (h : AreConjugateUnder G H₁ H₂) : AreConjugateUnder G' H₁ H₂ :=
  let ⟨g, hg, hmap⟩ := h; ⟨g, hGG' hg, hmap⟩

theorem AreConjugateUnder.refl {G : Set (L ≃ₗ⁅R⁆ L)} (h1 : LieEquiv.refl ∈ G)
    (H : LieSubalgebra R L) : AreConjugateUnder G H H :=
  ⟨LieEquiv.refl, h1, by ext x; simp [LieSubalgebra.mem_map]⟩

theorem AreConjugateUnder.symm {G : Set (L ≃ₗ⁅R⁆ L)} (hsymm : ∀ g ∈ G, g.symm ∈ G)
    {H₁ H₂ : LieSubalgebra R L} (h : AreConjugateUnder G H₁ H₂) : AreConjugateUnder G H₂ H₁ := by
  obtain ⟨g, hg, rfl⟩ := h; refine ⟨g.symm, hsymm g hg, ?_⟩
  ext x; simp only [LieSubalgebra.mem_map]
  exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ by simpa [← hyx] using hy,
    fun hx ↦ ⟨g x, ⟨x, hx, rfl⟩, g.symm_apply_apply x⟩⟩

theorem AreConjugateUnder.trans {G : Set (L ≃ₗ⁅R⁆ L)}
    (htrans : ∀ g ∈ G, ∀ h ∈ G, g.trans h ∈ G) {H₁ H₂ H₃ : LieSubalgebra R L}
    (h₁ : AreConjugateUnder G H₁ H₂) (h₂ : AreConjugateUnder G H₂ H₃) :
    AreConjugateUnder G H₁ H₃ := by
  obtain ⟨g, hg, rfl⟩ := h₁; obtain ⟨k, hk, rfl⟩ := h₂
  refine ⟨g.trans k, htrans g hg k hk, ?_⟩; ext x; simp only [LieSubalgebra.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨g y, ⟨y, hy, rfl⟩, hyx⟩,
    fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ ⟨y, hy, hyx⟩⟩

/-- Conjugacy under an automorphism subgroup `G` is an equivalence relation on subalgebras. -/
theorem equivalence_areConjugateUnder {G : Set (L ≃ₗ⁅R⁆ L)} (hG : IsAutSubgroup G) :
    Equivalence (AreConjugateUnder G) :=
  ⟨AreConjugateUnder.refl hG.refl_mem, fun h ↦ h.symm hG.2.1, fun h₁ h₂ ↦ h₁.trans hG.2.2 h₂⟩

/-- Conjugate Lie subalgebras are isomorphic as `R`-Lie algebras. -/
theorem AreConjugateUnder.nonempty_lieEquiv {G : Set (L ≃ₗ⁅R⁆ L)} {H₁ H₂ : LieSubalgebra R L}
    (h : AreConjugateUnder G H₁ H₂) : Nonempty (H₁ ≃ₗ⁅R⁆ H₂) :=
  let ⟨g, _, hmap⟩ := h; ⟨g.ofSubalgebras H₁ H₂ hmap⟩

/-- `S ⊆ C` is an *Ovsiannikov optimal subalgebra system* under `G` if every `H ∈ C` is
`G`-conjugate to some `H' ∈ S`, and distinct elements of `S` are not `G`-conjugate. -/
def IsOptimalSubalgebraSystem (G : Set (L ≃ₗ⁅R⁆ L)) (C S : Set (LieSubalgebra R L)) : Prop :=
  S ⊆ C ∧ (∀ H ∈ C, ∃ H' ∈ S, AreConjugateUnder G H H') ∧
    (∀ H₁ ∈ S, ∀ H₂ ∈ S, AreConjugateUnder G H₁ H₂ → H₁ = H₂)

theorem isOptimalSubalgebraSystem_def (G : Set (L ≃ₗ⁅R⁆ L)) (C S : Set (LieSubalgebra R L)) :
    IsOptimalSubalgebraSystem G C S ↔
      S ⊆ C ∧ (∀ H ∈ C, ∃ H' ∈ S, AreConjugateUnder G H H') ∧
        (∀ H₁ ∈ S, ∀ H₂ ∈ S, AreConjugateUnder G H₁ H₂ → H₁ = H₂) := Iff.rfl

/-- Under an automorphism subgroup `G`, `S` is an optimal subalgebra system for `C` iff `S ⊆ C`
and every subalgebra in `C` is `G`-conjugate to a unique member of `S`. -/
theorem isOptimalSubalgebraSystem_iff_existsUnique {G : Set (L ≃ₗ⁅R⁆ L)} (hG : IsAutSubgroup G)
    (C S : Set (LieSubalgebra R L)) :
    IsOptimalSubalgebraSystem G C S ↔
      S ⊆ C ∧ ∀ H ∈ C, ∃! H', H' ∈ S ∧ AreConjugateUnder G H H' := by
  constructor
  · rintro ⟨hSC, hex, huniq⟩; refine ⟨hSC, fun H hHC ↦ ?_⟩
    obtain ⟨H', hH'S, hconj⟩ := hex H hHC
    exact ⟨H', ⟨hH'S, hconj⟩, fun H'' ⟨hH''S, hconj''⟩ ↦
      huniq H'' hH''S H' hH'S ((hconj''.symm hG.2.1).trans hG.2.2 hconj)⟩
  · rintro ⟨hSC, huniq⟩
    refine ⟨hSC, fun H hHC ↦ let ⟨H', h, _⟩ := huniq H hHC; ⟨H', h.1, h.2⟩,
      fun H₁ hH₁ H₂ hH₂ hconj ↦ ?_⟩
    obtain ⟨H', _, hH'u⟩ := huniq H₁ (hSC hH₁)
    exact (hH'u H₁ ⟨hH₁, AreConjugateUnder.refl hG.refl_mem H₁⟩).trans
      (hH'u H₂ ⟨hH₂, hconj⟩).symm

end LieSubalgebra

/-! ### One-dimensional subalgebras and optimal systems of nonzero vectors -/

namespace LieAlgebra

section OneDimCommRing

variable (R : Type*) [CommRing R] {L L' : Type*} [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- The cyclic Lie subalgebra generated by `x : L`; its underlying submodule is `R ∙ x`. -/
def oneDimSubalgebra (x : L) : LieSubalgebra R L := LieSubalgebra.lieSpan R L {x}

theorem oneDimSubalgebra_def (x : L) :
    oneDimSubalgebra R x = LieSubalgebra.lieSpan R L {x} := rfl

@[simp] theorem toSubmodule_oneDimSubalgebra (x : L) :
    (oneDimSubalgebra R x).toSubmodule = Submodule.span R {x} := by
  let H : LieSubalgebra R L :=
    { Submodule.span R ({x} : Set L) with
      lie_mem' := fun {u v} hu hv ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
        change ⁅a • x, b • x⁆ ∈ Submodule.span R ({x} : Set L)
        rw [lie_smul, smul_lie, lie_self, smul_zero, smul_zero]; exact Submodule.zero_mem _ }
  have hle : oneDimSubalgebra R x ≤ H :=
    LieSubalgebra.lieSpan_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span rfl))
  exact le_antisymm hle
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LieSubalgebra.subset_lieSpan rfl)))

@[simp] theorem mem_oneDimSubalgebra_iff (x y : L) :
    y ∈ oneDimSubalgebra R x ↔ ∃ c : R, c • x = y := by
  rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_oneDimSubalgebra, Submodule.mem_span_singleton]

@[simp] theorem oneDimSubalgebra_zero : oneDimSubalgebra R (0 : L) = ⊥ := by
  apply LieSubalgebra.toSubmodule_injective; simp

@[simp] theorem map_oneDimSubalgebra (f : L →ₗ⁅R⁆ L') (x : L) :
    (oneDimSubalgebra R x).map f = oneDimSubalgebra R (f x) := by
  ext y; simp only [LieSubalgebra.mem_map, mem_oneDimSubalgebra_iff]
  exact ⟨fun ⟨_, ⟨c, rfl⟩, hy⟩ ↦ ⟨c, by rw [← hy, map_smul]⟩,
    fun ⟨c, hy⟩ ↦ ⟨c • x, ⟨c, rfl⟩, by rw [map_smul, hy]⟩⟩

end OneDimCommRing

section OneDimField

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- A nonzero element generates a `1`-dimensional Lie subalgebra over a field. -/
theorem finrank_oneDimSubalgebra {x : L} (hx : x ≠ 0) :
    finrank K (oneDimSubalgebra K x) = 1 := by
  change finrank K (oneDimSubalgebra K x).toSubmodule = 1
  rw [toSubmodule_oneDimSubalgebra, finrank_span_singleton hx]

/-- Over a field, `oneDimSubalgebra K x = oneDimSubalgebra K y` (for `x ≠ 0`) iff `y = c • x` for
some nonzero `c : K`. -/
theorem oneDimSubalgebra_eq_iff {x y : L} (hx : x ≠ 0) :
    oneDimSubalgebra K x = oneDimSubalgebra K y ↔ ∃ c : K, c ≠ 0 ∧ y = c • x := by
  constructor
  · intro h
    have hy : y ∈ oneDimSubalgebra K x := h ▸ (mem_oneDimSubalgebra_iff K y y).mpr ⟨1, one_smul K y⟩
    obtain ⟨c, hcx⟩ := (mem_oneDimSubalgebra_iff K x y).mp hy
    refine ⟨c, ?_, hcx.symm⟩
    rintro rfl; rw [zero_smul] at hcx; subst hcx; rw [oneDimSubalgebra_zero] at h
    exact hx ((LieSubalgebra.mem_bot x).mp
      (h ▸ (mem_oneDimSubalgebra_iff K x x).mpr ⟨1, one_smul K x⟩))
  · rintro ⟨c, hc, rfl⟩; ext z; simp only [mem_oneDimSubalgebra_iff]
    exact ⟨fun ⟨a, hz⟩ ↦ ⟨a * c⁻¹, by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one, hz]⟩,
      fun ⟨a, hz⟩ ↦ ⟨a * c, by rw [mul_smul, hz]⟩⟩

variable (K L) in
/-- The class of all one-dimensional Lie subalgebras of `L` over a field `K`. -/
def oneDimSubalgebras : Set (LieSubalgebra K L) := {H | finrank K H = 1}

theorem mem_oneDimSubalgebras_iff (H : LieSubalgebra K L) :
    H ∈ oneDimSubalgebras K L ↔ ∃ x : L, x ≠ 0 ∧ H = oneDimSubalgebra K x := by
  constructor
  · intro hH
    have h1 : finrank K H.toSubmodule = 1 := hH
    have hne : H.toSubmodule ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at h1; omega
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨x, hx0, LieSubalgebra.toSubmodule_injective ?_⟩
    have hle : (oneDimSubalgebra K x).toSubmodule ≤ H.toSubmodule := by
      rw [toSubmodule_oneDimSubalgebra, Submodule.span_le, Set.singleton_subset_iff]; exact hx
    have : Module.Finite K H.toSubmodule := Module.finite_of_finrank_pos (by omega)
    exact (Submodule.eq_of_le_of_finrank_eq hle ((finrank_oneDimSubalgebra hx0).trans h1.symm)).symm
  · rintro ⟨x, hx, rfl⟩; exact finrank_oneDimSubalgebra hx

/-- A set `S : Set L` of nonzero vectors is an *Ovsiannikov optimal one-dimensional system* under
`G` if every nonzero `x : L` is mapped by some `g ∈ G` to a nonzero scalar multiple of some
`y ∈ S`, and no two distinct vectors in `S` are related in this way. -/
def IsOptimalOneDimSystem (G : Set (L ≃ₗ⁅K⁆ L)) (S : Set L) : Prop :=
  (∀ x ∈ S, x ≠ 0) ∧
    (∀ x : L, x ≠ 0 → ∃ y ∈ S, ∃ g ∈ G, ∃ c : K, c ≠ 0 ∧ g x = c • y) ∧
    (∀ x ∈ S, ∀ y ∈ S, (∃ g ∈ G, ∃ c : K, c ≠ 0 ∧ g x = c • y) → x = y)

theorem isOptimalOneDimSystem_def (G : Set (L ≃ₗ⁅K⁆ L)) (S : Set L) :
    IsOptimalOneDimSystem G S ↔
      (∀ x ∈ S, x ≠ 0) ∧
        (∀ x : L, x ≠ 0 → ∃ y ∈ S, ∃ g ∈ G, ∃ c : K, c ≠ 0 ∧ g x = c • y) ∧
        (∀ x ∈ S, ∀ y ∈ S, (∃ g ∈ G, ∃ c : K, c ≠ 0 ∧ g x = c • y) → x = y) := Iff.rfl

/-- An optimal one-dimensional system under a set containing `refl` has no collinear pairs. -/
theorem IsOptimalOneDimSystem.injOn_oneDimSubalgebra {G : Set (L ≃ₗ⁅K⁆ L)}
    (h1 : LieEquiv.refl ∈ G) {S : Set L} (hS : IsOptimalOneDimSystem G S) :
    Set.InjOn (oneDimSubalgebra K) S := by
  intro x hx y hy hxy
  obtain ⟨c, hc, hyx⟩ := (oneDimSubalgebra_eq_iff (hS.1 x hx)).mp hxy
  exact hS.2.2 x hx y hy ⟨LieEquiv.refl, h1, c⁻¹, inv_ne_zero hc, by
    rw [hyx, smul_smul, inv_mul_cancel₀ hc, one_smul]; rfl⟩

/-- **Bridge theorem**: for a set `S` of nonzero vectors spanning distinct lines, `S` is an optimal
one-dimensional system iff `oneDimSubalgebra K '' S` is an optimal system of `1`-dim subalgebras. -/
theorem isOptimalOneDimSystem_iff_isOptimalSubalgebraSystem {G : Set (L ≃ₗ⁅K⁆ L)}
    (S : Set L) (hS_ne : ∀ x ∈ S, x ≠ 0) (hS_inj : Set.InjOn (oneDimSubalgebra K) S) :
    IsOptimalOneDimSystem G S ↔
      LieSubalgebra.IsOptimalSubalgebraSystem G
        (oneDimSubalgebras K L) (oneDimSubalgebra K '' S) := by
  have hconj : ∀ {x y : L}, x ≠ 0 → y ≠ 0 →
      (LieSubalgebra.AreConjugateUnder G (oneDimSubalgebra K x) (oneDimSubalgebra K y) ↔
        ∃ g ∈ G, ∃ c : K, c ≠ 0 ∧ g x = c • y) := by
    intro x y hx hy; constructor
    · rintro ⟨g, hg, hmap⟩; rw [map_oneDimSubalgebra] at hmap
      have hgx : g x ≠ 0 := fun h0 ↦ hx (g.injective (h0.trans (map_zero g).symm))
      obtain ⟨c, hc, hygx⟩ := (oneDimSubalgebra_eq_iff hgx).mp hmap
      exact ⟨g, hg, c⁻¹, inv_ne_zero hc, by rw [hygx, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
    · rintro ⟨g, hg, c, hc, hgx⟩; refine ⟨g, hg, ?_⟩; rw [map_oneDimSubalgebra]
      exact ((oneDimSubalgebra_eq_iff hy).mpr ⟨c, hc, hgx⟩).symm
  constructor
  · intro hS
    refine ⟨fun _ ⟨x, hx, h⟩ ↦ h ▸ (mem_oneDimSubalgebras_iff _).mpr ⟨x, hS_ne x hx, rfl⟩,
      fun H hH ↦ ?_, fun _ ⟨x, hx, hx'⟩ _ ⟨y, hy, hy'⟩ hc ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (mem_oneDimSubalgebras_iff H).mp hH
      obtain ⟨y, hy, g, hg, c, hc, hgx⟩ := hS.2.1 x hx
      exact ⟨oneDimSubalgebra K y, ⟨y, hy, rfl⟩, (hconj hx (hS_ne y hy)).mpr ⟨g, hg, c, hc, hgx⟩⟩
    · subst hx'; subst hy'; rw [hS.2.2 x hx y hy ((hconj (hS_ne x hx) (hS_ne y hy)).mp hc)]
  · rintro ⟨_, hex, huniq⟩
    refine ⟨hS_ne, fun x hx ↦ ?_, fun x hx y hy hrel ↦ ?_⟩
    · obtain ⟨_, ⟨y, hy, rfl⟩, hc⟩ :=
        hex (oneDimSubalgebra K x) ((mem_oneDimSubalgebras_iff _).mpr ⟨x, hx, rfl⟩)
      obtain ⟨g, hg, c, hc', hgx⟩ := (hconj hx (hS_ne y hy)).mp hc
      exact ⟨y, hy, g, hg, c, hc', hgx⟩
    · exact hS_inj hx hy (huniq _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        ((hconj (hS_ne x hx) (hS_ne y hy)).mpr hrel))

theorem IsOptimalOneDimSystem.isOptimalSubalgebraSystem {G : Set (L ≃ₗ⁅K⁆ L)}
    (h1 : LieEquiv.refl ∈ G) {S : Set L} (hS : IsOptimalOneDimSystem G S) :
    LieSubalgebra.IsOptimalSubalgebraSystem G
      (oneDimSubalgebras K L) (oneDimSubalgebra K '' S) :=
  (isOptimalOneDimSystem_iff_isOptimalSubalgebraSystem S hS.1
    (hS.injOn_oneDimSubalgebra h1)).mp hS

end OneDimField

end LieAlgebra

/-! ### Canonical `so(3)` structure, Killing form, and `SO(3)` adjoint action -/

namespace LieAlgebra.Orthogonal

attribute [local instance 100] LieRing.ofAssociativeRing

section DotProductInv

variable {R : Type*} [CommRing R]

/-- Orthogonal dot-product invariance for `Q ∈ SO(3)`. -/
theorem dotProduct_mulVec_of_mem_so3 {Q : Matrix (Fin 3) (Fin 3) R}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) R) (u v : Fin 3 → R) :
    (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
  have hQTQ : Qᵀ * Q = 1 := hQ.1.1
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hQTQ,
    Matrix.vecMul_one]

/-- Squared Euclidean norm invariance for `Q ∈ SO(3)`: `(Q u) ⬝ᵥ (Q u) = u ⬝ᵥ u`. -/
theorem dotProduct_mulVec_self_of_mem_so3 {Q : Matrix (Fin 3) (Fin 3) R}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) R) (u : Fin 3 → R) :
    (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ u := dotProduct_mulVec_of_mem_so3 hQ u u

end DotProductInv

section SoThreeRing

variable (R : Type*) [CommRing R] [NoZeroDivisors R] [NeZero (2 : R)]

/-- The canonical basis `(e₀, e₁, e₂)` of `so (Fin 3) R` via `TauCeti.soThreeEquiv R`. -/
noncomputable def soThreeBasis : Basis (Fin 3) R (so (Fin 3) R) :=
  (Pi.basisFun R (Fin 3)).map (TauCeti.soThreeEquiv R)

variable {R}

@[simp] theorem soThreeBasis_apply (i : Fin 3) :
    soThreeBasis R i = TauCeti.soThreeEquiv R (Pi.single i 1) := by simp [soThreeBasis]

@[simp] theorem soThreeBasis_repr_soThreeEquiv (u : Fin 3 → R) (i : Fin 3) :
    (soThreeBasis R).repr (TauCeti.soThreeEquiv R u) i = u i := by simp [soThreeBasis]

theorem soThreeBasis_ne_zero (i : Fin 3) : soThreeBasis R i ≠ 0 := by
  intro h
  have h1 : (1 : R) = 0 := by simpa [soThreeBasis] using congrArg ((soThreeBasis R).repr · i) h
  exact NeZero.ne (2 : R) (by rw [← one_add_one_eq_two, h1, add_zero])

theorem lie_soThreeBasis_0_1 :
    ⁅soThreeBasis R 0, soThreeBasis R 1⁆ = soThreeBasis R 2 := by
  simp only [soThreeBasis_apply, TauCeti.lie_soThreeEquiv]
  congr 1; ext i; fin_cases i <;> simp [cross_apply]

theorem lie_soThreeBasis_1_2 :
    ⁅soThreeBasis R 1, soThreeBasis R 2⁆ = soThreeBasis R 0 := by
  simp only [soThreeBasis_apply, TauCeti.lie_soThreeEquiv]
  congr 1; ext i; fin_cases i <;> simp [cross_apply]

theorem lie_soThreeBasis_2_0 :
    ⁅soThreeBasis R 2, soThreeBasis R 0⁆ = soThreeBasis R 1 := by
  simp only [soThreeBasis_apply, TauCeti.lie_soThreeEquiv]
  congr 1; ext i; fin_cases i <;> simp [cross_apply]

theorem lie_soThreeBasis_1_0 :
    ⁅soThreeBasis R 1, soThreeBasis R 0⁆ = -soThreeBasis R 2 := by
  rw [← lie_skew, lie_soThreeBasis_0_1]

theorem lie_soThreeBasis_2_1 :
    ⁅soThreeBasis R 2, soThreeBasis R 1⁆ = -soThreeBasis R 0 := by
  rw [← lie_skew, lie_soThreeBasis_1_2]

theorem lie_soThreeBasis_0_2 :
    ⁅soThreeBasis R 0, soThreeBasis R 2⁆ = -soThreeBasis R 1 := by
  rw [← lie_skew, lie_soThreeBasis_2_0]

variable (R) in
/-- `so (Fin 3) R` is perfect: its first derived ideal equals `⊤`. -/
theorem derivedSeries_so_three_one : LieAlgebra.derivedSeries R (so (Fin 3) R) 1 = ⊤ := by
  rw [eq_top_iff]; intro x _; obtain ⟨u, rfl⟩ := (TauCeti.soThreeEquiv R).surjective x
  have hmem : ∀ i : Fin 3, soThreeBasis R i ∈ LieAlgebra.derivedSeries R (so (Fin 3) R) 1 := by
    intro i; fin_cases i
    · exact lie_soThreeBasis_1_2 (R := R) ▸
        LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    · exact lie_soThreeBasis_2_0 (R := R) ▸
        LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    · exact lie_soThreeBasis_0_1 (R := R) ▸
        LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have hu : TauCeti.soThreeEquiv R u = ∑ i : Fin 3, u i • soThreeBasis R i := by
    simpa [soThreeBasis] using ((soThreeBasis R).sum_repr (TauCeti.soThreeEquiv R u)).symm
  rw [hu]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hmem i)

variable (R) in
/-- Every term of the derived series of `so (Fin 3) R` equals `⊤`. -/
theorem derivedSeries_so_three (n : ℕ) : LieAlgebra.derivedSeries R (so (Fin 3) R) n = ⊤ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      ← LieAlgebra.derivedSeries_def, ih]; exact derivedSeries_so_three_one R

variable (R) in
/-- Every positive term of the derived series of `so (Fin 3) R` equals `⊤`. -/
theorem derivedSeries_so_three_succ (n : ℕ) :
    LieAlgebra.derivedSeries R (so (Fin 3) R) (n + 1) = ⊤ := derivedSeries_so_three R (n + 1)

variable (R) in
/-- `so (Fin 3) R` is not solvable. -/
theorem not_isSolvable_so_three : ¬ LieAlgebra.IsSolvable (so (Fin 3) R) := by
  intro hsolv; obtain ⟨k, hk⟩ := (LieAlgebra.isSolvable_iff R (so (Fin 3) R)).mp hsolv
  have hmem : soThreeBasis R 0 ∈ (⊤ : LieIdeal R (so (Fin 3) R)) := LieSubmodule.mem_top _
  rw [← derivedSeries_so_three R k, hk, LieSubmodule.mem_bot] at hmem
  exact soThreeBasis_ne_zero 0 hmem

/-- **Exact Killing form formula on `so (Fin 3) R`**: `κ(û, v̂) = -2 * (u ⬝ᵥ v)`. -/
theorem killingForm_soThreeEquiv (u v : Fin 3 → R) :
    killingForm R (so (Fin 3) R) (TauCeti.soThreeEquiv R u) (TauCeti.soThreeEquiv R v) =
      -2 * (u ⬝ᵥ v) := by
  rw [killingForm_apply_apply]
  have : Module.Free R (so (Fin 3) R) := Module.Free.of_basis (soThreeBasis R)
  have : Module.Finite R (so (Fin 3) R) := Module.Finite.of_basis (soThreeBasis R)
  rw [LinearMap.trace_eq_matrix_trace R (soThreeBasis R)]
  have hmat (w : Fin 3 → R) :
      LinearMap.toMatrix (soThreeBasis R) (soThreeBasis R)
        (LieAlgebra.ad R (so (Fin 3) R) (TauCeti.soThreeEquiv R w)) =
        TauCeti.crossProductMatrix R w := by
    ext i j; rw [LinearMap.toMatrix_apply, LieAlgebra.ad_apply, soThreeBasis_apply,
      TauCeti.lie_soThreeEquiv, soThreeBasis_repr_soThreeEquiv]
    simpa [Matrix.mulVec_single] using
      (congrFun (TauCeti.crossProductMatrix_mulVec w (Pi.single j 1)) i).symm
  rw [LinearMap.toMatrix_comp (soThreeBasis R) (soThreeBasis R) (soThreeBasis R), hmat u, hmat v]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, TauCeti.crossProductMatrix_apply,
    Fin.sum_univ_three, dotProduct]; ring

variable (R) in
/-- In `soThreeBasis R`, the Killing form of `so (Fin 3) R` has matrix `-2 • 1`. -/
theorem toMatrix_killingForm_soThreeBasis :
    LinearMap.BilinForm.toMatrix (soThreeBasis R) (killingForm R (so (Fin 3) R)) =
      (-2 : R) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j; rw [LinearMap.BilinForm.toMatrix_apply, soThreeBasis_apply, soThreeBasis_apply,
    killingForm_soThreeEquiv]; fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three]

/-- **Refutation of injectivity of `ad`**: `ad eᵢ` on `so (Fin 3) R` is not injective. -/
theorem not_injective_ad_soThreeBasis (i : Fin 3) :
    ¬ Function.Injective (LieAlgebra.ad R (so (Fin 3) R) (soThreeBasis R i)) := fun hinj ↦
  soThreeBasis_ne_zero i (hinj (by simp [LieAlgebra.ad_apply]))

/-- **Refutation of bracket preservation by `ad`**: `ad e₀ ⁅e₁, e₂⁆ ≠ ⁅ad e₀ e₁, ad e₀ e₂⁆`. -/
theorem ad_soThreeBasis_not_map_lie :
    LieAlgebra.ad R (so (Fin 3) R) (soThreeBasis R 0) ⁅soThreeBasis R 1, soThreeBasis R 2⁆ ≠
      ⁅LieAlgebra.ad R (so (Fin 3) R) (soThreeBasis R 0) (soThreeBasis R 1),
        LieAlgebra.ad R (so (Fin 3) R) (soThreeBasis R 0) (soThreeBasis R 2)⁆ := by
  simp only [LieAlgebra.ad_apply, lie_soThreeBasis_1_2, lie_self, lie_soThreeBasis_0_1,
    lie_soThreeBasis_0_2, lie_neg, lie_soThreeBasis_2_1, neg_neg]
  exact (soThreeBasis_ne_zero 0).symm

/-- The inner Lie algebra automorphism of `so (Fin 3) R` induced by `Q ∈ SO(3)`, acting as
`û ↦ (Q *ᵥ u)^` (equivalently `X ↦ Q X Qᵀ`). -/
def soThreeRotEquiv (Q : Matrix.specialOrthogonalGroup (Fin 3) R) :
    so (Fin 3) R ≃ₗ⁅R⁆ so (Fin 3) R where
  toFun x := TauCeti.soThreeEquiv R (Q.val *ᵥ (TauCeti.soThreeEquiv R).symm x)
  invFun x := TauCeti.soThreeEquiv R (Q.valᵀ *ᵥ (TauCeti.soThreeEquiv R).symm x)
  left_inv x := by have hQTQ : Q.valᵀ * Q.val = 1 :=
    Q.property.1.1; simp [Matrix.mulVec_mulVec, hQTQ]
  right_inv x := by have hQQT : Q.val * Q.valᵀ = 1 :=
    Q.property.1.2; simp [Matrix.mulVec_mulVec, hQQT]
  map_add' x y := by simp [Matrix.mulVec_add]
  map_smul' c x := by simp [Matrix.mulVec_smul]
  map_lie' {x y} := by
    obtain ⟨u, rfl⟩ := (TauCeti.soThreeEquiv R).surjective x
    obtain ⟨v, rfl⟩ := (TauCeti.soThreeEquiv R).surjective y
    simp only [TauCeti.lie_soThreeEquiv, LinearEquiv.symm_apply_apply,
      Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup Q.property]

@[simp] theorem soThreeRotEquiv_apply_soThreeEquiv
    (Q : Matrix.specialOrthogonalGroup (Fin 3) R) (u : Fin 3 → R) :
    soThreeRotEquiv Q (TauCeti.soThreeEquiv R u) = TauCeti.soThreeEquiv R (Q.val *ᵥ u) := by
  change TauCeti.soThreeEquiv R (Q.val *ᵥ (TauCeti.soThreeEquiv R).symm _) = _; simp

@[simp] theorem soThreeRotEquiv_one :
    soThreeRotEquiv (1 : Matrix.specialOrthogonalGroup (Fin 3) R) = LieEquiv.refl :=
  LieEquiv.ext fun x ↦ by obtain ⟨u, rfl⟩ := (TauCeti.soThreeEquiv R).surjective x; simp

@[simp] theorem soThreeRotEquiv_symm (Q : Matrix.specialOrthogonalGroup (Fin 3) R) :
    (soThreeRotEquiv Q).symm = soThreeRotEquiv Q⁻¹ := LieEquiv.ext fun x ↦ by
  obtain ⟨u, rfl⟩ := (TauCeti.soThreeEquiv R).surjective x
  change TauCeti.soThreeEquiv R (Q.valᵀ *ᵥ (TauCeti.soThreeEquiv R).symm _) = _
  rw [LinearEquiv.symm_apply_apply, soThreeRotEquiv_apply_soThreeEquiv]; rfl

@[simp] theorem soThreeRotEquiv_mul (Q₁ Q₂ : Matrix.specialOrthogonalGroup (Fin 3) R) :
    soThreeRotEquiv (Q₁ * Q₂) = (soThreeRotEquiv Q₂).trans (soThreeRotEquiv Q₁) :=
  LieEquiv.ext fun x ↦ by
    obtain ⟨u, rfl⟩ := (TauCeti.soThreeEquiv R).surjective x; simp [Matrix.mulVec_mulVec]

/-- On `3 × 3` skew-symmetric matrices, `soThreeRotEquiv Q` is matrix conjugation `X ↦ Q X Qᵀ`. -/
theorem coe_soThreeRotEquiv_eq_conj (Q : Matrix.specialOrthogonalGroup (Fin 3) R)
    (x : so (Fin 3) R) :
    (soThreeRotEquiv Q x : Matrix (Fin 3) (Fin 3) R) =
      Q.val * (x : Matrix (Fin 3) (Fin 3) R) * Q.valᵀ := by
  obtain ⟨u, rfl⟩ := (TauCeti.soThreeEquiv R).surjective x
  refine Matrix.mulVecLin_injective (LinearMap.ext fun w ↦ ?_)
  have hQQT : Q.val * Q.valᵀ = 1 := Q.property.1.2
  simp only [soThreeRotEquiv_apply_soThreeEquiv, TauCeti.coe_soThreeEquiv, Matrix.mulVecLin_apply,
    TauCeti.crossProductMatrix_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup Q.property]
  rw [Matrix.mulVec_mulVec, hQQT, Matrix.one_mulVec]

theorem soThreeRotEquiv_injective : Function.Injective (soThreeRotEquiv (R := R)) := by
  intro Q₁ Q₂ h; apply Subtype.ext; refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  have hi := congrArg (fun e : so (Fin 3) R ≃ₗ⁅R⁆ so (Fin 3) R ↦
    (TauCeti.soThreeEquiv R).symm (e (TauCeti.soThreeEquiv R (Pi.single i 1)))) h
  simpa using hi

variable (R) in
/-- The inner Lie automorphism subgroup of `so (Fin 3) R` given by the adjoint `SO(3)` action. -/
def soThreeInnerAutSet : Set (so (Fin 3) R ≃ₗ⁅R⁆ so (Fin 3) R) :=
  Set.range (soThreeRotEquiv (R := R))

theorem mem_soThreeInnerAutSet_iff (e : so (Fin 3) R ≃ₗ⁅R⁆ so (Fin 3) R) :
    e ∈ soThreeInnerAutSet R ↔
      ∃ Q : Matrix.specialOrthogonalGroup (Fin 3) R, soThreeRotEquiv Q = e := Iff.rfl

variable (R) in
theorem isAutSubgroup_soThreeInnerAutSet : LieSubalgebra.IsAutSubgroup (soThreeInnerAutSet R) :=
  ⟨⟨1, soThreeRotEquiv_one⟩,
    by rintro _ ⟨Q, rfl⟩; exact ⟨Q⁻¹, (soThreeRotEquiv_symm Q).symm⟩,
    by rintro _ ⟨Q₁, rfl⟩ _ ⟨Q₂, rfl⟩; exact ⟨Q₂ * Q₁, soThreeRotEquiv_mul Q₂ Q₁⟩⟩

variable (R) in
/-- The `SO(3)` inner automorphism set acting on the second factor of `A × so (Fin 3) R`. -/
def prodSoThreeInnerAutSet (A : Type*) [LieRing A] [LieAlgebra R A] :
    Set ((A × so (Fin 3) R) ≃ₗ⁅R⁆ (A × so (Fin 3) R)) :=
  Set.range fun Q : Matrix.specialOrthogonalGroup (Fin 3) R ↦
    (LieEquiv.refl (R := R) (L₁ := A)).prodCongr (soThreeRotEquiv Q)

theorem mem_prodSoThreeInnerAutSet_iff {A : Type*} [LieRing A] [LieAlgebra R A]
    (e : (A × so (Fin 3) R) ≃ₗ⁅R⁆ (A × so (Fin 3) R)) :
    e ∈ prodSoThreeInnerAutSet R A ↔
      ∃ Q : Matrix.specialOrthogonalGroup (Fin 3) R,
        (LieEquiv.refl (R := R) (L₁ := A)).prodCongr (soThreeRotEquiv Q) = e := Iff.rfl

variable (R) in
theorem isAutSubgroup_prodSoThreeInnerAutSet (A : Type*) [LieRing A] [LieAlgebra R A] :
    LieSubalgebra.IsAutSubgroup (prodSoThreeInnerAutSet R A) :=
  ⟨⟨1, by simp⟩,
    by rintro _ ⟨Q, rfl⟩; exact ⟨Q⁻¹, LieEquiv.ext fun _ ↦ by simp⟩,
    by rintro _ ⟨Q₁, rfl⟩ _ ⟨Q₂, rfl⟩; exact ⟨Q₂ * Q₁, LieEquiv.ext fun _ ↦ by simp⟩⟩

end SoThreeRing

section SoThreeField

variable (K : Type*) [Field K]

/-- `so (Fin 3) K` has nondegenerate Killing form whenever `2 ≠ 0` in `K`. -/
theorem isKilling_so_three [NeZero (2 : K)] : LieAlgebra.IsKilling K (so (Fin 3) K) where
  killingCompl_top_eq_bot := by
    rw [eq_bot_iff]; intro x hx; obtain ⟨u, rfl⟩ := (TauCeti.soThreeEquiv K).surjective x
    rw [LieSubmodule.mem_bot]; suffices hu : u = 0 by rw [hu, map_zero]
    ext i
    have h0 := (LieIdeal.mem_killingCompl K (so (Fin 3) K) ⊤).mp hx (soThreeBasis K i)
      (LieSubmodule.mem_top _)
    rw [soThreeBasis_apply, killingForm_soThreeEquiv] at h0
    have hdot : Pi.single i (1 : K) ⬝ᵥ u = u i := by
      fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]
    rw [hdot, mul_eq_zero] at h0; exact h0.resolve_left (neg_ne_zero.mpr (NeZero.ne (2 : K)))

/-- `so (Fin 3) K` is semisimple whenever `2 ≠ 0` in `K`. -/
theorem isSemisimple_so_three [NeZero (2 : K)] : LieAlgebra.IsSemisimple K (so (Fin 3) K) := by
  have : LieAlgebra.IsKilling K (so (Fin 3) K) := isKilling_so_three K
  have : Module.Finite K (so (Fin 3) K) := Module.Finite.of_basis (soThreeBasis K)
  infer_instance

end SoThreeField

section SoThreeReal

/-- Elementary rotation matrix about axis `0` (fixing `e₀`), derivative `-(e₀ ⨯₃ u)` at `0`. -/
noncomputable def rotMat0 (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
  | 0, 0 => 1 | 1, 1 => Real.cos s | 1, 2 => Real.sin s
  | 2, 1 => -Real.sin s | 2, 2 => Real.cos s | _, _ => 0

/-- Elementary rotation matrix about axis `1` (fixing `e₁`), derivative `-(e₁ ⨯₃ u)` at `0`. -/
noncomputable def rotMat1 (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
  | 0, 0 => Real.cos s | 0, 2 => -Real.sin s | 1, 1 => 1
  | 2, 0 => Real.sin s | 2, 2 => Real.cos s | _, _ => 0

/-- Elementary rotation matrix about axis `2` (fixing `e₂`), derivative `-(e₂ ⨯₃ u)` at `0`. -/
noncomputable def rotMat2 (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
  | 0, 0 => Real.cos s | 0, 1 => Real.sin s
  | 1, 0 => -Real.sin s | 1, 1 => Real.cos s | 2, 2 => 1 | _, _ => 0

theorem rotMat0_mulVec (s : ℝ) (u : Fin 3 → ℝ) :
    rotMat0 s *ᵥ u =
      ![u 0, Real.cos s * u 1 + Real.sin s * u 2, -Real.sin s * u 1 + Real.cos s * u 2] := by
  ext i; fin_cases i <;> simp [rotMat0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem rotMat1_mulVec (s : ℝ) (u : Fin 3 → ℝ) :
    rotMat1 s *ᵥ u =
      ![Real.cos s * u 0 - Real.sin s * u 2, u 1, Real.sin s * u 0 + Real.cos s * u 2] := by
  ext i; fin_cases i <;>
    simp [rotMat1, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

theorem rotMat2_mulVec (s : ℝ) (u : Fin 3 → ℝ) :
    rotMat2 s *ᵥ u =
      ![Real.cos s * u 0 + Real.sin s * u 1, -Real.sin s * u 0 + Real.cos s * u 1, u 2] := by
  ext i; fin_cases i <;> simp [rotMat2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem rotMat0_mem_specialOrthogonalGroup (s : ℝ) :
    rotMat0 s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨by ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMat0, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;>
      nlinarith [Real.sin_sq_add_cos_sq s],
    by simp [Matrix.det_fin_three, rotMat0]; nlinarith [Real.sin_sq_add_cos_sq s]⟩

theorem rotMat1_mem_specialOrthogonalGroup (s : ℝ) :
    rotMat1 s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨by ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMat1, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;>
      nlinarith [Real.sin_sq_add_cos_sq s],
    by simp [Matrix.det_fin_three, rotMat1]; nlinarith [Real.sin_sq_add_cos_sq s]⟩

theorem rotMat2_mem_specialOrthogonalGroup (s : ℝ) :
    rotMat2 s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨by ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMat2, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;>
      nlinarith [Real.sin_sq_add_cos_sq s],
    by simp [Matrix.det_fin_three, rotMat2]; nlinarith [Real.sin_sq_add_cos_sq s]⟩

/-- One-parameter subgroup of elementary rotations in `SO(3)` about coordinate axis `i : Fin 3`. -/
noncomputable def rotAxis (i : Fin 3) (s : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  match i with
  | 0 => ⟨rotMat0 s, rotMat0_mem_specialOrthogonalGroup s⟩
  | 1 => ⟨rotMat1 s, rotMat1_mem_specialOrthogonalGroup s⟩
  | 2 => ⟨rotMat2 s, rotMat2_mem_specialOrthogonalGroup s⟩

@[simp] theorem coe_rotAxis_zero_idx (s : ℝ) :
    (rotAxis 0 s : Matrix (Fin 3) (Fin 3) ℝ) = rotMat0 s := rfl

@[simp] theorem coe_rotAxis_one_idx (s : ℝ) :
    (rotAxis 1 s : Matrix (Fin 3) (Fin 3) ℝ) = rotMat1 s := rfl

@[simp] theorem coe_rotAxis_two_idx (s : ℝ) :
    (rotAxis 2 s : Matrix (Fin 3) (Fin 3) ℝ) = rotMat2 s := rfl

@[simp] theorem rotAxis_zero (i : Fin 3) : rotAxis i 0 = 1 := by
  apply Subtype.ext; fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [rotAxis, rotMat0, rotMat1, rotMat2]

theorem rotAxis_add (i : Fin 3) (s t : ℝ) : rotAxis i (s + t) = rotAxis i s * rotAxis i t := by
  apply Subtype.ext; fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [rotAxis, rotMat0, rotMat1, rotMat2, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_add, Real.sin_add] <;> ring

/-- Infinitesimal generator of `rotAxis i s` on `Fin 3 → ℝ`: derivative at `0` is `-(eᵢ ⨯₃ u)`. -/
theorem hasDerivAt_rotAxis_mulVec (i : Fin 3) (u : Fin 3 → ℝ) :
    HasDerivAt (fun s ↦ (rotAxis i s : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u)
      (-(Pi.single i 1 ⨯₃ u)) 0 := by
  rw [hasDerivAt_pi]; intro j; fin_cases i
  · change HasDerivAt (fun s ↦ (rotMat0 s *ᵥ u) j) _ 0; simp_rw [rotMat0_mulVec]; fin_cases j
    · simpa [cross_apply] using hasDerivAt_const (0 : ℝ) (u 0)
    · simpa [cross_apply] using ((Real.hasDerivAt_cos 0).mul_const (u 1)).fun_add
        ((Real.hasDerivAt_sin 0).mul_const (u 2))
    · simpa [cross_apply] using ((Real.hasDerivAt_sin 0).fun_neg.mul_const (u 1)).fun_add
        ((Real.hasDerivAt_cos 0).mul_const (u 2))
  · change HasDerivAt (fun s ↦ (rotMat1 s *ᵥ u) j) _ 0; simp_rw [rotMat1_mulVec]; fin_cases j
    · simpa [cross_apply] using ((Real.hasDerivAt_cos 0).mul_const (u 0)).fun_sub
        ((Real.hasDerivAt_sin 0).mul_const (u 2))
    · simpa [cross_apply] using hasDerivAt_const (0 : ℝ) (u 1)
    · simpa [cross_apply] using ((Real.hasDerivAt_sin 0).mul_const (u 0)).fun_add
        ((Real.hasDerivAt_cos 0).mul_const (u 2))
  · change HasDerivAt (fun s ↦ (rotMat2 s *ᵥ u) j) _ 0; simp_rw [rotMat2_mulVec]; fin_cases j
    · simpa [cross_apply] using ((Real.hasDerivAt_cos 0).mul_const (u 0)).fun_add
        ((Real.hasDerivAt_sin 0).mul_const (u 1))
    · simpa [cross_apply] using ((Real.hasDerivAt_sin 0).fun_neg.mul_const (u 0)).fun_add
        ((Real.hasDerivAt_cos 0).mul_const (u 1))
    · simpa [cross_apply] using hasDerivAt_const (0 : ℝ) (u 2)

/-- In `Fin 3 → ℝ` coordinates via `soThreeEquiv`, the derivative at `s = 0` of
`soThreeRotEquiv (rotAxis i s) x` equals `-⁅soThreeBasis ℝ i, x⁆`. -/
theorem hasDerivAt_soThreeEquiv_symm_rotAxis (i : Fin 3) (x : so (Fin 3) ℝ) :
    HasDerivAt (fun s ↦ (TauCeti.soThreeEquiv ℝ).symm (soThreeRotEquiv (rotAxis i s) x))
      ((TauCeti.soThreeEquiv ℝ).symm (-⁅soThreeBasis ℝ i, x⁆)) 0 := by
  obtain ⟨u, rfl⟩ := (TauCeti.soThreeEquiv ℝ).surjective x
  simpa [soThreeBasis_apply, TauCeti.lie_soThreeEquiv] using hasDerivAt_rotAxis_mulVec i u

section ElementwiseDeriv

open scoped Matrix.Norms.Elementwise

/-- Under the elementwise matrix norm, the derivative at `s = 0` of
`s ↦ (soThreeRotEquiv (rotAxis i s) x : Matrix _ _ ℝ)` equals `-⁅soThreeBasis ℝ i, x⁆`. -/
theorem hasDerivAt_coe_soThreeRotEquiv_rotAxis (i : Fin 3) (x : so (Fin 3) ℝ) :
    HasDerivAt (fun s ↦ (soThreeRotEquiv (rotAxis i s) x : Matrix (Fin 3) (Fin 3) ℝ))
      ((-⁅soThreeBasis ℝ i, x⁆ : so (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 := by
  obtain ⟨u, rfl⟩ := (TauCeti.soThreeEquiv ℝ).surjective x
  have hv := hasDerivAt_pi.mp (hasDerivAt_rotAxis_mulVec i u)
  rw [soThreeBasis_apply, TauCeti.lie_soThreeEquiv, ← map_neg]
  refine hasDerivAt_pi.mpr fun a ↦ hasDerivAt_pi.mpr fun b ↦ ?_
  simp only [soThreeRotEquiv_apply_soThreeEquiv, TauCeti.coe_soThreeEquiv,
    TauCeti.crossProductMatrix_apply]
  fin_cases a <;> fin_cases b
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa using (hv 2).fun_neg
  · simpa using hv 1
  · simpa using hv 2
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa using (hv 0).fun_neg
  · simpa using (hv 1).fun_neg
  · simpa using hv 0
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)

end ElementwiseDeriv

private lemma rot2d_norm_arg (a b : ℝ) :
    Real.cos (⟨a, b⟩ : ℂ).arg * a + Real.sin (⟨a, b⟩ : ℂ).arg * b = Real.sqrt (a ^ 2 + b ^ 2) ∧
      -Real.sin (⟨a, b⟩ : ℂ).arg * a + Real.cos (⟨a, b⟩ : ℂ).arg * b = 0 := by
  set z : ℂ := ⟨a, b⟩
  have hnorm : ‖z‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    simp [z, Complex.norm_def, Complex.normSq_apply, sq]
  by_cases hz : ‖z‖ = 0
  · have hz0 : z = 0 := norm_eq_zero.mp hz
    simp [show a = 0 from congrArg Complex.re hz0, show b = 0 from congrArg Complex.im hz0]
  · have hcos : Real.cos z.arg = a / ‖z‖ :=
      eq_div_of_mul_eq hz (by rw [mul_comm]; exact Complex.norm_mul_cos_arg z)
    have hsin : Real.sin z.arg = b / ‖z‖ :=
      eq_div_of_mul_eq hz (by rw [mul_comm]; exact Complex.norm_mul_sin_arg z)
    have hsq : ‖z‖ ^ 2 = a ^ 2 + b ^ 2 := by rw [hnorm, Real.sq_sqrt (by positivity)]
    exact ⟨by rw [← hnorm, hcos, hsin]; field_simp [hz]; linarith [hsq],
      by rw [hcos, hsin]; field_simp [hz]; ring⟩

/-- **Explicit two-rotation transitivity of `SO(3)` on spheres**: every `u : Fin 3 → ℝ` is
carried to `![‖u‖₂, 0, 0]` by `rotAxis 2 θ₂ * rotAxis 0 θ₁`. -/
theorem exists_rotAxis_mul_rotAxis_mulVec_eq_firstAxis (u : Fin 3 → ℝ) :
    ∃ θ₁ θ₂ : ℝ,
      ((rotAxis 2 θ₂ * rotAxis 0 θ₁ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u =
        ![Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2), 0, 0] := by
  set ρ := Real.sqrt (u 1 ^ 2 + u 2 ^ 2)
  refine ⟨(⟨u 1, u 2⟩ : ℂ).arg, (⟨u 0, ρ⟩ : ℂ).arg, ?_⟩
  have ⟨h1a, h1b⟩ := rot2d_norm_arg (u 1) (u 2); have ⟨h2a, h2b⟩ := rot2d_norm_arg (u 0) ρ
  have hstep1 : rotMat0 (⟨u 1, u 2⟩ : ℂ).arg *ᵥ u = ![u 0, ρ, 0] := by
    rw [rotMat0_mulVec]; ext i; fin_cases i
    · simp
    · simpa [ρ] using h1a
    · simpa [neg_mul] using h1b
  have hstep2 : rotMat2 (⟨u 0, ρ⟩ : ℂ).arg *ᵥ ![u 0, ρ, 0] =
      ![Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2), 0, 0] := by
    rw [rotMat2_mulVec]; ext i; fin_cases i
    · simpa [ρ, Real.sq_sqrt (by positivity : 0 ≤ u 1 ^ 2 + u 2 ^ 2), add_assoc] using h2a
    · simpa [neg_mul] using h2b
    · simp
  rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, coe_rotAxis_zero_idx, coe_rotAxis_two_idx,
    hstep1, hstep2]

/-- **Transitivity of `SO(3)` on spheres**: for every `u : Fin 3 → ℝ`, there exists `Q ∈ SO(3)`
mapping `u` to `![√(u₀² + u₁² + u₂²), 0, 0]`. -/
theorem exists_mem_so3_mulVec_eq_firstAxis (u : Fin 3 → ℝ) :
    ∃ Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u =
        ![Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2), 0, 0] :=
  let ⟨θ₁, θ₂, h⟩ := exists_rotAxis_mul_rotAxis_mulVec_eq_firstAxis u
  ⟨rotAxis 2 θ₂ * rotAxis 0 θ₁, h⟩

/-- **Positive optimal-system witness**: `{e₀}` is an optimal one-dimensional system of
`so (Fin 3) ℝ` under the adjoint `SO(3)` action. -/
theorem isOptimalOneDimSystem_so_three :
    LieAlgebra.IsOptimalOneDimSystem (soThreeInnerAutSet ℝ) {soThreeBasis ℝ 0} := by
  refine ⟨by rintro _ rfl; exact soThreeBasis_ne_zero 0, fun x hx ↦ ?_,
    by rintro _ rfl _ rfl _; rfl⟩
  obtain ⟨u, rfl⟩ := (TauCeti.soThreeEquiv ℝ).surjective x
  have hu : u ≠ 0 := fun h0 ↦ hx (by rw [h0, map_zero])
  obtain ⟨Q, hQ⟩ := exists_mem_so3_mulVec_eq_firstAxis u
  set r : ℝ := Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)
  have hsq_pos : 0 < u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext fun i ↦ by fin_cases i <;> tauto)
    rcases hne with h0 | h1 | h2
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u 1), sq_nonneg (u 2)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u 0), sq_nonneg (u 2)]
    · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (u 0), sq_nonneg (u 1)]
  refine ⟨soThreeBasis ℝ 0, rfl, soThreeRotEquiv Q, ⟨Q, rfl⟩, r,
    (Real.sqrt_pos.mpr hsq_pos).ne', ?_⟩
  rw [soThreeRotEquiv_apply_soThreeEquiv, hQ, soThreeBasis_apply, ← map_smul]
  congr 1; ext i; fin_cases i <;> simp [r]

/-- **Positive optimal subalgebra system witness**: `{oneDimSubalgebra ℝ e₀}` is optimal for
`so (Fin 3) ℝ` under `SO(3)`. -/
theorem isOptimalSubalgebraSystem_so_three :
    LieSubalgebra.IsOptimalSubalgebraSystem (soThreeInnerAutSet ℝ)
      (LieAlgebra.oneDimSubalgebras ℝ (so (Fin 3) ℝ))
      {LieAlgebra.oneDimSubalgebra ℝ (soThreeBasis ℝ 0)} := by
  simpa [Set.image_singleton] using
    isOptimalOneDimSystem_so_three.isOptimalSubalgebraSystem
      (isAutSubgroup_soThreeInnerAutSet ℝ).refl_mem

/-- **Negative optimal-system witness (redundancy)**: `{e₀, e₁}` is not optimal under `SO(3)`. -/
theorem not_isOptimalOneDimSystem_so_three_pair :
    ¬ LieAlgebra.IsOptimalOneDimSystem (soThreeInnerAutSet ℝ)
        {soThreeBasis ℝ 0, soThreeBasis ℝ 1} := by
  intro hopt
  have hrot : soThreeRotEquiv (rotAxis 2 (Real.pi / 2)) (soThreeBasis ℝ 1) =
      (1 : ℝ) • soThreeBasis ℝ 0 := by
    rw [one_smul, soThreeBasis_apply, soThreeBasis_apply, soThreeRotEquiv_apply_soThreeEquiv,
      coe_rotAxis_two_idx, rotMat2_mulVec]
    congr 1; ext i; fin_cases i <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have heq := hopt.2.2 (soThreeBasis ℝ 1) (by simp) (soThreeBasis ℝ 0) (by simp)
    ⟨soThreeRotEquiv (rotAxis 2 (Real.pi / 2)), ⟨rotAxis 2 (Real.pi / 2), rfl⟩, 1, one_ne_zero,
      hrot⟩
  simpa [soThreeBasis] using congrArg ((soThreeBasis ℝ).repr · 0) heq

/-- **Negative optimal-system witness (incompleteness)**: `∅` is not optimal for `so (Fin 3) ℝ`. -/
theorem not_isOptimalOneDimSystem_empty_so_three :
    ¬ LieAlgebra.IsOptimalOneDimSystem (soThreeInnerAutSet ℝ) ∅ := fun hopt ↦
  let ⟨_, hy, _⟩ := hopt.2.1 (soThreeBasis ℝ 0) (soThreeBasis_ne_zero 0); hy

/-- **Negative conjugacy witness**: under `{refl}`, `ℝ ∙ e₀` and `ℝ ∙ e₁` are not conjugate. -/
theorem not_areConjugateUnder_singleton_refl_so_three :
    ¬ LieSubalgebra.AreConjugateUnder ({LieEquiv.refl} : Set (so (Fin 3) ℝ ≃ₗ⁅ℝ⁆ so (Fin 3) ℝ))
        (LieAlgebra.oneDimSubalgebra ℝ (soThreeBasis ℝ 0))
        (LieAlgebra.oneDimSubalgebra ℝ (soThreeBasis ℝ 1)) := by
  rintro ⟨g, hg, hmap⟩; rw [Set.mem_singleton_iff.mp hg] at hmap
  have h01 : LieAlgebra.oneDimSubalgebra ℝ (soThreeBasis ℝ 0) =
      LieAlgebra.oneDimSubalgebra ℝ (soThreeBasis ℝ 1) := by
    simpa [LieAlgebra.map_oneDimSubalgebra] using hmap
  obtain ⟨c, _, hc⟩ := (LieAlgebra.oneDimSubalgebra_eq_iff (soThreeBasis_ne_zero 0)).mp h01
  simpa [soThreeBasis] using congrArg ((soThreeBasis ℝ).repr · 1) hc

end SoThreeReal

end LieAlgebra.Orthogonal

/-! ### Two-dimensional affine Lie algebra: derived series and Killing form -/

namespace TauCeti.LieAlgebra.AffineLine

variable (K : Type*) [CommRing K]

/-- The canonical basis `(dilation K, translation K)` of `AffineLine K`. -/
noncomputable def basis : Basis (Fin 2) K (AffineLine K) :=
  (Basis.finTwoProd K).map (LinearEquiv.refl K (K × K))

@[simp] theorem basis_zero : basis K 0 = dilation K := by ext <;> simp [basis, Basis.finTwoProd]

@[simp] theorem basis_one : basis K 1 = translation K := by ext <;> simp [basis, Basis.finTwoProd]

@[simp] theorem basis_repr_zero (u : AffineLine K) : (basis K).repr u 0 = u.1 := by
  simp [basis, Basis.finTwoProd]

@[simp] theorem basis_repr_one (u : AffineLine K) : (basis K).repr u 1 = u.2 := by
  simp [basis, Basis.finTwoProd]

/-- The sign-reversed basis `(-dilation K, translation K)` of `AffineLine K`, satisfying
`⁅-dilation K, translation K⁆ = -translation K`. -/
noncomputable def negDilationBasis : Basis (Fin 2) K (AffineLine K) :=
  (basis K).map
    { toFun := fun u ↦ (-u.1, u.2), invFun := fun u ↦ (-u.1, u.2)
      left_inv := fun u ↦ by ext <;> simp, right_inv := fun u ↦ by ext <;> simp
      map_add' := fun u v ↦ by ext <;> simp; ring, map_smul' := fun c u ↦ by ext <;> simp }

@[simp] theorem negDilationBasis_zero : negDilationBasis K 0 = -dilation K := by
  ext <;> simp [negDilationBasis]

@[simp] theorem negDilationBasis_one : negDilationBasis K 1 = translation K := by
  ext <;> simp [negDilationBasis]

theorem lie_negDilationBasis :
    ⁅negDilationBasis K 0, negDilationBasis K 1⁆ = -negDilationBasis K 1 := by
  simp [lie_dilation_translation]

/-- The first derived ideal of `AffineLine K` equals `translationIdeal K`. -/
theorem derivedSeries_one :
    _root_.LieAlgebra.derivedSeries K (AffineLine K) 1 = translationIdeal K := by
  refine le_antisymm ?_ ?_
  · rw [_root_.LieAlgebra.derivedSeries_def, _root_.LieAlgebra.derivedSeriesOfIdeal_succ,
      _root_.LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    exact fun u _ v _ ↦ mem_translationIdeal.mpr (fst_lie u v)
  · intro u hu; rw [mem_translationIdeal] at hu
    have hmem : ⁅dilation K, translation K⁆ ∈ _root_.LieAlgebra.derivedSeries K (AffineLine K) 1 :=
      LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    rw [lie_dilation_translation] at hmem
    have hu_eq : u = u.2 • translation K := by ext <;> simp [hu]
    rw [hu_eq]; exact Submodule.smul_mem _ _ hmem

/-- The second derived ideal of `AffineLine K` is `⊥`. -/
theorem derivedSeries_two : _root_.LieAlgebra.derivedSeries K (AffineLine K) 2 = ⊥ := by
  change ⁅_root_.LieAlgebra.derivedSeries K (AffineLine K) 1,
    _root_.LieAlgebra.derivedSeries K (AffineLine K) 1⁆ = ⊥
  rw [derivedSeries_one]; exact lie_translationIdeal_translationIdeal

/-- Every term `derivedSeries K (AffineLine K) (n + 2)` vanishes. -/
theorem derivedSeries_add_two (n : ℕ) :
    _root_.LieAlgebra.derivedSeries K (AffineLine K) (n + 2) = ⊥ := by
  induction n with
  | zero => exact derivedSeries_two K
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, _root_.LieAlgebra.derivedSeries_def,
      _root_.LieAlgebra.derivedSeriesOfIdeal_succ, ← _root_.LieAlgebra.derivedSeries_def, ih]
    simp

/-- `AffineLine K` is solvable (of derived length `≤ 2`). -/
instance instIsSolvable : _root_.LieAlgebra.IsSolvable (AffineLine K) :=
  _root_.LieAlgebra.IsSolvable.mk (derivedSeries_two K)

/-- Over any nontrivial commutative ring `K`, `AffineLine K` is not abelian. -/
theorem not_isLieAbelian [Nontrivial K] : ¬ IsLieAbelian (AffineLine K) := fun hab ↦
  translation_ne_zero K
    ((lie_dilation_translation (K := K)) ▸ hab.trivial (dilation K) (translation K))

/-- **Exact Killing form formula on `AffineLine K`**: `κ((a, b), (c, d)) = a * c`. -/
theorem killingForm_apply (u v : AffineLine K) :
    killingForm K (AffineLine K) u v = u.1 * v.1 := by
  rw [killingForm_apply_apply]
  have : Module.Free K (AffineLine K) := Module.Free.of_basis (basis K)
  have : Module.Finite K (AffineLine K) := Module.Finite.of_basis (basis K)
  rw [LinearMap.trace_eq_matrix_trace K (basis K)]
  have hmat (w : AffineLine K) :
      LinearMap.toMatrix (basis K) (basis K) (_root_.LieAlgebra.ad K (AffineLine K) w) =
        Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 1, 0 => -w.2 | 1, 1 => w.1 | _, _ => 0 := by
    ext i j; rw [LinearMap.toMatrix_apply, _root_.LieAlgebra.ad_apply]
    fin_cases i <;> fin_cases j <;> simp [basis_zero, basis_one]
  rw [LinearMap.toMatrix_comp (basis K) (basis K) (basis K), hmat u, hmat v]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]

/-- In `(dilation K, translation K)`, the Killing form of `AffineLine K` is `diag(1, 0)`. -/
theorem toMatrix_killingForm_basis :
    LinearMap.BilinForm.toMatrix (basis K) (killingForm K (AffineLine K)) =
      Matrix.diagonal ![1, 0] := by
  ext i j; rw [LinearMap.BilinForm.toMatrix_apply, killingForm_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- In `(-dilation K, translation K)`, the Killing form of `AffineLine K` is `diag(1, 0)`. -/
theorem toMatrix_killingForm_negDilationBasis :
    LinearMap.BilinForm.toMatrix (negDilationBasis K) (killingForm K (AffineLine K)) =
      Matrix.diagonal ![1, 0] := by
  ext i j; rw [LinearMap.BilinForm.toMatrix_apply, killingForm_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- **Negative witness for `IsKilling`**: over any nontrivial commutative ring `K`, `translation K`
lies in the radical of the Killing form of `AffineLine K`. -/
theorem not_isKilling [Nontrivial K] : ¬ _root_.LieAlgebra.IsKilling K (AffineLine K) := by
  intro hk
  have hmem : translation K ∈ LieIdeal.killingCompl K (AffineLine K) ⊤ := by
    rw [LieIdeal.mem_killingCompl]; intro u _; rw [killingForm_apply]; simp
  rw [hk.killingCompl_top_eq_bot, LieSubmodule.mem_bot] at hmem
  exact translation_ne_zero K hmem

end TauCeti.LieAlgebra.AffineLine

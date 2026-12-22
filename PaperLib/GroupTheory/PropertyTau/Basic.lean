module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import TauCeti.GroupTheory.PropertyT.KazhdanPair
public import TauCeti.RepresentationTheory.Continuous.SpectralGap
public import TauCeti.RepresentationTheory.Continuous.Transport

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.RepresentationTheory.Continuous.Invariants

/-!
# Lubotzky's Property `(τ)` for Discrete Groups

This file introduces Lubotzky's property `(τ)` for discrete groups in the unitary representation
and spectral-gap framework of `TauCeti.GroupTheory.PropertyT` and
`TauCeti.RepresentationTheory.Continuous.SpectralGap`.

A continuous representation `ρ` of a group `G` *factors through a finite quotient* if its kernel
contains a finite-index normal subgroup (equivalently, its kernel has finite index). A pair
`(S, ε)` of a finite subset `S ⊆ G` and `ε > 0` is a `(τ)`-pair for `G` if every unitary
representation `ρ` of `G` on a complex Hilbert space factoring through a finite quotient
satisfies `ε ^ 2 * ‖v‖ ^ 2 ≤ ∑ s ∈ S, ‖ρ s v - v‖ ^ 2` for all `v ∈ ρ.invariantsᗮ`. A group `G`
has *property `(τ)`* if it admits a `(τ)`-pair.

Because every vector in a representation factoring through a finite quotient generates a
finite-dimensional cyclic subrepresentation, the `(τ)`-pair inequality holds in every universe
and without completeness assumptions.

## Main declarations

* `ContRepresentation.FactorsThroughFiniteQuotient`: predicate that a continuous representation
  factors through a finite quotient of `G`.
* `ContRepresentation.factorsThroughFiniteQuotient_iff_ker_finiteIndex`: characterization via
  finite index of the representation kernel.
* `ContRepresentation.ofPerm`: unitary permutation representation on `EuclideanSpace ℂ α`
  induced by a homomorphism `φ : G →* Equiv.Perm α`.
* `Group.IsTauPair`, `Group.HasPropertyTau`: `(τ)`-pairs and Lubotzky's property `(τ)`.
* `Group.IsTauPair.norm_sq_le`: universe-independent and completeness-free quadratic lower bound
  via finite-dimensional cyclic reduction.
* `Group.IsTauPair.schreier_spectral_gap_of_fintype`,
  `Group.IsTauPair.schreier_spectral_gap_sub_avg_of_fintype`,
  `Group.IsTauPair.schreier_spectral_gap`, `Group.IsTauPair.schreier_spectral_gap_sub_avg`:
  uniform $L^2$ Poincaré / spectral-gap inequalities on finite transitive `G`-sets and Schreier
  graphs.
* `Group.IsTauPair.schreier_cut_expansion_sdiff`,
  `Group.IsTauPair.schreier_cut_expansion_symmDiff`,
  `Group.IsTauPair.schreier_cheeger_expansion`: combinatorial `{0, 1}` cut and Cheeger edge-boundary
  expansion inequalities on finite transitive `G`-sets.
* `Group.HasPropertyTau.exists_isTauPair_of_closure_eq_top`: generating-set invariance of
  property `(τ)`.
* `Subgroup.IsKazhdanPair.isTauPair`, `Subgroup.RelativePropertyT.hasPropertyTau`: Kazhdan's
  property `(T)` implies Lubotzky's property `(τ)`.
* `Group.hasPropertyTau_of_finite`, `Group.HasPropertyTau.of_surjective`,
  `MulEquiv.hasPropertyTau_iff`: finiteness, quotient permanence, and isomorphism invariance.
* `Group.hasPropertyTau_multiplicative_zmod_two`, `Group.hasPropertyTau_perm_fin_three`,
  `Group.not_hasPropertyTau_multiplicative_int`: nontrivial positive and negative witnesses.

## References

* Michael Chapman, Alexander Lubotzky, *Stability of Homomorphisms, Coverings and Cocycles II:
  Examples, Applications and Open problems*, arXiv:2311.06706 (2023) (source licensed under CC
  BY 4.0).
-/

public section

open scoped InnerProductSpace Pointwise symmDiff

universe u v w

/-! ### Representations factoring through a finite quotient -/

namespace ContRepresentation

section FiniteQuotient

variable {𝕜 G V : Type*} [Ring 𝕜] [Group G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module 𝕜 V]

/-- A continuous representation of a group `G` *factors through a finite quotient* if there exists
a finite-index normal subgroup of `G` acting trivially on `V`. -/
def FactorsThroughFiniteQuotient (ρ : ContRepresentation 𝕜 G V) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ g ∈ N, ∀ v : V, ρ g v = v

/-- Definitional unfolding of `ContRepresentation.FactorsThroughFiniteQuotient`. -/
theorem factorsThroughFiniteQuotient_def (ρ : ContRepresentation 𝕜 G V) :
    ρ.FactorsThroughFiniteQuotient ↔
      ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ g ∈ N, ∀ v : V, ρ g v = v :=
  Iff.rfl

/-- A continuous representation factors through a finite quotient if and only if the kernel of its
underlying group homomorphism has finite index. -/
theorem factorsThroughFiniteQuotient_iff_ker_finiteIndex (ρ : ContRepresentation 𝕜 G V) :
    ρ.FactorsThroughFiniteQuotient ↔ (MonoidHom.ker ρ.toMonoidHom).FiniteIndex := by
  constructor
  · rintro ⟨N, _, hN_fin, hN⟩
    exact Subgroup.finiteIndex_of_le fun g hg ↦
      MonoidHom.mem_ker.mpr (ContinuousLinearMap.ext (hN g hg))
  · intro hker
    refine ⟨MonoidHom.ker ρ.toMonoidHom, MonoidHom.normal_ker _, hker, fun g hg v ↦ ?_⟩
    have hg' : ρ g = 1 := MonoidHom.mem_ker.mp hg
    simp [hg']

/-- The trivial representation always factors through a finite quotient. -/
@[simp]
theorem factorsThroughFiniteQuotient_trivial :
    (ContRepresentation.trivial 𝕜 G V).FactorsThroughFiniteQuotient :=
  ⟨⊤, inferInstance, inferInstance, fun _ _ _ ↦ rfl⟩

/-- Every continuous representation of a finite group factors through a finite quotient. -/
theorem factorsThroughFiniteQuotient_of_finite [Finite G] (ρ : ContRepresentation 𝕜 G V) :
    ρ.FactorsThroughFiniteQuotient :=
  ⟨⊥, inferInstance, inferInstance, fun g hg v ↦ by rw [Subgroup.mem_bot.mp hg, map_one]; rfl⟩

/-- Pulling back a representation factoring through a finite quotient along a group homomorphism
preserves factoring through a finite quotient. -/
theorem FactorsThroughFiniteQuotient.restrict {K : Type*} [Group K]
    {ρ : ContRepresentation 𝕜 G V} (hρ : ρ.FactorsThroughFiniteQuotient) (f : K →* G) :
    (ρ.restrict f).FactorsThroughFiniteQuotient := by
  obtain ⟨N, hN_norm, hN_fin, hN⟩ := hρ
  have hnorm : (N.comap f).Normal := ⟨fun k hk g ↦ by
    change f (g * k * g⁻¹) ∈ N
    rw [map_mul, map_mul, map_inv]
    exact hN_norm.conj_mem _ hk _⟩
  have hfin : (N.comap f).FiniteIndex := by
    have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
    let ψ : K ⧸ (N.comap f) → G ⧸ N := Quotient.map' f fun a b hab ↦ by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      simpa [map_mul, map_inv] using hab
    have hinj : Function.Injective ψ := fun x y hxy ↦
      Quotient.inductionOn₂ x y (fun a b h ↦ by
        rw [Quotient.eq'']
        have h' := Quotient.exact' h
        rw [QuotientGroup.leftRel_apply] at h' ⊢
        simpa [map_mul, map_inv] using h') hxy
    have : Finite (K ⧸ (N.comap f)) := Finite.of_injective ψ hinj
    exact Subgroup.finiteIndex_of_finite_quotient
  exact ⟨N.comap f, hnorm, hfin, fun k hk v ↦ hN (f k) hk v⟩

/-- If the restriction of `ρ` along a surjective group homomorphism factors through a finite
quotient, then `ρ` itself factors through a finite quotient. -/
theorem FactorsThroughFiniteQuotient.of_surjective_restrict {K : Type*} [Group K]
    {ρ : ContRepresentation 𝕜 G V} {f : K →* G} (hf : Function.Surjective f)
    (hρ : (ρ.restrict f).FactorsThroughFiniteQuotient) :
    ρ.FactorsThroughFiniteQuotient := by
  obtain ⟨N, hN_norm, hN_fin, hN⟩ := hρ
  have hnorm : (N.map f).Normal := Subgroup.Normal.map hN_norm f hf
  have hfin : (N.map f).FiniteIndex := by
    have : Finite (K ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
    let ψ : K ⧸ N → G ⧸ (N.map f) := Quotient.map' f fun a b hab ↦ by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact ⟨a⁻¹ * b, hab, by simp⟩
    have hsurj : Function.Surjective ψ := fun x ↦
      Quotient.inductionOn x fun g ↦ by obtain ⟨k, rfl⟩ := hf g; exact ⟨Quotient.mk'' k, rfl⟩
    have : Finite (G ⧸ (N.map f)) := Finite.of_surjective ψ hsurj
    exact Subgroup.finiteIndex_of_finite_quotient
  refine ⟨N.map f, hnorm, hfin, fun g hg v ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := hg
  exact hN k hk v

/-- For a surjective group homomorphism `f`, `ρ.restrict f` factors through a finite quotient if
and only if `ρ` does. -/
theorem factorsThroughFiniteQuotient_restrict_iff_of_surjective {K : Type*} [Group K]
    (ρ : ContRepresentation 𝕜 G V) {f : K →* G} (hf : Function.Surjective f) :
    (ρ.restrict f).FactorsThroughFiniteQuotient ↔ ρ.FactorsThroughFiniteQuotient :=
  ⟨fun h ↦ h.of_surjective_restrict hf, fun h ↦ h.restrict f⟩

/-- A subrepresentation of a representation factoring through a finite quotient also factors
through a finite quotient. -/
theorem FactorsThroughFiniteQuotient.subrepresentation {ρ : ContRepresentation 𝕜 G V}
    (hρ : ρ.FactorsThroughFiniteQuotient) {W : Submodule 𝕜 V}
    (hW : ∀ g, ∀ v ∈ W, ρ g v ∈ W) :
    (ρ.subrepresentation W hW).FactorsThroughFiniteQuotient := by
  obtain ⟨N, hN_norm, hN_fin, hN⟩ := hρ
  exact ⟨N, hN_norm, hN_fin, fun g hg v ↦
    Subtype.ext (by rw [coe_subrepresentation_apply, hN g hg v.val])⟩

/-- Every orbit of a representation factoring through a finite quotient is finite. -/
theorem FactorsThroughFiniteQuotient.finite_orbit {ρ : ContRepresentation 𝕜 G V}
    (hρ : ρ.FactorsThroughFiniteQuotient) (v : V) :
    (Set.range fun g : G ↦ ρ g v).Finite := by
  obtain ⟨N, _, hN_fin, hN⟩ := hρ
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  let ψ : G ⧸ N → V := fun q ↦
    Quotient.liftOn' q (fun g : G ↦ ρ g v) fun a b hab ↦ by
      rw [QuotientGroup.leftRel_apply] at hab
      have hact : ρ a (ρ (a⁻¹ * b) v) = ρ b v := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
          mul_inv_cancel_left]
      rw [hN (a⁻¹ * b) hab v] at hact
      exact hact
  refine (Set.finite_range ψ).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨Quotient.mk'' g, rfl⟩

end FiniteQuotient

section Congr

variable {𝕜 G V W : Type*} [NormedField 𝕜] [Group G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- Transporting along a continuous linear equivalence preserves factoring through a finite
quotient. -/
theorem FactorsThroughFiniteQuotient.congr {ρ : ContRepresentation 𝕜 G V}
    (hρ : ρ.FactorsThroughFiniteQuotient) (e : V ≃L[𝕜] W) :
    (ContinuousLinearEquiv.congr e ρ).FactorsThroughFiniteQuotient := by
  obtain ⟨N, hN_norm, hN_fin, hN⟩ := hρ
  exact ⟨N, hN_norm, hN_fin, fun g hg w ↦ by
    rw [ContinuousLinearEquiv.congr_apply, hN g hg (e.symm w), e.apply_symm_apply]⟩

end Congr

section FiniteQuotientWitness

/-- Non-tautology witness: the scaling representation `n ↦ (2 ^ n) • 1` of `Multiplicative ℤ` on
`ℝ` does not factor through any finite quotient. -/
theorem exists_not_factorsThroughFiniteQuotient :
    ∃ ρ : ContRepresentation ℝ (Multiplicative ℤ) ℝ, ¬ ρ.FactorsThroughFiniteQuotient := by
  let ρ : ContRepresentation ℝ (Multiplicative ℤ) ℝ :=
    .ofMonoidHom
      { toFun g := ((2 : ℝ) ^ (Multiplicative.toAdd g)) • (1 : ℝ →L[ℝ] ℝ)
        map_one' := by simp
        map_mul' g h := ContinuousLinearMap.ext fun x ↦ by
          simp only [toAdd_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
            one_apply_eq_self, smul_eq_mul]
          ring }
  refine ⟨ρ, fun hfin ↦ ?_⟩
  rw [factorsThroughFiniteQuotient_iff_ker_finiteIndex] at hfin
  have hker : MonoidHom.ker ρ.toMonoidHom = ⊥ := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_bot]
    refine ⟨fun hg ↦ ?_, fun hg ↦ by rw [hg, map_one]⟩
    have h1 : ρ g 1 = 1 := by have hg' : ρ g = 1 := hg; simp [hg']
    change (2 : ℝ) ^ (Multiplicative.toAdd g) * 1 = 1 at h1
    rw [mul_one, zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)] at h1
    exact Multiplicative.toAdd.injective (by simpa using h1)
  rw [hker] at hfin
  have : Finite (Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ))) :=
    Subgroup.finite_quotient_of_finiteIndex
  have : Finite (Multiplicative ℤ) := Finite.of_equiv _ QuotientGroup.quotientBot.toEquiv
  exact not_finite (Multiplicative ℤ)

end FiniteQuotientWitness

/-! ### Permutation unitary representations on finite sets -/

section Permutation

variable {G : Type u} [Group G] {α : Type v} [Fintype α]

/-- The unitary permutation representation of `G` on `EuclideanSpace ℂ α` induced by a group
homomorphism `φ : G →* Equiv.Perm α`, acting by `(ofPerm φ g v) i = v ((φ g)⁻¹ i)`. -/
noncomputable def ofPerm (φ : G →* Equiv.Perm α) :
    ContRepresentation ℂ G (EuclideanSpace ℂ α) :=
  .ofMonoidHom
    { toFun g :=
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (φ g)).toContinuousLinearEquiv :
          EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α)
      map_one' := ContinuousLinearMap.ext fun v ↦ by
        ext i
        simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.Perm.one_def]
      map_mul' g h := ContinuousLinearMap.ext fun v ↦ by
        ext i
        simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.Perm.mul_def] }

/-- Evaluation of `ContRepresentation.ofPerm` at a coordinate. -/
@[simp]
theorem ofPerm_apply_apply (φ : G →* Equiv.Perm α) (g : G) (v : EuclideanSpace ℂ α) (i : α) :
    ofPerm φ g v i = v ((φ g)⁻¹ i) := by
  change (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (φ g) v) i = v ((φ g)⁻¹ i)
  simp [LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The permutation representation `ContRepresentation.ofPerm` is unitary. -/
theorem isUnitary_ofPerm (φ : G →* Equiv.Perm α) : (ofPerm φ).IsUnitary := by
  rw [isUnitary_iff_norm_map]
  intro g v
  exact (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (φ g)).norm_map v

/-- The permutation representation `ContRepresentation.ofPerm` on a finite set always factors
through a finite quotient. -/
theorem factorsThroughFiniteQuotient_ofPerm (φ : G →* Equiv.Perm α) :
    (ofPerm φ).FactorsThroughFiniteQuotient := by
  have : Finite (G ⧸ MonoidHom.ker φ) :=
    Finite.of_injective (QuotientGroup.kerLift φ) (QuotientGroup.kerLift_injective φ)
  refine ⟨MonoidHom.ker φ, MonoidHom.normal_ker φ, Subgroup.finiteIndex_of_finite_quotient,
    fun g hg v ↦ ?_⟩
  ext i
  rw [ofPerm_apply_apply, MonoidHom.mem_ker.mp hg, inv_one, Equiv.Perm.coe_one, id]

/-- For a transitive permutation action `φ : G →* Equiv.Perm α`, every invariant vector of
`ContRepresentation.ofPerm φ` is constant. -/
theorem ofPerm_invariant_eq_const {φ : G →* Equiv.Perm α}
    (htrans : ∀ i j : α, ∃ g : G, φ g i = j)
    {w : EuclideanSpace ℂ α} (hw : w ∈ (ofPerm φ).invariants) (i j : α) :
    w i = w j := by
  obtain ⟨g, hgi⟩ := htrans i j
  have hwg := congrArg (fun u : EuclideanSpace ℂ α ↦ u j) (hw g)
  have hinv : (φ g)⁻¹ j = i := by
    rw [← hgi]
    exact (φ g).symm_apply_apply i
  rw [ofPerm_apply_apply, hinv] at hwg
  exact hwg

end Permutation

end ContRepresentation

/-! ### `(τ)`-pairs and Lubotzky's Property `(τ)` -/

namespace Group

/-- A pair `(S, ε)` of a finite subset `S ⊆ G` and a real number `ε` is a *(τ)-pair* for `G`
if `0 < ε` and every unitary representation of `G` on a complex Hilbert space in universe `u`
that factors through a finite quotient satisfies
`ε ^ 2 * ‖v‖ ^ 2 ≤ ∑ s ∈ S, ‖ρ s v - v‖ ^ 2` for every vector `v ∈ ρ.invariantsᗮ`. -/
def IsTauPair (G : Type u) [Group G] (S : Finset G) (ε : ℝ) : Prop :=
  0 < ε ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (ρ : ContRepresentation ℂ G H), ρ.IsUnitary → ρ.FactorsThroughFiniteQuotient →
        ∀ v ∈ ρ.invariantsᗮ, ε ^ 2 * ‖v‖ ^ 2 ≤ ∑ s ∈ S, ‖ρ s v - v‖ ^ 2

/-- A discrete group `G` has *Lubotzky's property `(τ)`* if it admits a `(τ)`-pair `(S, ε)`. -/
def HasPropertyTau (G : Type u) [Group G] : Prop :=
  ∃ (S : Finset G) (ε : ℝ), Group.IsTauPair G S ε

/-- Definitional unfolding of `Group.IsTauPair`. -/
theorem isTauPair_def {G : Type u} [Group G] (S : Finset G) (ε : ℝ) :
    Group.IsTauPair G S ε ↔
      0 < ε ∧
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (ρ : ContRepresentation ℂ G H), ρ.IsUnitary → ρ.FactorsThroughFiniteQuotient →
            ∀ v ∈ ρ.invariantsᗮ, ε ^ 2 * ‖v‖ ^ 2 ≤ ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 :=
  Iff.rfl

/-- Definitional unfolding of `Group.HasPropertyTau`. -/
theorem hasPropertyTau_def (G : Type u) [Group G] :
    Group.HasPropertyTau G ↔ ∃ (S : Finset G) (ε : ℝ), Group.IsTauPair G S ε :=
  Iff.rfl

/-- The spectral-gap constant of a `(τ)`-pair is strictly positive. -/
theorem IsTauPair.pos {G : Type u} [Group G] {S : Finset G} {ε : ℝ}
    (hτ : Group.IsTauPair G S ε) : 0 < ε :=
  hτ.1

/-- Existence of a `(τ)`-pair witnesses property `(τ)`. -/
theorem IsTauPair.hasPropertyTau {G : Type u} [Group G] {S : Finset G} {ε : ℝ}
    (hτ : Group.IsTauPair G S ε) : Group.HasPropertyTau G :=
  ⟨S, ε, hτ⟩

/-- Enlarging the finite subset or shrinking the positive constant preserves being a `(τ)`-pair. -/
theorem IsTauPair.mono {G : Type u} [Group G] {S S' : Finset G} {ε ε' : ℝ}
    (hτ : Group.IsTauPair G S ε) (hS : S ⊆ S') (hε' : 0 < ε') (hle : ε' ≤ ε) :
    Group.IsTauPair G S' ε' := by
  refine ⟨hε', fun H _ _ _ ρ hunit hfin v hv ↦ ?_⟩
  calc
    ε' ^ 2 * ‖v‖ ^ 2 ≤ ε ^ 2 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε'.le hle 2) (sq_nonneg _)
    _ ≤ ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 := hτ.2 H ρ hunit hfin v hv
    _ ≤ ∑ s ∈ S', ‖ρ s v - v‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ sq_nonneg _

/-- Finite-dimensional cyclic reduction into any target universe `w`. -/
private theorem cyclic_reduction {G : Type u} [Group G]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : ContRepresentation ℂ G H) (hunit : ρ.IsUnitary)
    (hfin : ρ.FactorsThroughFiniteQuotient) {v : H} (hv : v ∈ ρ.invariantsᗮ) :
    ∃ (d : ℕ) (τ : ContRepresentation ℂ G (EuclideanSpace ℂ (ULift.{w} (Fin d))))
      (x : EuclideanSpace ℂ (ULift.{w} (Fin d))),
      τ.IsUnitary ∧ τ.FactorsThroughFiniteQuotient ∧ x ∈ τ.invariantsᗮ ∧
        ‖x‖ = ‖v‖ ∧ ∀ g : G, ‖τ g x - x‖ = ‖ρ g v - v‖ := by
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range fun g : G ↦ ρ g v)
  have hW : ∀ g : G, ∀ u ∈ W, ρ g u ∈ W := fun g u hu ↦
    Submodule.span_induction (p := fun u _ ↦ ρ g u ∈ W)
      (fun u hu ↦ by
        obtain ⟨h, rfl⟩ := hu
        refine Submodule.subset_span ⟨g * h, ?_⟩
        dsimp only
        rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply])
      (by simp) (fun x y _ _ hx hy ↦ by rw [map_add]; exact W.add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact W.smul_mem c hx) hu
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (hfin.finite_orbit v)
  let σ : ContRepresentation ℂ G W := ρ.subrepresentation W hW
  let d : ℕ := Module.finrank ℂ W
  let e : W ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ULift.{w} (Fin d)) :=
    ((stdOrthonormalBasis ℂ W).reindex Equiv.ulift.symm).repr
  let τ : ContRepresentation ℂ G (EuclideanSpace ℂ (ULift.{w} (Fin d))) :=
    ContinuousLinearEquiv.congr e.toContinuousLinearEquiv σ
  let vW : W := ⟨v, Submodule.subset_span ⟨1, by simp⟩⟩
  refine ⟨d, τ, e vW, (hunit.subrepresentation hW).congr e,
    (hfin.subrepresentation hW).congr e.toContinuousLinearEquiv, ?_, by rw [e.norm_map]; rfl, ?_⟩
  · rw [Submodule.mem_orthogonal]
    intro y hy
    have hyW : (e.symm y : H) ∈ ρ.invariants := fun g ↦ by
      have hgy := congrArg e.symm (hy g)
      rw [ContinuousLinearEquiv.congr_apply] at hgy
      change e.symm (e (σ g (e.symm y))) = e.symm y at hgy
      rw [e.symm_apply_apply] at hgy
      simpa [σ, ContRepresentation.coe_subrepresentation_apply] using congrArg Subtype.val hgy
    rw [← e.apply_symm_apply y, e.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).mp hv (e.symm y : H) hyW
  · intro g
    have hsub : τ g (e vW) - e vW = e (σ g vW - vW) := by
      rw [ContinuousLinearEquiv.congr_apply]
      change e (σ g (e.symm (e vW))) - e vW = e (σ g vW - vW)
      rw [e.symm_apply_apply, map_sub]
    rw [hsub, e.norm_map, ← Submodule.norm_coe, AddSubgroupClass.coe_sub,
      ContRepresentation.coe_subrepresentation_apply]

/-- **Universe-independent `(τ)`-pair bound.** A `(τ)`-pair `(S, ε)` yields
`ε ^ 2 * ‖v‖ ^ 2 ≤ ∑ s ∈ S, ‖ρ s v - v‖ ^ 2` for every unitary representation `ρ` factoring
through a finite quotient on any complex inner product space `H`, in any universe and without
completeness assumptions. -/
theorem IsTauPair.norm_sq_le {G : Type u} [Group G] {S : Finset G} {ε : ℝ}
    (hτ : Group.IsTauPair G S ε)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : ContRepresentation ℂ G H) (hunit : ρ.IsUnitary)
    (hfin : ρ.FactorsThroughFiniteQuotient) {v : H} (hv : v ∈ ρ.invariantsᗮ) :
    ε ^ 2 * ‖v‖ ^ 2 ≤ ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 := by
  obtain ⟨d, τ, x, hτ_unit, hτ_fin, hx, hnx, hdisp⟩ :=
    cyclic_reduction.{u, v, u} ρ hunit hfin hv
  simpa only [hnx, hdisp] using
    hτ.2 (EuclideanSpace ℂ (ULift.{u} (Fin d))) τ hτ_unit hτ_fin x hx

/-- Every unitary representation factoring through a finite quotient of a group with a `(τ)`-pair
has spectral gap in the sense of `ContRepresentation.HasSpectralGap`. -/
theorem IsTauPair.hasSpectralGap {G : Type u} [Group G] {S : Finset G} {ε : ℝ}
    (hτ : Group.IsTauPair G S ε)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : ContRepresentation ℂ G H) (hunit : ρ.IsUnitary)
    (hfin : ρ.FactorsThroughFiniteQuotient) :
    ρ.HasSpectralGap := by
  rw [ContRepresentation.hasSpectralGap_def]
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hτ.1
  refine ⟨S, (ε ^ 2)⁻¹, inv_pos.mpr hε2, fun v hv ↦ ?_⟩
  calc
    ‖v‖ ^ 2 = (ε ^ 2)⁻¹ * (ε ^ 2 * ‖v‖ ^ 2) := by rw [inv_mul_cancel_left₀ hε2.ne']
    _ ≤ (ε ^ 2)⁻¹ * ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hτ.norm_sq_le ρ hunit hfin hv) (inv_nonneg.mpr hε2.le)

/-! ### Schreier / finite-action spectral gap -/

/-- **Schreier spectral gap (general finite type).** If `(S, ε)` is a `(τ)`-pair for `G` and
`φ : G →* Equiv.Perm α` acts transitively on a finite type `α`, then every mean-zero real function
`f : α → ℝ` satisfies `ε ^ 2 * ∑ i, (f i) ^ 2 ≤ ∑ s ∈ S, ∑ i, (f (φ s i) - f i) ^ 2`. -/
theorem IsTauPair.schreier_spectral_gap_of_fintype {G : Type u} [Group G] {S : Finset G} {ε : ℝ}
    (hτ : Group.IsTauPair G S ε) {α : Type v} [Fintype α]
    (φ : G →* Equiv.Perm α) (htrans : ∀ i j : α, ∃ g : G, φ g i = j)
    (f : α → ℝ) (hsum : ∑ i : α, f i = 0) :
    ε ^ 2 * ∑ i : α, (f i) ^ 2 ≤ ∑ s ∈ S, ∑ i : α, (f (φ s i) - f i) ^ 2 := by
  let v : EuclideanSpace ℂ α := WithLp.toLp 2 (fun i : α ↦ (f i : ℂ))
  have hv_orth : v ∈ (ContRepresentation.ofPerm φ).invariantsᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rcases isEmpty_or_nonempty α with hα | hne
    · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    · obtain ⟨i₀⟩ := hne
      have hconst : ∀ i : α, w i = w i₀ := fun i ↦
        ContRepresentation.ofPerm_invariant_eq_const htrans hw i i₀
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      calc
        ∑ i : α, v i * star (w i)
            = ∑ i : α, (f i : ℂ) * star (w i₀) :=
              Finset.sum_congr rfl fun i _ ↦ by simp [v, hconst i]
        _ = (∑ i : α, (f i : ℂ)) * star (w i₀) := (Finset.sum_mul _ _ _).symm
        _ = ((∑ i : α, f i : ℝ) : ℂ) * star (w i₀) := by rw [Complex.ofReal_sum]
        _ = 0 := by rw [hsum, Complex.ofReal_zero, zero_mul]
  have hbound := hτ.norm_sq_le (ContRepresentation.ofPerm φ)
    (ContRepresentation.isUnitary_ofPerm φ)
    (ContRepresentation.factorsThroughFiniteQuotient_ofPerm φ) hv_orth
  have hnorm_v : ‖v‖ ^ 2 = ∑ i : α, (f i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [v]
  have hnorm_disp (s : G) :
      ‖ContRepresentation.ofPerm φ s v - v‖ ^ 2 = ∑ i : α, (f (φ s i) - f i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 :
        ∑ i : α, ‖(ContRepresentation.ofPerm φ s v - v) i‖ ^ 2 =
          ∑ i : α, (f ((φ s)⁻¹ i) - f i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        change ‖ContRepresentation.ofPerm φ s v i - v i‖ ^ 2 = _
        rw [ContRepresentation.ofPerm_apply_apply]
        change ‖(f ((φ s)⁻¹ i) : ℂ) - (f i : ℂ)‖ ^ 2 = _
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h1, ← Equiv.sum_comp (φ s)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hinv : (φ s)⁻¹ (φ s i) = i := (φ s).symm_apply_apply i
      rw [hinv]
      ring
  rw [hnorm_v] at hbound
  simpa only [hnorm_disp] using hbound

/-- **Schreier spectral gap (general nonempty finite type, arbitrary functions).** If `(S, ε)` is a
`(τ)`-pair for `G` and `φ : G →* Equiv.Perm α` acts transitively on a nonempty finite type `α`,
then every real function `f : α → ℝ` satisfies
`ε ^ 2 * ∑ x, (f x - (∑ y, f y) / Fintype.card α) ^ 2 ≤ ∑ s ∈ S, ∑ x, (f (φ s x) - f x) ^ 2`. -/
theorem IsTauPair.schreier_spectral_gap_sub_avg_of_fintype {G : Type u} [Group G] {S : Finset G}
    {ε : ℝ} (hτ : Group.IsTauPair G S ε) {α : Type v} [Fintype α] [Nonempty α]
    (φ : G →* Equiv.Perm α) (htrans : ∀ i j : α, ∃ g : G, φ g i = j)
    (f : α → ℝ) :
    ε ^ 2 * ∑ x : α, (f x - (∑ y : α, f y) / (Fintype.card α : ℝ)) ^ 2 ≤
      ∑ s ∈ S, ∑ x : α, (f (φ s x) - f x) ^ 2 := by
  let μ : ℝ := (∑ y : α, f y) / (Fintype.card α : ℝ)
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean : ∑ x : α, (f x - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [μ, mul_div_cancel₀ _ hcard_ne]
  simpa only [sub_sub_sub_cancel_right] using
    hτ.schreier_spectral_gap_of_fintype φ htrans (fun x ↦ f x - μ) hmean

/-- **Schreier spectral gap on `Fin n` (mean-zero functions).** If `(S, ε)` is a `(τ)`-pair for
`G` and `φ : G →* Equiv.Perm (Fin n)` acts transitively on `Fin n`, then every mean-zero function
`f : Fin n → ℝ` satisfies
`ε ^ 2 * ∑ i, (f i) ^ 2 ≤ ∑ s ∈ S, ∑ i, (f (φ s i) - f i) ^ 2`. -/
theorem IsTauPair.schreier_spectral_gap {G : Type u} [Group G] {S : Finset G} {ε : ℝ}
    (hτ : Group.IsTauPair G S ε) {n : ℕ}
    (φ : G →* Equiv.Perm (Fin n)) (htrans : ∀ i j : Fin n, ∃ g : G, φ g i = j)
    (f : Fin n → ℝ) (hsum : ∑ i : Fin n, f i = 0) :
    ε ^ 2 * ∑ i : Fin n, (f i) ^ 2 ≤ ∑ s ∈ S, ∑ i : Fin n, (f (φ s i) - f i) ^ 2 :=
  hτ.schreier_spectral_gap_of_fintype φ htrans f hsum

/-- **Schreier spectral gap on `Fin n` (arbitrary functions).** If `(S, ε)` is a `(τ)`-pair for
`G`, `0 < n`, and `φ : G →* Equiv.Perm (Fin n)` acts transitively on `Fin n`, then every function
`f : Fin n → ℝ` satisfies
`ε ^ 2 * ∑ i, (f i - (∑ j, f j) / n) ^ 2 ≤ ∑ s ∈ S, ∑ i, (f (φ s i) - f i) ^ 2`. -/
theorem IsTauPair.schreier_spectral_gap_sub_avg {G : Type u} [Group G] {S : Finset G} {ε : ℝ}
    (hτ : Group.IsTauPair G S ε) {n : ℕ} (hn : 0 < n)
    (φ : G →* Equiv.Perm (Fin n)) (htrans : ∀ i j : Fin n, ∃ g : G, φ g i = j)
    (f : Fin n → ℝ) :
    ε ^ 2 * ∑ i : Fin n, (f i - (∑ j : Fin n, f j) / (n : ℝ)) ^ 2 ≤
      ∑ s ∈ S, ∑ i : Fin n, (f (φ s i) - f i) ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [Fintype.card_fin] using hτ.schreier_spectral_gap_sub_avg_of_fintype φ htrans f

/-- Cardinality of the symmetric difference `(σ • A) ∆ A` under a permutation `σ : Equiv.Perm α` is
twice the cardinality of the one-sided boundary `(σ • A) \ A`. -/
private theorem card_perm_smul_symmDiff_eq_two_mul_card_sdiff {α : Type v} [DecidableEq α]
    (σ : Equiv.Perm α) (A : Finset α) :
    ((σ • A) ∆ A).card = 2 * ((σ • A) \ A).card := by
  have hdisj : Disjoint ((σ • A) \ A) (A \ (σ • A)) := disjoint_sdiff_sdiff
  have hcard_union : ((σ • A) ∆ A).card = ((σ • A) \ A).card + (A \ (σ • A)).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
  have heq : (A \ (σ • A)).card = ((σ • A) \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter (σ • A) A
    have h2 := Finset.card_sdiff_add_card_inter A (σ • A)
    rw [Finset.card_smul_finset] at h1
    rw [Finset.inter_comm A (σ • A)] at h2
    omega
  omega

/-- **Schreier combinatorial `{0, 1}` cut expansion (one-sided boundary).** If `(S, ε)` is a
`(τ)`-pair for `G` and `φ : G →* Equiv.Perm α` acts transitively on a nonempty finite type `α`,
then every subset `A : Finset α` satisfies
`(ε ^ 2 / 2) * (A.card * (Fintype.card α - A.card)) / Fintype.card α ≤`
`∑ s ∈ S, ((φ s • A) \ A).card`. -/
theorem IsTauPair.schreier_cut_expansion_sdiff {G : Type u} [Group G] {S : Finset G} {ε : ℝ}
    (hτ : Group.IsTauPair G S ε) {α : Type v} [Fintype α] [Nonempty α] [DecidableEq α]
    (φ : G →* Equiv.Perm α) (htrans : ∀ i j : α, ∃ g : G, φ g i = j)
    (A : Finset α) :
    (ε ^ 2 / 2) * ((A.card : ℝ) * ((Fintype.card α - A.card : ℕ) : ℝ)) / (Fintype.card α : ℝ) ≤
      ∑ s ∈ S, (((φ s • A) \ A).card : ℝ) := by
  let f : α → ℝ := fun x ↦ if x ∈ A then 1 else 0
  have hpoinc := hτ.schreier_spectral_gap_sub_avg_of_fintype φ htrans f
  have hsum_f : ∑ y : α, f y = (A.card : ℝ) := by
    simp [f]
  have hcard_le : A.card ≤ Fintype.card α := A.card_le_univ
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hvar :
      ∑ x : α, (f x - (∑ y : α, f y) / (Fintype.card α : ℝ)) ^ 2 =
        ((A.card : ℝ) * ((Fintype.card α - A.card : ℕ) : ℝ)) / (Fintype.card α : ℝ) := by
    rw [hsum_f]
    let μ : ℝ := (A.card : ℝ) / (Fintype.card α : ℝ)
    have hsplit :
        ∑ x : α, (f x - μ) ^ 2 =
          ∑ x ∈ A, (f x - μ) ^ 2 + ∑ x ∈ Aᶜ, (f x - μ) ^ 2 := by
      rw [← Finset.sum_add_sum_compl A]
    have hA : ∑ x ∈ A, (f x - μ) ^ 2 = (A.card : ℝ) * (1 - μ) ^ 2 := by
      calc
        ∑ x ∈ A, (f x - μ) ^ 2 = ∑ _x ∈ A, (1 - μ) ^ 2 :=
          Finset.sum_congr rfl fun x hx ↦ by simp [f, hx]
        _ = (A.card : ℝ) * (1 - μ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hAc : ∑ x ∈ Aᶜ, (f x - μ) ^ 2 = ((Fintype.card α - A.card : ℕ) : ℝ) * μ ^ 2 := by
      calc
        ∑ x ∈ Aᶜ, (f x - μ) ^ 2 = ∑ _x ∈ Aᶜ, (0 - μ) ^ 2 :=
          Finset.sum_congr rfl fun x hx ↦ by simp [f, Finset.mem_compl.mp hx]
        _ = ((Aᶜ).card : ℝ) * μ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ = ((Fintype.card α - A.card : ℕ) : ℝ) * μ ^ 2 := by rw [Finset.card_compl]
    change ∑ x : α, (f x - μ) ^ 2 = _
    rw [hsplit, hA, hAc, Nat.cast_sub hcard_le]
    dsimp only [μ]
    field_simp [hcard_ne]
    ring
  have hdisp (s : G) :
      ∑ x : α, (f (φ s x) - f x) ^ 2 = 2 * (((φ s • A) \ A).card : ℝ) := by
    let D : Finset α := ((φ s)⁻¹ • A) ∆ A
    have hterm (x : α) : (f (φ s x) - f x) ^ 2 = if x ∈ D then 1 else 0 := by
      have hmem : φ s x ∈ A ↔ x ∈ (φ s)⁻¹ • A := by
        rw [Finset.mem_inv_smul_finset_iff, Equiv.Perm.smul_def]
      by_cases hx1 : x ∈ (φ s)⁻¹ • A <;> by_cases hx2 : x ∈ A
      · have hx1' : φ s x ∈ A := hmem.mpr hx1
        simp [f, D, Finset.mem_symmDiff, hx1, hx1', hx2]
      · have hx1' : φ s x ∈ A := hmem.mpr hx1
        simp [f, D, Finset.mem_symmDiff, hx1, hx1', hx2]
      · have hx1' : φ s x ∉ A := fun h ↦ hx1 (hmem.mp h)
        simp [f, D, Finset.mem_symmDiff, hx1, hx1', hx2]
      · have hx1' : φ s x ∉ A := fun h ↦ hx1 (hmem.mp h)
        simp [f, D, Finset.mem_symmDiff, hx1, hx1', hx2]
    have hsum_D : ∑ x : α, (f (φ s x) - f x) ^ 2 = (D.card : ℝ) := by
      simp_rw [hterm]
      simp
    have hcard_D : D.card = 2 * ((φ s • A) \ A).card := by
      have himg : φ s • D = A ∆ (φ s • A) := by
        rw [Finset.smul_finset_symmDiff, smul_inv_smul]
      have hc1 : D.card = ((φ s • A) ∆ A).card := by
        rw [← Finset.card_smul_finset (φ s) D, himg, symmDiff_comm]
      rw [hc1, card_perm_smul_symmDiff_eq_two_mul_card_sdiff]
    rw [hsum_D, hcard_D]
    push_cast
    ring
  rw [hvar] at hpoinc
  simp_rw [hdisp, ← Finset.mul_sum] at hpoinc
  have hlhs :
      (ε ^ 2 / 2) * ((A.card : ℝ) * ((Fintype.card α - A.card : ℕ) : ℝ)) / (Fintype.card α : ℝ) =
        (ε ^ 2 * (((A.card : ℝ) * ((Fintype.card α - A.card : ℕ) : ℝ)) / (Fintype.card α : ℝ))) /
          2 := by
    ring
  rw [hlhs]
  linarith

/-- **Schreier combinatorial `{0, 1}` cut expansion (symmetric difference).** If `(S, ε)` is a
`(τ)`-pair for `G` and `φ : G →* Equiv.Perm α` acts transitively on a nonempty finite type `α`,
then every subset `A : Finset α` satisfies
`ε ^ 2 * (A.card * (Fintype.card α - A.card)) / Fintype.card α ≤ ∑ s ∈ S, ((φ s • A) ∆ A).card`. -/
theorem IsTauPair.schreier_cut_expansion_symmDiff {G : Type u} [Group G] {S : Finset G} {ε : ℝ}
    (hτ : Group.IsTauPair G S ε) {α : Type v} [Fintype α] [Nonempty α] [DecidableEq α]
    (φ : G →* Equiv.Perm α) (htrans : ∀ i j : α, ∃ g : G, φ g i = j)
    (A : Finset α) :
    ε ^ 2 * ((A.card : ℝ) * ((Fintype.card α - A.card : ℕ) : ℝ)) / (Fintype.card α : ℝ) ≤
      ∑ s ∈ S, (((φ s • A) ∆ A).card : ℝ) := by
  have hsdiff := hτ.schreier_cut_expansion_sdiff φ htrans A
  have hsymm :
      ∑ s ∈ S, (((φ s • A) ∆ A).card : ℝ) = 2 * ∑ s ∈ S, (((φ s • A) \ A).card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [card_perm_smul_symmDiff_eq_two_mul_card_sdiff]
    push_cast
    ring
  have hlhs :
      ε ^ 2 * ((A.card : ℝ) * ((Fintype.card α - A.card : ℕ) : ℝ)) / (Fintype.card α : ℝ) =
        2 * ((ε ^ 2 / 2) * ((A.card : ℝ) * ((Fintype.card α - A.card : ℕ) : ℝ)) /
          (Fintype.card α : ℝ)) := by
    ring
  rw [hsymm, hlhs]
  linarith

/-- **Schreier Cheeger edge-boundary expansion.** If `(S, ε)` is a `(τ)`-pair for `G` and
`φ : G →* Equiv.Perm α` acts transitively on a nonempty finite type `α`, then every subset
`A : Finset α` with `2 * A.card ≤ Fintype.card α` satisfies the uniform linear boundary bound
`(ε ^ 2 / 4) * A.card ≤ ∑ s ∈ S, ((φ s • A) \ A).card` with constant `ε ^ 2 / 4 > 0` independent
of `α`. -/
theorem IsTauPair.schreier_cheeger_expansion {G : Type u} [Group G] {S : Finset G} {ε : ℝ}
    (hτ : Group.IsTauPair G S ε) {α : Type v} [Fintype α] [Nonempty α] [DecidableEq α]
    (φ : G →* Equiv.Perm α) (htrans : ∀ i j : α, ∃ g : G, φ g i = j)
    {A : Finset α} (hA : 2 * A.card ≤ Fintype.card α) :
    (ε ^ 2 / 4) * (A.card : ℝ) ≤ ∑ s ∈ S, (((φ s • A) \ A).card : ℝ) := by
  have hcut := hτ.schreier_cut_expansion_sdiff φ htrans A
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hhalf : (Fintype.card α : ℝ) ≤ 2 * ((Fintype.card α - A.card : ℕ) : ℝ) := by
    have hnat : Fintype.card α ≤ 2 * (Fintype.card α - A.card) := by omega
    exact_mod_cast hnat
  have hratio :
      (A.card : ℝ) / 2 ≤
        ((A.card : ℝ) * ((Fintype.card α - A.card : ℕ) : ℝ)) / (Fintype.card α : ℝ) := by
    rw [div_le_div_iff₀ two_pos hcard_pos]
    have hA_nonneg : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hε2_nonneg : 0 ≤ ε ^ 2 / 2 := by positivity
  calc
    (ε ^ 2 / 4) * (A.card : ℝ) = (ε ^ 2 / 2) * ((A.card : ℝ) / 2) := by ring
    _ ≤ (ε ^ 2 / 2) *
          (((A.card : ℝ) * ((Fintype.card α - A.card : ℕ) : ℝ)) / (Fintype.card α : ℝ)) :=
      mul_le_mul_of_nonneg_left hratio hε2_nonneg
    _ = (ε ^ 2 / 2) * ((A.card : ℝ) * ((Fintype.card α - A.card : ℕ) : ℝ)) /
          (Fintype.card α : ℝ) := (mul_div_assoc _ _ _).symm
    _ ≤ ∑ s ∈ S, (((φ s • A) \ A).card : ℝ) := hcut

/-! ### Generating-set invariance -/

/-- Every element in the subgroup generated by a finite set `S` admits a uniform word-length
displacement bound across all unitary representations of `G`. -/
private theorem exists_word_displacement_bound {G : Type u} [Group G] (S : Finset G)
    {g : G} (hg : g ∈ Subgroup.closure (S : Set G)) :
    ∃ k : ℕ, ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (ρ : ContRepresentation ℂ G H), ρ.IsUnitary → ∀ v : H,
        ‖ρ g v - v‖ ≤ (k : ℝ) * ∑ s ∈ S, ‖ρ s v - v‖ := by
  refine Subgroup.closure_induction (p := fun g _ ↦
    ∃ k : ℕ, ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (ρ : ContRepresentation ℂ G H), ρ.IsUnitary → ∀ v : H,
        ‖ρ g v - v‖ ≤ (k : ℝ) * ∑ s ∈ S, ‖ρ s v - v‖)
    (fun s hs ↦ ⟨1, fun _ _ _ ρ _ v ↦ by
      rw [Nat.cast_one, one_mul]
      exact Finset.single_le_sum (fun t _ ↦ norm_nonneg (ρ t v - v)) hs⟩)
    ⟨0, fun _ _ _ _ _ _ ↦ by simp⟩
    (fun x y _ _ ⟨kx, hkx⟩ ⟨ky, hky⟩ ↦ ⟨kx + ky, fun H _ _ ρ hunit v ↦ by
      have htri : ‖ρ (x * y) v - v‖ ≤ ‖ρ y v - v‖ + ‖ρ x v - v‖ := by
        calc
          ‖ρ (x * y) v - v‖
              = ‖(ρ x (ρ y v) - ρ x v) + (ρ x v - v)‖ := by
                rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
                  sub_add_sub_cancel]
          _ ≤ ‖ρ x (ρ y v) - ρ x v‖ + ‖ρ x v - v‖ := norm_add_le _ _
          _ = ‖ρ y v - v‖ + ‖ρ x v - v‖ := by rw [← map_sub, hunit.norm_map]
      push_cast
      linarith [hkx H ρ hunit v, hky H ρ hunit v]⟩)
    (fun x _ ⟨kx, hkx⟩ ↦ ⟨kx, fun H _ _ ρ hunit v ↦ by
      have hinv : ‖ρ x⁻¹ v - v‖ = ‖ρ x v - v‖ := by
        calc
          ‖ρ x⁻¹ v - v‖ = ‖ρ x (ρ x⁻¹ v - v)‖ := (hunit.norm_map x _).symm
          _ = ‖v - ρ x v‖ := by
            rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
              ← map_mul, mul_inv_cancel, map_one]
            rfl
          _ = ‖ρ x v - v‖ := norm_sub_rev _ _
      rw [hinv]
      exact hkx H ρ hunit v⟩) hg

/-- **Generating-set invariance of property `(τ)`.** If `G` has property `(τ)` and `S` is any
finite generating set of `G`, then there exists `ε > 0` such that `(S, ε)` is a `(τ)`-pair. -/
theorem HasPropertyTau.exists_isTauPair_of_closure_eq_top {G : Type u} [Group G]
    (hτ : Group.HasPropertyTau G) {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ ε > 0, Group.IsTauPair G S ε := by
  classical
  obtain ⟨F, δ, hδ, hF⟩ := hτ
  choose k hk using fun g : G ↦ exists_word_displacement_bound S (hS ▸ Subgroup.mem_top g)
  let M : ℝ := (∑ g ∈ F, (k g : ℝ) ^ 2 * (S.card : ℝ)) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ g ∈ F, (k g : ℝ) ^ 2 * (S.card : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  let ε : ℝ := δ / Real.sqrt M
  have hε_pos : 0 < ε := div_pos hδ (Real.sqrt_pos.mpr hM_pos)
  refine ⟨ε, hε_pos, hε_pos, fun H _ _ _ ρ hunit hfin v hv ↦ ?_⟩
  have hcs : (∑ s ∈ S, ‖ρ s v - v‖) ^ 2 ≤ (S.card : ℝ) * ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hterm (g : G) :
      ‖ρ g v - v‖ ^ 2 ≤ ((k g : ℝ) ^ 2 * (S.card : ℝ)) * ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 := by
    calc
      ‖ρ g v - v‖ ^ 2 ≤ ((k g : ℝ) * ∑ s ∈ S, ‖ρ s v - v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hk g H ρ hunit v) 2
      _ = (k g : ℝ) ^ 2 * (∑ s ∈ S, ‖ρ s v - v‖) ^ 2 := mul_pow _ _ _
      _ ≤ (k g : ℝ) ^ 2 * ((S.card : ℝ) * ∑ s ∈ S, ‖ρ s v - v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((k g : ℝ) ^ 2 * (S.card : ℝ)) * ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 := by ring
  have hsum_F : ∑ g ∈ F, ‖ρ g v - v‖ ^ 2 ≤ M * ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 := by
    have hsum_le :
        ∑ g ∈ F, ‖ρ g v - v‖ ^ 2 ≤
          (∑ g ∈ F, (k g : ℝ) ^ 2 * (S.card : ℝ)) * ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun g _ ↦ hterm g
    have : 0 ≤ ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [M]
    nlinarith
  have hbound := hF H ρ hunit hfin v hv
  have hε_sq : ε ^ 2 = δ ^ 2 / M := by rw [div_pow, Real.sq_sqrt hM_pos.le]
  rw [hε_sq, div_mul_eq_mul_div, div_le_iff₀ hM_pos]
  linarith

end Group

/-! ### Kazhdan's Property `(T)` implies Property `(τ)` -/

namespace Subgroup

/-- Every Kazhdan pair `(S, δ)` with `0 < δ` for `⊤ ≤ G` yields the quadratic lower bound on the
orthogonal complement of invariants of any unitary representation on a Hilbert space in universe
`v`. -/
private theorem isKazhdanPair_norm_sq_le {G : Type u} [Group G] {S : Finset G} {δ : ℝ}
    (hK : (⊤ : Subgroup G).IsKazhdanPair.{v} S δ) (hδ : 0 < δ)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : ContRepresentation ℂ G H) (hunit : ρ.IsUnitary)
    {x : H} (hx : x ∈ ρ.invariantsᗮ) :
    δ ^ 2 * ‖x‖ ^ 2 ≤ ∑ s ∈ S, ‖ρ s x - x‖ ^ 2 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [Subgroup.isKazhdanPair_def] at hK
  have : CompleteSpace ρ.invariantsᗮ := (Submodule.isClosed_orthogonal _).completeSpace_coe
  let σ : ContRepresentation ℂ G ρ.invariantsᗮ := hunit.invariantsOrthogonal
  have hno_inv :
      ¬ ∃ w : ρ.invariantsᗮ, w ≠ 0 ∧ w ∈ (σ.restrict (⊤ : Subgroup G).subtype).invariants := by
    rintro ⟨w, hw0, hw⟩
    rw [ContRepresentation.invariants_restrict_top,
      ContRepresentation.IsUnitary.invariants_invariantsOrthogonal] at hw
    exact hw0 (by simpa using hw)
  have hnot_small : ¬ ∃ ξ : ρ.invariantsᗮ, ‖ξ‖ = 1 ∧ ∀ s ∈ S, ‖σ s ξ - ξ‖ < δ := fun h ↦
    hno_inv (hK ρ.invariantsᗮ σ hunit.isUnitary_invariantsOrthogonal h)
  push Not at hnot_small
  let x' : ρ.invariantsᗮ := ⟨x, hx⟩
  have hx'0 : x' ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
  let ξ : ρ.invariantsᗮ := (‖x'‖⁻¹ : ℂ) • x'
  obtain ⟨s, hs, hle⟩ := hnot_small ξ (norm_smul_inv_norm hx'0)
  have hnorm_s : δ * ‖x‖ ≤ ‖ρ s x - x‖ := by
    have hscaled : ‖σ s ξ - ξ‖ = ‖x‖⁻¹ * ‖ρ s x - x‖ := by
      have hsub : σ s ξ - ξ = (‖x'‖⁻¹ : ℂ) • (σ s x' - x') := by rw [smul_sub, map_smul]
      rw [hsub, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      have hx' : ‖x'‖ = ‖x‖ := rfl
      have hdiff : ‖σ s x' - x'‖ = ‖ρ s x - x‖ := by
        rw [← Submodule.norm_coe, AddSubgroupClass.coe_sub,
          ContRepresentation.IsUnitary.coe_invariantsOrthogonal_apply]
      rw [hx', hdiff]
    rw [hscaled] at hle
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hmul := mul_le_mul_of_nonneg_left hle hx_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul] at hmul
    linarith
  calc
    δ ^ 2 * ‖x‖ ^ 2 = (δ * ‖x‖) ^ 2 := (mul_pow _ _ _).symm
    _ ≤ ‖ρ s x - x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hnorm_s 2
    _ ≤ ∑ t ∈ S, ‖ρ t x - x‖ ^ 2 :=
      Finset.single_le_sum (f := fun t ↦ ‖ρ t x - x‖ ^ 2) (fun t _ ↦ sq_nonneg _) hs

/-- Every Kazhdan pair `(S, δ)` with `0 < δ` for `⊤ ≤ G` is a `(τ)`-pair for `G`. -/
theorem IsKazhdanPair.isTauPair {G : Type u} [Group G] {S : Finset G} {δ : ℝ}
    (hK : (⊤ : Subgroup G).IsKazhdanPair.{v} S δ) (hδ : 0 < δ) :
    Group.IsTauPair G S δ := by
  refine ⟨hδ, fun H _ _ _ ρ hunit hfin v hv ↦ ?_⟩
  obtain ⟨d, τ, x, hτ_unit, _, hx, hnx, hdisp⟩ :=
    Group.cyclic_reduction.{u, u, v} ρ hunit hfin hv
  simpa only [hnx, hdisp] using isKazhdanPair_norm_sq_le hK hδ τ hτ_unit hx

/-- **Property `(T)` implies property `(τ)`.** Every discrete group with Kazhdan's property `(T)`
has Lubotzky's property `(τ)`. -/
theorem RelativePropertyT.hasPropertyTau {G : Type u} [Group G]
    (hT : (⊤ : Subgroup G).RelativePropertyT.{u}) : Group.HasPropertyTau G := by
  obtain ⟨S, δ, hδ, hK⟩ := (Subgroup.relativePropertyT_iff_exists_isKazhdanPair.{u, u} ⊤).mp hT
  exact ⟨S, δ, hK.isTauPair hδ⟩

end Subgroup

/-! ### Permanence properties -/

namespace Group

/-- In a finite group `G`, the pair `(Finset.univ, 1)` is a `(τ)`-pair. -/
theorem isTauPair_univ_one (G : Type u) [Group G] [Fintype G] :
    Group.IsTauPair G Finset.univ 1 :=
  (Subgroup.isKazhdanPair_top_univ_one.{u}).isTauPair zero_lt_one

/-- Every finite group has property `(τ)`. -/
theorem hasPropertyTau_of_finite (G : Type u) [Group G] [Finite G] :
    Group.HasPropertyTau G :=
  (Subgroup.relativePropertyT_top_of_finite.{u}).hasPropertyTau

/-- The image of a `(τ)`-pair under a surjective group homomorphism is a `(τ)`-pair, with
constant rescaled by `(S.card + 1)⁻¹/²`. -/
theorem IsTauPair.image_of_surjective {G : Type u} {K : Type v} [Group G] [Group K]
    [DecidableEq K] {S : Finset G} {ε : ℝ} (hτ : Group.IsTauPair G S ε)
    {f : G →* K} (hf : Function.Surjective f) :
    Group.IsTauPair K (S.image f) (ε / Real.sqrt ((S.card : ℝ) + 1)) := by
  have hden_pos : 0 < (S.card : ℝ) + 1 := by positivity
  have hε'_pos : 0 < ε / Real.sqrt ((S.card : ℝ) + 1) :=
    div_pos hτ.1 (Real.sqrt_pos.mpr hden_pos)
  refine ⟨hε'_pos, fun H _ _ _ ρ hunit hfin v hv ↦ ?_⟩
  have hv' : v ∈ (ρ.restrict f).invariantsᗮ := by
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro w hw
    exact hv w fun k ↦ by obtain ⟨g, rfl⟩ := hf k; exact hw g
  have hbound := hτ.norm_sq_le (ρ.restrict f) (hunit.restrict f) (hfin.restrict f) hv'
  have hsum_le :
      ∑ s ∈ S, ‖ρ (f s) v - v‖ ^ 2 ≤
        ((S.card : ℝ) + 1) * ∑ t ∈ S.image f, ‖ρ t v - v‖ ^ 2 := by
    have h1 : ∑ s ∈ S, ‖ρ (f s) v - v‖ ^ 2 ≤
        ∑ _s ∈ S, ∑ t ∈ S.image f, ‖ρ t v - v‖ ^ 2 :=
      Finset.sum_le_sum fun s hs ↦
        Finset.single_le_sum (f := fun t ↦ ‖ρ t v - v‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_image_of_mem f hs)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have : 0 ≤ ∑ t ∈ S.image f, ‖ρ t v - v‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  have hsq : (ε / Real.sqrt ((S.card : ℝ) + 1)) ^ 2 = ε ^ 2 / ((S.card : ℝ) + 1) := by
    rw [div_pow, Real.sq_sqrt hden_pos.le]
  rw [hsq, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  calc
    ε ^ 2 * ‖v‖ ^ 2 ≤ ∑ s ∈ S, ‖(ρ.restrict f) s v - v‖ ^ 2 := hbound
    _ ≤ ((S.card : ℝ) + 1) * ∑ t ∈ S.image f, ‖ρ t v - v‖ ^ 2 := hsum_le
    _ = (∑ t ∈ S.image f, ‖ρ t v - v‖ ^ 2) * ((S.card : ℝ) + 1) := mul_comm _ _

/-- **Quotient permanence.** Property `(τ)` passes to images of surjective group homomorphisms. -/
theorem HasPropertyTau.of_surjective {G : Type u} {K : Type v} [Group G] [Group K]
    (hτ : Group.HasPropertyTau G) {f : G →* K} (hf : Function.Surjective f) :
    Group.HasPropertyTau K := by
  classical
  obtain ⟨S, ε, hS⟩ := hτ
  exact ⟨S.image f, ε / Real.sqrt ((S.card : ℝ) + 1), hS.image_of_surjective hf⟩

end Group

/-- Transporting a `(τ)`-pair along a group isomorphism preserves the exact constant `ε`. -/
theorem MulEquiv.isTauPair_iff {G : Type u} {K : Type v} [Group G] [Group K]
    [DecidableEq K] (e : G ≃* K) (S : Finset G) (ε : ℝ) :
    Group.IsTauPair K (S.image e) ε ↔ Group.IsTauPair G S ε := by
  constructor
  · intro hK
    refine ⟨hK.1, fun H _ _ _ ρ hunit hfin v hv ↦ ?_⟩
    have hv' : v ∈ (ρ.restrict e.symm.toMonoidHom).invariantsᗮ := by
      rw [Submodule.mem_orthogonal] at hv ⊢
      exact fun w hw ↦ hv w fun g ↦ by simpa using hw (e g)
    have hbound := hK.norm_sq_le (ρ.restrict e.symm.toMonoidHom)
      (hunit.restrict e.symm.toMonoidHom) (hfin.restrict e.symm.toMonoidHom) hv'
    rw [Finset.sum_image (fun a _ b _ hab ↦ e.injective hab)] at hbound
    simpa [ContRepresentation.restrict_apply_apply] using hbound
  · intro hG
    refine ⟨hG.1, fun H _ _ _ ρ hunit hfin v hv ↦ ?_⟩
    have hv' : v ∈ (ρ.restrict e.toMonoidHom).invariantsᗮ := by
      rw [Submodule.mem_orthogonal] at hv ⊢
      exact fun w hw ↦ hv w fun k ↦ by simpa using hw (e.symm k)
    have hbound := hG.norm_sq_le (ρ.restrict e.toMonoidHom)
      (hunit.restrict e.toMonoidHom) (hfin.restrict e.toMonoidHom) hv'
    rw [Finset.sum_image (fun a _ b _ hab ↦ e.injective hab)]
    simpa [ContRepresentation.restrict_apply_apply] using hbound

/-- Property `(τ)` is invariant under group isomorphism across arbitrary universes. -/
theorem MulEquiv.hasPropertyTau_iff {G : Type u} {K : Type v} [Group G] [Group K] (e : G ≃* K) :
    Group.HasPropertyTau G ↔ Group.HasPropertyTau K :=
  ⟨fun h ↦ h.of_surjective (f := e.toMonoidHom) e.surjective,
    fun h ↦ h.of_surjective (f := e.symm.toMonoidHom) e.symm.surjective⟩

/-! ### Concrete `[Nontrivial]` positive and negative witnesses -/

namespace Group

/-- Positive `[Nontrivial]` witness: the cyclic group of order `2` has property `(τ)`. -/
theorem hasPropertyTau_multiplicative_zmod_two :
    Group.HasPropertyTau (Multiplicative (ZMod 2)) :=
  Group.hasPropertyTau_of_finite (Multiplicative (ZMod 2))

/-- Positive `[Nontrivial]` nonabelian witness: the symmetric group `Equiv.Perm (Fin 3)` has
property `(τ)`. -/
theorem hasPropertyTau_perm_fin_three :
    Group.HasPropertyTau (Equiv.Perm (Fin 3)) :=
  Group.hasPropertyTau_of_finite (Equiv.Perm (Fin 3))

/-- Negative `[Nontrivial]` witness: the infinite cyclic group `Multiplicative ℤ` does not have
property `(τ)`, witnessed by its unitary characters factoring through the finite cyclic quotients
`ℤ / Nℤ` as `N → ∞`. -/
theorem not_hasPropertyTau_multiplicative_int :
    ¬ Group.HasPropertyTau (Multiplicative ℤ) := by
  intro hτ
  let s₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hgen :
      Subgroup.closure (({s₁} : Finset (Multiplicative ℤ)) : Set (Multiplicative ℤ)) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hg : g = s₁ ^ (Multiplicative.toAdd g) := Multiplicative.toAdd.injective (by simp [s₁])
    rw [hg]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _
  obtain ⟨ε, hε, hpair⟩ := hτ.exists_isTauPair_of_closure_eq_top hgen
  let N : ℕ := max 2 (Nat.ceil (2 * Real.pi / ε) + 1)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ne : NeZero N := ⟨by omega⟩
  let θ : ℝ := 2 * Real.pi / (N : ℝ)
  have hθ_nonneg : 0 ≤ θ := by positivity
  let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    simp only [ζ, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hζ_pow_N : ζ ^ N = 1 := by
    rw [← Complex.exp_natCast_mul]
    have hN_ne_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (N : ℂ) * (Complex.I * (θ : ℂ)) = 2 * Real.pi * Complex.I := by
      simp only [θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_natCast]
      field_simp [hN_ne_c]
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hζ_ne_one : ζ ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hinv : (1 : ℂ) / (N : ℂ) = (m : ℂ) := mul_right_cancel₀ hpiI <| by
      calc
        (1 / (N : ℂ)) * (2 * Real.pi * Complex.I) = Complex.I * (θ : ℂ) := by
          simp only [θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
            Complex.ofReal_natCast]
          ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
    have hmN : (m : ℂ) * (N : ℂ) = 1 := by
      rw [← hinv, div_mul_cancel₀ 1 (Nat.cast_ne_zero.mpr (by omega))]
    have hmN_int : m * (N : ℤ) = 1 := by exact_mod_cast (by simpa using hmN : ((m * N : ℤ) : ℂ) = 1)
    have hN_le : (N : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨m, by linarith⟩
    omega
  let ρ : ContRepresentation ℂ (Multiplicative ℤ) ℂ :=
    .ofMonoidHom
      { toFun g := (ζ ^ (Multiplicative.toAdd g)) • (1 : ℂ →L[ℂ] ℂ)
        map_one' := by simp
        map_mul' g h := ContinuousLinearMap.ext fun z ↦ by
          have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
          simp only [toAdd_mul, zpow_add₀ hζ_ne, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
            one_apply_eq_self, smul_eq_mul]
          ring }
  have hunit : ρ.IsUnitary := by
    rw [ContRepresentation.isUnitary_iff_norm_map]
    intro g z
    change ‖ζ ^ (Multiplicative.toAdd g) * z‖ = ‖z‖
    rw [norm_mul, norm_zpow, hζ_norm, one_zpow, one_mul]
  have hfin : ρ.FactorsThroughFiniteQuotient := by
    let q : Multiplicative ℤ →* Multiplicative (ZMod N) :=
      (Int.castAddHom (ZMod N)).toMultiplicative
    have : Finite (Multiplicative ℤ ⧸ MonoidHom.ker q) :=
      Finite.of_injective (QuotientGroup.kerLift q) (QuotientGroup.kerLift_injective q)
    refine ⟨MonoidHom.ker q, MonoidHom.normal_ker q, Subgroup.finiteIndex_of_finite_quotient,
      fun g hg z ↦ ?_⟩
    have hzero : ((Multiplicative.toAdd g : ℤ) : ZMod N) = 0 :=
      congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hg)
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hzero
    change ζ ^ (Multiplicative.toAdd g) * z = z
    rw [hk, zpow_mul, zpow_natCast, hζ_pow_N, one_zpow, one_mul]
  have horth : (1 : ℂ) ∈ ρ.invariantsᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw1 : ζ * w = w := by
      have h := hw s₁
      change ζ ^ (1 : ℤ) * w = w at h
      simpa using h
    have hw0 : w = 0 :=
      (mul_eq_zero.mp (by linear_combination hw1 : (ζ - 1) * w = 0)).resolve_left
        (sub_ne_zero.mpr hζ_ne_one)
    simp [hw0]
  have hbound := hpair.2 ℂ ρ hunit hfin 1 horth
  simp only [Finset.sum_singleton, norm_one, one_pow, mul_one] at hbound
  have hdisp : ‖ρ s₁ 1 - 1‖ = ‖ζ - 1‖ := by change ‖ζ ^ (1 : ℤ) * 1 - 1‖ = ‖ζ - 1‖; simp
  rw [hdisp] at hbound
  have hζ_le : ‖ζ - 1‖ ≤ θ := by
    simpa [ζ, Real.norm_eq_abs, abs_of_nonneg hθ_nonneg] using
      Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  have hε_le : ε ≤ θ := by
    have hsq : ε ^ 2 ≤ θ ^ 2 := hbound.trans (pow_le_pow_left₀ (norm_nonneg _) hζ_le 2)
    nlinarith
  have hN_gt : 2 * Real.pi / ε < (N : ℝ) := by
    have h1 : (Nat.ceil (2 * Real.pi / ε) : ℝ) < (Nat.ceil (2 * Real.pi / ε) + 1 : ℕ) := by
      exact_mod_cast Nat.lt_succ_self _
    have h2 : ((Nat.ceil (2 * Real.pi / ε) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.ceil (2 * Real.pi / ε) + 1)
    exact (Nat.le_ceil _).trans_lt (h1.trans_le h2)
  have hlt : θ < ε := by
    rw [div_lt_iff₀ hN_pos]
    have := (div_lt_iff₀ hε).mp hN_gt
    linarith
  linarith

end Group

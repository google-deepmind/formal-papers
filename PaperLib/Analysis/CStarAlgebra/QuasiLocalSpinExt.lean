module

public import Mathlib.Algebra.Colimit.DirectLimit
public import TauCeti.Analysis.CStarAlgebra.Action.KMS.Basic
public import TauCeti.Analysis.CStarAlgebra.Completion
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction
public import TauCeti.Analysis.CStarAlgebra.State.Space

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.Analysis.CStarAlgebra.Action.KMS.Dense

/-!
# Quasi-Local $C^*$-Algebra of a Quantum Spin System and Lifted Finite-Volume Gibbs States

Constructs the canonical quasi-local $C^*$-algebra
$\mathcal{A}(L, S) = \overline{\bigcup_{\Lambda \Subset L} \mathcal{A}_\Lambda}$
of a quantum spin system on an arbitrary site type `L : Type u` (`[DecidableEq L]`) with finite
single-site basis `S : Type v` (`[Fintype S] [DecidableEq S]`), extending the finite-volume local
algebra and Gibbs state framework of Bratteli–Robinson, *Operator Algebras and Quantum Statistical
Mechanics 2*, Sections 6.2.1–6.2.2.

Each local algebra $\mathcal{A}_\Lambda = M_{S^\Lambda}(\mathbb{C})$ embeds isometrically into
$\mathcal{A}_{\Lambda'}$ along `TauCeti.QuantumSpin.inclusion` for $\Lambda \subseteq \Lambda'$
when `Nonempty S`, with normalized partial-trace conditional expectations
`CStarAlgebra.quantumSpinExpectation`. The directed union `CStarAlgebra.LocalSpinAlgebra L S`
therefore inherits a canonical $C^*$-norm, and its uniform completion
`CStarAlgebra.QuasiLocalSpinAlgebra L S` is a unital complex $C^*$-algebra equipped with its
spectral order, isometric local embeddings `CStarAlgebra.embedLocalSpin`, microcausality on
disjoint regions, universal $C^*$-algebra homomorphisms `CStarAlgebra.quasiLocalSpinAlgebraLift`,
covariant site-embedding endomorphisms `CStarAlgebra.quasiLocalSpinAlgebraMap`, universal
extension of compatible local linear functionals and states, projective state extensions
`CStarAlgebra.projectiveSpinAlgebraState`, canonical single-region conditional-expectation state
extensions `CStarAlgebra.extendSingleRegionState`, weak-* convergence on `TauCeti.stateSpace`, and
lifted finite-volume Gibbs states satisfying the $\beta$-KMS condition for the inner local
Hamiltonian dynamics.

## Main declarations

- **Isometry and conditional expectations**: `quantumSpinInclusion_isometry`,
  `norm_quantumSpinInclusion`, `quantumSpinExpectation`, `quantumSpinExpectation_one`,
  `quantumSpinExpectation_inclusion`.
- **Algebraic local spin algebra**: `LocalSpinAlgebra`, `LocalSpinAlgebra.ofLocal`,
  `LocalSpinAlgebra.ofLocal_inclusion`, `LocalSpinAlgebra.ofLocal_eq_ofLocal_iff`,
  `LocalSpinAlgebra.liftLinear`, `LocalSpinAlgebra.liftStarAlgHom`, `LocalSpinAlgebra.norm_ofLocal`,
  `LocalSpinAlgebra.norm_star_mul_self`.
- **Quasi-local $C^*$-algebra**: `QuasiLocalSpinAlgebra`, `embedLocalSpin`,
  `embedLocalSpin_inclusion`, `norm_embedLocalSpin`, `isometry_embedLocalSpin`,
  `injective_embedLocalSpin`, `commute_embedLocalSpin`, `dense_iUnion_range_embedLocalSpin`,
  `dense_iUnion_range_embedLocalSpin_of_exhausting`, `quasiLocalSpin_clm_ext`,
  `quasiLocalSpin_starAlgHom_ext`, `quasiLocalSpinAlgebraLift`, `embedLocalSpin_le_iff`,
  `embedLocalSpin_nonneg_iff`, `embedLocalSpin_posSemidef_iff`, `exp_embedLocalSpin`.
- **Covariant site embeddings**: `siteMapConfigEquiv`, `spinMapRegion`,
  `quasiLocalSpinAlgebraMap`, `quasiLocalSpinAlgebraMap_id`, `quasiLocalSpinAlgebraMap_comp`,
  `quasiLocalSpinAlgebraMap_isometry`.
- **Universal extension, projective states, and weak-* convergence**: `extendLocalFunctional`,
  `extendLocalFunctional_embedLocalSpin`, `norm_extendLocalFunctional_le`, `extendLocalState`,
  `extendLocalState_embedLocalSpin`, `extendLocalState_one`, `norm_extendLocalState`,
  `IsProjectiveLocalStateSeq`, `projectiveSpinAlgebraState`,
  `projectiveSpinAlgebraState_mem_stateSpace`, `eq_projectiveSpinAlgebraState_of_forall_embed`,
  `extendSingleRegionState`, `extendSingleRegionState_mem_stateSpace`,
  `tendsto_stateSpace_quasiLocalSpinAlgebra_iff`.
- **Lifted finite-volume Gibbs states and KMS property**: `gibbsQuasiLocalState`,
  `gibbsQuasiLocalState_embedLocalSpin_of_subset`, `gibbsQuasiLocalState_embedLocalSpin`,
  `gibbsQuasiLocalState_embedLocalSpin_of_supset`, `localSpinInnerAction`,
  `localSpinInnerAction_embedLocalSpin`, `localSpinInnerAction_embedLocalSpin_self`,
  `isKMSState_gibbsQuasiLocalState`.
- **Concrete spin-1/2 chain witnesses**: `nontrivial_quasiLocalSpinAlgebra_nat_finTwo`,
  `exists_noncommuting_quasiLocalSpinAlgebra_nat_finTwo`,
  `exists_isKMSState_quasiLocalSpinAlgebra_nat_finTwo`.

## References

- O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*,
  2nd ed., Springer, 1997, Sections 6.2.1–6.2.2.
* Arka Adhikari, Joscha Henheik, Marius Lemm, Tom Wessel, *Uniform-in-temperature locality
  estimates for weakly interacting quantum systems*, arXiv:2508.15907 (2026) (source licensed
  under CC BY 4.0). -/

public section
noncomputable section

open Complex Filter Matrix NormedSpace TauCeti.QuantumSpin UniformSpace
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Topology

namespace CStarAlgebra

universe u u' u'' v

/-! ### Section 1: Isometry of Local Algebra Inclusions and Partial-Trace Expectations -/

section InclusionIsometry

variable {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S] [Nonempty S]

/-- For nested finite regions `Λ ⊆ Λ'`, the local algebra inclusion `A_Λ →⋆ₐ[ℂ] A_Λ'`
is an isometry in the $L^2$-operator $C^*$-norm. -/
theorem quantumSpinInclusion_isometry {Λ Λ' : Finset L} (h : Λ ⊆ Λ') :
    Isometry (inclusion (R := ℂ) (S := S) h) :=
  NonUnitalStarAlgHom.isometry (inclusion (R := ℂ) (S := S) h) (inclusion_injective h)

/-- The local algebra inclusion `A_Λ →⋆ₐ[ℂ] A_Λ'` preserves the operator $C^*$-norm. -/
theorem norm_quantumSpinInclusion {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (x : Matrix (Λ → S) (Λ → S) ℂ) : ‖inclusion h x‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map (inclusion (R := ℂ) (S := S) h) (inclusion_injective h) x

end InclusionIsometry

section LocalExpectations

variable {L : Type u} {S : Type v} [DecidableEq L] [Fintype S]

/-- Normalized partial-trace conditional expectation `A_{Λ'} →ₚ[ℂ] A_Λ` for nested finite
regions `Λ ⊆ Λ'`. -/
@[expose]
def quantumSpinExpectation {Λ Λ' : Finset L} (h : Λ ⊆ Λ') :
    Matrix (Λ' → S) (Λ' → S) ℂ →ₚ[ℂ] Matrix (Λ → S) (Λ → S) ℂ :=
  PositiveLinearMap.mk₀ (expectation h) fun _ hx ↦
    Matrix.nonneg_iff_posSemidef.mpr
      ((Matrix.nonneg_iff_posSemidef.mp hx).quantumSpinExpectation h)

/-- Underlying linear map evaluation of `CStarAlgebra.quantumSpinExpectation`. -/
theorem quantumSpinExpectation_apply {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (x : Matrix (Λ' → S) (Λ' → S) ℂ) :
    quantumSpinExpectation h x = expectation h x :=
  rfl

@[simp]
theorem quantumSpinExpectation_self {Λ : Finset L} (x : Matrix (Λ → S) (Λ → S) ℂ) :
    quantumSpinExpectation (subset_refl Λ) x = x :=
  expectation_self x

@[simp]
theorem quantumSpinExpectation_quantumSpinExpectation {Λ Λ' Λ'' : Finset L} (h₁ : Λ ⊆ Λ')
    (h₂ : Λ' ⊆ Λ'') (x : Matrix (Λ'' → S) (Λ'' → S) ℂ) :
    quantumSpinExpectation h₁ (quantumSpinExpectation h₂ x) =
      quantumSpinExpectation (h₁.trans h₂) x :=
  expectation_expectation h₁ h₂ x

@[simp]
theorem quantumSpinExpectation_one [DecidableEq S] [Nonempty S]
    {Λ Λ' : Finset L} (h : Λ ⊆ Λ') :
    quantumSpinExpectation h (1 : Matrix (Λ' → S) (Λ' → S) ℂ) = 1 :=
  expectation_one h

@[simp]
theorem quantumSpinExpectation_inclusion [DecidableEq S] [Nonempty S] {Λ Λ' : Finset L}
    (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) ℂ) :
    quantumSpinExpectation h (inclusion h x) = x :=
  expectation_inclusion h x

/-- Conditional expectation onto an intermediate region `Λ ⊆ Λ' ⊆ Λ''` acts as
`inclusion h₁` on observables localized in `Λ`. -/
theorem quantumSpinExpectation_inclusion_of_subset [DecidableEq S] [Nonempty S]
    {Λ Λ' Λ'' : Finset L} (h₁ : Λ ⊆ Λ') (h₂ : Λ' ⊆ Λ'') (h : Λ ⊆ Λ'')
    (x : Matrix (Λ → S) (Λ → S) ℂ) :
    quantumSpinExpectation h₂ (inclusion h x) = inclusion h₁ x :=
  expectation_inclusion_of_subset h₁ h₂ h x

end LocalExpectations

/-! ### Section 2: Algebraic Local Spin Algebra -/

section AlgebraicLocalSpin

/-- Directed system structure on finite-volume spin matrix algebras along
`TauCeti.QuantumSpin.inclusion`. -/
local instance instDirectedSystemQuantumSpinInclusion
    {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S] :
    DirectedSystem (fun Λ : Finset L ↦ Matrix (Λ → S) (Λ → S) ℂ)
      (fun _ _ h ↦ ⇑(inclusion (R := ℂ) (S := S) h)) where
  map_self _ x := by simp
  map_map _ _ _ h₁ h₂ x := inclusion_inclusion h₁ h₂ x

/-- The algebraic local spin $*$-algebra $\bigcup_{\Lambda \Subset L} \mathcal{A}_\Lambda$ of a
quantum spin system on site type `L` with single-site basis `S`, formed as the directed limit of
finite-volume matrix algebras $M_{S^\Lambda}(\mathbb{C})$ along `TauCeti.QuantumSpin.inclusion`. -/
@[expose]
def LocalSpinAlgebra (L : Type u) (S : Type v) [DecidableEq L] [Fintype S] [DecidableEq S] :
    Type (max u v) :=
  DirectLimit (fun Λ : Finset L ↦ Matrix (Λ → S) (Λ → S) ℂ)
    (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h)

namespace LocalSpinAlgebra

variable {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S]

/-- Ring structure on `LocalSpinAlgebra L S` inherited from the algebraic direct limit. -/
instance instRing : Ring (LocalSpinAlgebra L S) := inferInstanceAs <| Ring
  (DirectLimit (fun Λ : Finset L ↦ Matrix (Λ → S) (Λ → S) ℂ)
    (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h))

/-- Complex algebra structure on `LocalSpinAlgebra L S`. -/
instance instAlgebra : Algebra ℂ (LocalSpinAlgebra L S) := inferInstanceAs <| Algebra ℂ
  (DirectLimit (fun Λ : Finset L ↦ Matrix (Λ → S) (Λ → S) ℂ)
    (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h))

/-- $*$-ring structure on `LocalSpinAlgebra L S`. -/
instance instStarRing : StarRing (LocalSpinAlgebra L S) := inferInstanceAs <| StarRing
  (DirectLimit (fun Λ : Finset L ↦ Matrix (Λ → S) (Λ → S) ℂ)
    (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h))

/-- Complex $*$-module structure on `LocalSpinAlgebra L S`. -/
instance instStarModule : StarModule ℂ (LocalSpinAlgebra L S) := inferInstanceAs <| StarModule ℂ
  (DirectLimit (fun Λ : Finset L ↦ Matrix (Λ → S) (Λ → S) ℂ)
    (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h))

/-- Canonical unital $*$-algebra homomorphism
`M_{S^Λ}(ℂ) →⋆ₐ[ℂ] LocalSpinAlgebra L S`. -/
@[expose]
def ofLocal (Λ : Finset L) :
    Matrix (Λ → S) (Λ → S) ℂ →⋆ₐ[ℂ] LocalSpinAlgebra L S where
  __ := DirectLimit.Algebra.of (fun Γ : Finset L ↦ Matrix (Γ → S) (Γ → S) ℂ)
    (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h) Λ
  map_star' _ := rfl

/-- Definitional unfolding of `LocalSpinAlgebra.ofLocal` as a direct-limit class. -/
lemma ofLocal_def (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    ofLocal (L := L) (S := S) Λ x =
      (⟦⟨Λ, x⟩⟧ : DirectLimit (fun Γ : Finset L ↦ Matrix (Γ → S) (Γ → S) ℂ)
        (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h)) :=
  rfl

/-- Local algebra embeddings into `LocalSpinAlgebra L S` commute with local inclusions. -/
@[simp, grind =]
theorem ofLocal_inclusion {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (x : Matrix (Λ → S) (Λ → S) ℂ) :
    ofLocal Λ' (inclusion h x) = ofLocal Λ x :=
  DirectLimit.Algebra.of_f (G := fun Γ : Finset L ↦ Matrix (Γ → S) (Γ → S) ℂ)
    (f := fun _ _ h' ↦ inclusion (R := ℂ) (S := S) h') h x

/-- Induction principle on `LocalSpinAlgebra L S` via finite-volume representatives. -/
@[elab_as_elim]
protected theorem induction {P : LocalSpinAlgebra L S → Prop}
    (ih : ∀ (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ), P (ofLocal Λ x))
    (a : LocalSpinAlgebra L S) : P a :=
  DirectLimit.induction _ ih a

/-- Binary induction principle on `LocalSpinAlgebra L S` via a common finite region. -/
@[elab_as_elim]
protected theorem induction₂ {P : LocalSpinAlgebra L S → LocalSpinAlgebra L S → Prop}
    (ih : ∀ (Λ : Finset L) (x y : Matrix (Λ → S) (Λ → S) ℂ),
      P (ofLocal Λ x) (ofLocal Λ y))
    (a b : LocalSpinAlgebra L S) : P a b :=
  DirectLimit.induction₂ _ ih a b

/-- Every element of `LocalSpinAlgebra L S` is localized in some finite region `Λ`. -/
theorem exists_ofLocal (x : LocalSpinAlgebra L S) :
    ∃ (Λ : Finset L) (a : Matrix (Λ → S) (Λ → S) ℂ), x = ofLocal Λ a :=
  DirectLimit.exists_eq_mk (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h) x

/-- Every element of `LocalSpinAlgebra L S` is localized in a region containing `Λ₀`. -/
theorem exists_ofLocal_of_subset (Λ₀ : Finset L) (x : LocalSpinAlgebra L S) :
    ∃ (Λ : Finset L) (_ : Λ₀ ⊆ Λ) (a : Matrix (Λ → S) (Λ → S) ℂ),
      x = ofLocal Λ a := by
  obtain ⟨Γ, a, rfl⟩ := exists_ofLocal x
  exact ⟨Λ₀ ∪ Γ, Finset.subset_union_left, inclusion Finset.subset_union_right a,
    (ofLocal_inclusion Finset.subset_union_right a).symm⟩

/-- Any two elements of `LocalSpinAlgebra L S` admit representatives in a common region. -/
theorem exists_ofLocal₂ (x y : LocalSpinAlgebra L S) :
    ∃ (Λ : Finset L) (a b : Matrix (Λ → S) (Λ → S) ℂ),
      x = ofLocal Λ a ∧ y = ofLocal Λ b :=
  DirectLimit.exists_eq_mk₂ (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h) x y

/-- Observables localized in disjoint finite regions commute in `LocalSpinAlgebra L S`. -/
theorem commute_ofLocal {Λ₁ Λ₂ : Finset L} (hd : Disjoint Λ₁ Λ₂)
    (x : Matrix (Λ₁ → S) (Λ₁ → S) ℂ) (y : Matrix (Λ₂ → S) (Λ₂ → S) ℂ) :
    Commute (ofLocal Λ₁ x) (ofLocal Λ₂ y) := by
  rw [← ofLocal_inclusion (Finset.subset_union_left (s₁ := Λ₁) (s₂ := Λ₂)) x,
    ← ofLocal_inclusion (Finset.subset_union_right (s₁ := Λ₁) (s₂ := Λ₂)) y]
  exact (commute_inclusion_inclusion Finset.subset_union_left
    Finset.subset_union_right hd x y).map (ofLocal (Λ₁ ∪ Λ₂))

/-- Universal algebraic lift of a compatible family of complex-linear maps on local matrix
algebras to a complex-linear map out of `LocalSpinAlgebra L S`. -/
@[expose]
def liftLinear {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (φ : ∀ Λ : Finset L, Matrix (Λ → S) (Λ → S) ℂ →ₗ[ℂ] E)
    (hcompat : ∀ {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) ℂ),
      φ Λ' (inclusion h x) = φ Λ x) :
    LocalSpinAlgebra L S →ₗ[ℂ] E where
  toFun := DirectLimit.lift (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h)
    (fun Λ x ↦ φ Λ x) fun _ _ h x ↦ (hcompat h x).symm
  map_add' := LocalSpinAlgebra.induction₂ fun Λ a b ↦ by
    rw [← map_add (ofLocal Λ)]; exact map_add (φ Λ) a b
  map_smul' c := LocalSpinAlgebra.induction fun Λ a ↦ by
    rw [← map_smul (ofLocal Λ)]; exact map_smul (φ Λ) c a

/-- Evaluation of `LocalSpinAlgebra.liftLinear` on a localized observable. -/
@[simp]
theorem liftLinear_ofLocal {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (φ : ∀ Λ : Finset L, Matrix (Λ → S) (Λ → S) ℂ →ₗ[ℂ] E)
    (hcompat : ∀ {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) ℂ),
      φ Λ' (inclusion h x) = φ Λ x)
    (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    liftLinear φ hcompat (ofLocal Λ x) = φ Λ x :=
  rfl

/-- Universal algebraic lift of a compatible family of unital $*$-algebra homomorphisms on local
matrix algebras to a unital $*$-algebra homomorphism out of `LocalSpinAlgebra L S`. -/
@[expose]
def liftStarAlgHom {B : Type*} [Semiring B] [Algebra ℂ B] [StarRing B]
    (φ : ∀ Λ : Finset L, Matrix (Λ → S) (Λ → S) ℂ →⋆ₐ[ℂ] B)
    (hcompat : ∀ {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) ℂ),
      φ Λ' (inclusion h x) = φ Λ x) :
    LocalSpinAlgebra L S →⋆ₐ[ℂ] B where
  __ := DirectLimit.Algebra.lift (fun Γ : Finset L ↦ Matrix (Γ → S) (Γ → S) ℂ)
    (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h) B (fun Λ ↦ (φ Λ).toAlgHom)
    fun _ _ h x ↦ hcompat h x
  map_star' := DirectLimit.lift_star (f := fun _ _ h ↦ inclusion (R := ℂ) (S := S) h) φ
    fun _ _ h x ↦ (hcompat h x).symm

/-- Evaluation of `LocalSpinAlgebra.liftStarAlgHom` on a localized observable. -/
@[simp]
theorem liftStarAlgHom_ofLocal {B : Type*} [Semiring B] [Algebra ℂ B] [StarRing B]
    (φ : ∀ Λ : Finset L, Matrix (Λ → S) (Λ → S) ℂ →⋆ₐ[ℂ] B)
    (hcompat : ∀ {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) ℂ),
      φ Λ' (inclusion h x) = φ Λ x)
    (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    liftStarAlgHom φ hcompat (ofLocal Λ x) = φ Λ x :=
  rfl

section Normed

variable [Nonempty S]

/-- Two finite-volume observables represent the same element of `LocalSpinAlgebra L S` if and
only if their inclusions into the union region `Λ₁ ∪ Λ₂` coincide. -/
theorem ofLocal_eq_ofLocal_iff {Λ₁ Λ₂ : Finset L}
    (a₁ : Matrix (Λ₁ → S) (Λ₁ → S) ℂ)
    (a₂ : Matrix (Λ₂ → S) (Λ₂ → S) ℂ) :
    ofLocal Λ₁ a₁ = ofLocal Λ₂ a₂ ↔
      inclusion (Finset.subset_union_left (s₁ := Λ₁) (s₂ := Λ₂)) a₁ =
        inclusion (Finset.subset_union_right (s₁ := Λ₁) (s₂ := Λ₂)) a₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← ofLocal_inclusion (Finset.subset_union_left (s₁ := Λ₁) (s₂ := Λ₂)) a₁,
      ← ofLocal_inclusion (Finset.subset_union_right (s₁ := Λ₁) (s₂ := Λ₂)) a₂] at h
    exact DirectLimit.mk_injective (f := fun _ _ h' ↦ inclusion (R := ℂ) (S := S) h')
      (fun _ _ h' ↦ inclusion_injective (R := ℂ) (S := S) h') (Λ₁ ∪ Λ₂) h
  · rw [← ofLocal_inclusion (Finset.subset_union_left (s₁ := Λ₁) (s₂ := Λ₂)) a₁, h,
      ofLocal_inclusion]

/-- The $C^*$-norm on `LocalSpinAlgebra L S` induced by the isometric local operator norms. -/
@[expose]
def addGroupNorm : AddGroupNorm (LocalSpinAlgebra L S) where
  toFun := DirectLimit.lift (fun _ _ h ↦ inclusion (R := ℂ) (S := S) h)
    (fun _ x ↦ ‖x‖) fun _ _ h x ↦ (norm_quantumSpinInclusion h x).symm
  map_zero' := by rw [← map_zero (ofLocal (L := L) (S := S) ∅)]; exact norm_zero
  add_le' := LocalSpinAlgebra.induction₂ fun Λ a b ↦ by
    rw [← map_add (ofLocal Λ)]; exact norm_add_le a b
  neg' := LocalSpinAlgebra.induction fun Λ a ↦ by
    rw [← map_neg (ofLocal Λ)]; exact norm_neg a
  eq_zero_of_map_eq_zero' := LocalSpinAlgebra.induction fun Λ a ha ↦ by
    have ha0 : a = 0 := norm_eq_zero.mp ha
    rw [ha0, map_zero]

/-- Normed additive commutative group structure on `LocalSpinAlgebra L S`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (LocalSpinAlgebra L S) :=
  @AddGroupNorm.toNormedAddCommGroup (LocalSpinAlgebra L S) _ (addGroupNorm (L := L) (S := S))

/-- The norm of a localized observable in `LocalSpinAlgebra L S` equals its matrix $C^*$-norm. -/
@[simp, grind =]
theorem norm_ofLocal (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖ofLocal (L := L) (S := S) Λ x‖ = ‖x‖ :=
  rfl

/-- Normed ring structure on `LocalSpinAlgebra L S`. -/
instance instNormedRing : NormedRing (LocalSpinAlgebra L S) where
  __ : NormedAddCommGroup (LocalSpinAlgebra L S) := inferInstance
  __ : Ring (LocalSpinAlgebra L S) := inferInstance
  norm_mul_le := LocalSpinAlgebra.induction₂ fun Λ a b ↦ by
    rw [← map_mul (ofLocal Λ), norm_ofLocal, norm_ofLocal, norm_ofLocal]; exact norm_mul_le a b

/-- Complex normed space structure on `LocalSpinAlgebra L S`. -/
instance instNormedSpace : NormedSpace ℂ (LocalSpinAlgebra L S) where
  __ : Module ℂ (LocalSpinAlgebra L S) := inferInstance
  norm_smul_le c := LocalSpinAlgebra.induction fun Λ a ↦ by
    rw [← map_smul (ofLocal Λ), norm_ofLocal, norm_ofLocal]; exact (norm_smul c a).le

/-- Uniform continuity of constant complex scalar multiplication on `LocalSpinAlgebra L S`. -/
instance instUniformContinuousConstSMul :
    UniformContinuousConstSMul ℂ (LocalSpinAlgebra L S) where
  uniformContinuous_const_smul c :=
    (LipschitzWith.of_dist_le_mul (K := ‖c‖₊) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub]; exact norm_smul_le c (x - y)).uniformContinuous

/-- Isometric involution on `LocalSpinAlgebra L S`. -/
instance instNormedStarGroup : NormedStarGroup (LocalSpinAlgebra L S) where
  norm_star_le := LocalSpinAlgebra.induction fun Λ a ↦ by
    rw [← map_star (ofLocal Λ), norm_ofLocal, norm_ofLocal]; exact (norm_star a).le

/-- The $C^*$-identity holds on `LocalSpinAlgebra L S`. -/
theorem norm_star_mul_self (x : LocalSpinAlgebra L S) : ‖star x * x‖ = ‖x‖ * ‖x‖ :=
  LocalSpinAlgebra.induction (fun Λ a ↦ by
    rw [← map_star (ofLocal Λ), ← map_mul (ofLocal Λ), norm_ofLocal, norm_ofLocal]
    exact CStarRing.norm_star_mul_self (x := a)) x

/-- The embedding `LocalSpinAlgebra.ofLocal Λ` is an isometry. -/
theorem isometry_ofLocal (Λ : Finset L) : Isometry (ofLocal (L := L) (S := S) Λ) :=
  AddMonoidHomClass.isometry_of_norm (ofLocal Λ) (norm_ofLocal Λ)

/-- The embedding `LocalSpinAlgebra.ofLocal Λ` is injective. -/
theorem injective_ofLocal (Λ : Finset L) : Function.Injective (ofLocal (L := L) (S := S) Λ) :=
  (isometry_ofLocal Λ).injective

end Normed

end LocalSpinAlgebra

end AlgebraicLocalSpin

/-! ### Section 3: The Quasi-Local $C^*$-Algebra -/

section QuasiLocal

/-- The canonical quasi-local $C^*$-algebra
$\mathcal{A}(L, S) = \overline{\bigcup_{\Lambda \Subset L} \mathcal{A}_\Lambda}$
of a quantum spin system on site type `L` with single-site basis `S`, constructed as the uniform
completion of `LocalSpinAlgebra L S`. -/
abbrev QuasiLocalSpinAlgebra (L : Type u) (S : Type v)
    [DecidableEq L] [Fintype S] [DecidableEq S] [Nonempty S] : Type (max u v) :=
  UniformSpace.Completion (LocalSpinAlgebra L S)

variable {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S] [Nonempty S]

/-- Complex normed algebra structure on `QuasiLocalSpinAlgebra L S`. -/
instance instNormedAlgebraQuasiLocalSpinAlgebra :
    NormedAlgebra ℂ (QuasiLocalSpinAlgebra L S) where
  __ : Algebra ℂ (QuasiLocalSpinAlgebra L S) := inferInstance
  norm_smul_le := norm_smul_le

/-- $C^*$-ring structure on `QuasiLocalSpinAlgebra L S` via completion of the $C^*$-identity. -/
instance instCStarRingQuasiLocalSpinAlgebra : CStarRing (QuasiLocalSpinAlgebra L S) :=
  Completion.cstarRing fun x ↦ (LocalSpinAlgebra.norm_star_mul_self x).ge

/-- Unital complex $C^*$-algebra structure on `QuasiLocalSpinAlgebra L S`. -/
instance instCStarAlgebraQuasiLocalSpinAlgebra : CStarAlgebra (QuasiLocalSpinAlgebra L S) where

/-- Spectral partial order on `QuasiLocalSpinAlgebra L S`. -/
instance instPartialOrderQuasiLocalSpinAlgebra : PartialOrder (QuasiLocalSpinAlgebra L S) :=
  CStarAlgebra.spectralOrder (QuasiLocalSpinAlgebra L S)

/-- Spectral star-ordered ring structure on `QuasiLocalSpinAlgebra L S`. -/
instance instStarOrderedRingQuasiLocalSpinAlgebra :
    StarOrderedRing (QuasiLocalSpinAlgebra L S) :=
  CStarAlgebra.spectralOrderedRing (QuasiLocalSpinAlgebra L S)

/-- The canonical unital $*$-algebra embedding
$M_{S^\Lambda}(\mathbb{C}) \to \mathcal{A}(L, S)$ of a finite-volume local algebra into the
quasi-local $C^*$-algebra. -/
@[expose]
def embedLocalSpin (Λ : Finset L) :
    Matrix (Λ → S) (Λ → S) ℂ →⋆ₐ[ℂ] QuasiLocalSpinAlgebra L S where
  toFun x := (LocalSpinAlgebra.ofLocal Λ x : QuasiLocalSpinAlgebra L S)
  map_one' := by rw [map_one]; exact Completion.coe_one (α := LocalSpinAlgebra L S)
  map_mul' _ _ := by rw [map_mul]; exact Completion.coe_mul _ _
  map_zero' := by rw [map_zero]; exact Completion.coe_zero (α := LocalSpinAlgebra L S)
  map_add' _ _ := by rw [map_add]; exact Completion.coe_add _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      Completion.coe_smul, Completion.coe_one (α := LocalSpinAlgebra L S)]
  map_star' _ := by rw [map_star]; exact Completion.coe_star _

/-- Definitional unfolding of `CStarAlgebra.embedLocalSpin`. -/
lemma embedLocalSpin_def (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    embedLocalSpin (L := L) (S := S) Λ x =
      (LocalSpinAlgebra.ofLocal Λ x : QuasiLocalSpinAlgebra L S) :=
  rfl

/-- Local embeddings into `QuasiLocalSpinAlgebra L S` are compatible with local inclusions. -/
@[simp, grind =]
theorem embedLocalSpin_inclusion {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (x : Matrix (Λ → S) (Λ → S) ℂ) :
    embedLocalSpin Λ' (inclusion h x) = embedLocalSpin Λ x :=
  congrArg ((↑) : LocalSpinAlgebra L S → QuasiLocalSpinAlgebra L S)
    (LocalSpinAlgebra.ofLocal_inclusion h x)

/-- Every local embedding into `QuasiLocalSpinAlgebra L S` preserves the $C^*$-norm. -/
@[simp, grind =]
theorem norm_embedLocalSpin (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖embedLocalSpin (L := L) (S := S) Λ x‖ = ‖x‖ :=
  (Completion.norm_coe (LocalSpinAlgebra.ofLocal Λ x)).trans (LocalSpinAlgebra.norm_ofLocal Λ x)

/-- Every local embedding `embedLocalSpin Λ` is an isometry. -/
theorem isometry_embedLocalSpin (Λ : Finset L) :
    Isometry (embedLocalSpin (L := L) (S := S) Λ) :=
  AddMonoidHomClass.isometry_of_norm (embedLocalSpin Λ) (norm_embedLocalSpin Λ)

/-- Every local embedding `embedLocalSpin Λ` is injective. -/
theorem injective_embedLocalSpin (Λ : Finset L) :
    Function.Injective (embedLocalSpin (L := L) (S := S) Λ) :=
  (isometry_embedLocalSpin Λ).injective

/-- Every local embedding `embedLocalSpin Λ` is continuous. -/
theorem continuous_embedLocalSpin (Λ : Finset L) :
    Continuous (embedLocalSpin (L := L) (S := S) Λ) :=
  (isometry_embedLocalSpin Λ).continuous

/-- For any site type `L` and nonempty single-site basis `S`, `QuasiLocalSpinAlgebra L S` is
nontrivial. -/
instance instNontrivialQuasiLocalSpinAlgebra : Nontrivial (QuasiLocalSpinAlgebra L S) := by
  have : Nonempty ((∅ : Finset L) → S) :=
    ⟨fun i ↦ False.elim (Finset.notMem_empty i.val i.property)⟩
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  exact one_ne_zero <| injective_embedLocalSpin (L := L) (S := S) ∅ (by simpa using h10)

/-- Microcausality: observables localized in disjoint finite regions commute in
`QuasiLocalSpinAlgebra L S`. -/
theorem commute_embedLocalSpin {Λ₁ Λ₂ : Finset L} (hd : Disjoint Λ₁ Λ₂)
    (x : Matrix (Λ₁ → S) (Λ₁ → S) ℂ) (y : Matrix (Λ₂ → S) (Λ₂ → S) ℂ) :
    Commute (embedLocalSpin Λ₁ x) (embedLocalSpin Λ₂ y) := by
  rw [← embedLocalSpin_inclusion (Finset.subset_union_left (s₁ := Λ₁) (s₂ := Λ₂)) x,
    ← embedLocalSpin_inclusion (Finset.subset_union_right (s₁ := Λ₁) (s₂ := Λ₂)) y]
  exact (commute_inclusion_inclusion Finset.subset_union_left
    Finset.subset_union_right hd x y).map (embedLocalSpin (Λ₁ ∪ Λ₂))

/-- The union of the images of all finite-volume local algebras is norm-dense in
`QuasiLocalSpinAlgebra L S`. -/
theorem dense_iUnion_range_embedLocalSpin :
    Dense (⋃ Λ : Finset L, Set.range (embedLocalSpin (L := L) (S := S) Λ)) := by
  have heq : (⋃ Λ : Finset L, Set.range (embedLocalSpin (L := L) (S := S) Λ)) =
      Set.range ((↑) : LocalSpinAlgebra L S → QuasiLocalSpinAlgebra L S) := Set.ext fun _ ↦ by
    simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨fun ⟨Λ, x, hx⟩ ↦ ⟨LocalSpinAlgebra.ofLocal Λ x, hx⟩,
      fun ⟨w, hw⟩ ↦ by
        obtain ⟨Λ, x, rfl⟩ := LocalSpinAlgebra.exists_ofLocal w; exact ⟨Λ, x, hw⟩⟩
  rw [heq]; exact Completion.denseRange_coe

/-- For any base finite region `Λ₀`, the union of the images of all finite regions containing
`Λ₀` is norm-dense in `QuasiLocalSpinAlgebra L S`. -/
theorem dense_iUnion_range_embedLocalSpin_of_subset (Λ₀ : Finset L) :
    Dense (⋃ Λ : {Λ : Finset L // Λ₀ ⊆ Λ},
      Set.range (embedLocalSpin (L := L) (S := S) Λ.val)) := by
  have hsub : (⋃ Γ : Finset L, Set.range (embedLocalSpin (L := L) (S := S) Γ)) ⊆
      ⋃ Λ : {Λ : Finset L // Λ₀ ⊆ Λ},
        Set.range (embedLocalSpin (L := L) (S := S) Λ.val) := by
    rintro _ ⟨_, ⟨Γ, rfl⟩, x, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨Λ₀ ∪ Γ, Finset.subset_union_left⟩,
      inclusion Finset.subset_union_right x, embedLocalSpin_inclusion Finset.subset_union_right x⟩
  exact (dense_iUnion_range_embedLocalSpin (L := L) (S := S)).mono hsub

private lemma exists_subset_of_exhausting {M : Type*} {Λ : ℕ → Finset M}
    (hcov : ∀ i : M, ∃ n : ℕ, i ∈ Λ n) (hmono : Monotone Λ) (Δ : Finset M) :
    ∃ n : ℕ, Δ ⊆ Λ n := by
  classical
  induction Δ using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | insert i s _ ih =>
    obtain ⟨n₁, hi⟩ := hcov i
    obtain ⟨n₂, hs⟩ := ih
    refine ⟨max n₁ n₂, Finset.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
    · exact hmono (le_max_left n₁ n₂) hi
    · exact hs.trans (hmono (le_max_right n₁ n₂))

/-- Along any monotone exhausting sequence `Λ : ℕ → Finset L` covering `L`, the union of the
images `embedLocalSpin (Λ n)` is norm-dense in `QuasiLocalSpinAlgebra L S`. -/
theorem dense_iUnion_range_embedLocalSpin_of_exhausting {Λ : ℕ → Finset L}
    (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n) (hmono : Monotone Λ) :
    Dense (⋃ n : ℕ, Set.range (embedLocalSpin (L := L) (S := S) (Λ n))) := by
  have heq : (⋃ n : ℕ, Set.range (embedLocalSpin (L := L) (S := S) (Λ n))) =
      ⋃ Δ : Finset L, Set.range (embedLocalSpin (L := L) (S := S) Δ) := by
    ext z; simp only [Set.mem_iUnion, Set.mem_range]
    refine ⟨fun ⟨n, x, hx⟩ ↦ ⟨Λ n, x, hx⟩, fun ⟨Δ, x, hx⟩ ↦ ?_⟩
    obtain ⟨n, hΔ⟩ := exists_subset_of_exhausting hcov hmono Δ
    exact ⟨n, inclusion hΔ x, by rw [embedLocalSpin_inclusion, hx]⟩
  rw [heq]
  exact dense_iUnion_range_embedLocalSpin

/-- Continuous complex-linear maps out of `QuasiLocalSpinAlgebra L S` are uniquely determined on
all finite-volume local algebras. -/
theorem quasiLocalSpin_clm_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : QuasiLocalSpinAlgebra L S →L[ℂ] E}
    (h : ∀ (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ),
      f (embedLocalSpin Λ x) = g (embedLocalSpin Λ x)) : f = g := by
  ext a
  refine congrFun (Continuous.ext_on (dense_iUnion_range_embedLocalSpin (L := L) (S := S))
    f.continuous g.continuous ?_) a
  rintro _ ⟨_, ⟨Λ, rfl⟩, x, rfl⟩; exact h Λ x

/-- Unital $*$-algebra homomorphisms from `QuasiLocalSpinAlgebra L S` into any unital $C^*$-algebra
are uniquely determined on all finite-volume local algebras. -/
theorem quasiLocalSpin_starAlgHom_ext {B : Type*} [CStarAlgebra B]
    {f g : QuasiLocalSpinAlgebra L S →⋆ₐ[ℂ] B}
    (h : ∀ (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ),
      f (embedLocalSpin Λ x) = g (embedLocalSpin Λ x)) : f = g := by
  ext a
  refine congrFun (Continuous.ext_on (dense_iUnion_range_embedLocalSpin (L := L) (S := S))
    (map_continuous f) (map_continuous g) ?_) a
  rintro _ ⟨_, ⟨Λ, rfl⟩, x, rfl⟩; exact h Λ x

section UniversalLift

private lemma completion_ext_un {Y : Type*} [UniformSpace Y] [T2Space Y] [CompleteSpace Y]
    {f : LocalSpinAlgebra L S → Y} (hf : UniformContinuous f)
    {op₁ : QuasiLocalSpinAlgebra L S → QuasiLocalSpinAlgebra L S} {op₂ : Y → Y}
    (h1 : Continuous op₁) (h2 : Continuous op₂)
    (hfg : ∀ u : LocalSpinAlgebra L S, Completion.extension f (op₁ u) = op₂ (f u))
    (x : QuasiLocalSpinAlgebra L S) :
    Completion.extension f (op₁ x) = op₂ (Completion.extension f x) := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq (Completion.continuous_extension.comp h1)
      (h2.comp Completion.continuous_extension)
  | ih u => rw [hfg u, Completion.extension_coe hf]

private lemma completion_ext_bin {Y : Type*} [UniformSpace Y] [T2Space Y] [CompleteSpace Y]
    {f : LocalSpinAlgebra L S → Y} (hf : UniformContinuous f)
    {op₁ : QuasiLocalSpinAlgebra L S → QuasiLocalSpinAlgebra L S → QuasiLocalSpinAlgebra L S}
    {op₂ : Y → Y → Y}
    (h1 : Continuous fun p : QuasiLocalSpinAlgebra L S × QuasiLocalSpinAlgebra L S ↦
      op₁ p.1 p.2)
    (h2 : Continuous fun p : Y × Y ↦ op₂ p.1 p.2)
    (hfg : ∀ u v : LocalSpinAlgebra L S, Completion.extension f (op₁ u v) = op₂ (f u) (f v))
    (x y : QuasiLocalSpinAlgebra L S) :
    Completion.extension f (op₁ x y) =
      op₂ (Completion.extension f x) (Completion.extension f y) := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Completion.continuous_extension.comp h1)
      (h2.comp ((Completion.continuous_extension.comp continuous_fst).prodMk
        (Completion.continuous_extension.comp continuous_snd)))
  | ih u v => rw [hfg u v, Completion.extension_coe hf, Completion.extension_coe hf]

variable {B : Type*} [CStarAlgebra B]
  (φ : ∀ Λ : Finset L, Matrix (Λ → S) (Λ → S) ℂ →⋆ₐ[ℂ] B)
  (hφ : ∀ ⦃Λ Λ' : Finset L⦄ (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) ℂ),
    φ Λ' (inclusion h x) = φ Λ x)

private lemma lipschitzWith_liftStarAlgHom :
    LipschitzWith 1 (LocalSpinAlgebra.liftStarAlgHom φ fun {_ _} h x ↦ hφ h x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  refine LocalSpinAlgebra.induction (fun Λ a ↦ ?_) (x - y)
  rw [LocalSpinAlgebra.liftStarAlgHom_ofLocal, LocalSpinAlgebra.norm_ofLocal]
  exact NonUnitalStarAlgHom.norm_apply_le (φ Λ).toNonUnitalStarAlgHom a

/-- Universal cocone extension of a compatible family of unital $*$-homomorphisms out of all
finite-volume matrix $C^*$-algebras to a unital $*$-homomorphism out of
`QuasiLocalSpinAlgebra L S`. -/
def quasiLocalSpinAlgebraLift : QuasiLocalSpinAlgebra L S →⋆ₐ[ℂ] B :=
  let huc := (lipschitzWith_liftStarAlgHom φ hφ).uniformContinuous
  { toFun := Completion.extension (LocalSpinAlgebra.liftStarAlgHom φ fun {_ _} h x ↦ hφ h x)
    map_one' := by
      rw [← Completion.coe_one (α := LocalSpinAlgebra L S), Completion.extension_coe huc,
        map_one]
    map_zero' := by
      rw [← Completion.coe_zero (α := LocalSpinAlgebra L S), Completion.extension_coe huc,
        map_zero]
    map_add' := completion_ext_bin huc continuous_add continuous_add
      fun _ _ ↦ by rw [← Completion.coe_add, Completion.extension_coe huc, map_add]
    map_mul' := completion_ext_bin huc continuous_mul continuous_mul
      fun _ _ ↦ by rw [← Completion.coe_mul, Completion.extension_coe huc, map_mul]
    commutes' c := by
      rw [Algebra.algebraMap_eq_smul_one, ← Completion.coe_one (α := LocalSpinAlgebra L S),
        ← Completion.coe_smul, Completion.extension_coe huc, map_smul, map_one,
        Algebra.algebraMap_eq_smul_one]
    map_star' := completion_ext_un huc continuous_star continuous_star
      fun _ ↦ by rw [← Completion.coe_star, Completion.extension_coe huc, map_star] }

@[simp]
theorem quasiLocalSpinAlgebraLift_embedLocalSpin (Λ : Finset L)
    (x : Matrix (Λ → S) (Λ → S) ℂ) :
    quasiLocalSpinAlgebraLift φ hφ (embedLocalSpin Λ x) = φ Λ x :=
  Completion.extension_coe (lipschitzWith_liftStarAlgHom φ hφ).uniformContinuous
    (LocalSpinAlgebra.ofLocal Λ x)

end UniversalLift

/-- Each local embedding `embedLocalSpin Λ` is an order embedding between the matrix Loewner order
and the spectral order on `QuasiLocalSpinAlgebra L S`. -/
theorem embedLocalSpin_le_iff {Λ : Finset L} {x y : Matrix (Λ → S) (Λ → S) ℂ} :
    embedLocalSpin Λ x ≤ embedLocalSpin Λ y ↔ x ≤ y :=
  NonUnitalStarAlgHom.map_le_map_iff (embedLocalSpin (L := L) (S := S) Λ)
    (injective_embedLocalSpin Λ)

/-- A finite-volume observable is positive in `QuasiLocalSpinAlgebra L S` iff it is positive in the
local matrix algebra. -/
@[simp]
theorem embedLocalSpin_nonneg_iff {Λ : Finset L} {x : Matrix (Λ → S) (Λ → S) ℂ} :
    0 ≤ embedLocalSpin Λ x ↔ 0 ≤ x := by
  simpa only [map_zero] using embedLocalSpin_le_iff (L := L) (S := S) (Λ := Λ) (x := 0) (y := x)

/-- A finite-volume observable is positive in `QuasiLocalSpinAlgebra L S` iff it is positive
semidefinite as a matrix. -/
theorem embedLocalSpin_posSemidef_iff {Λ : Finset L} {x : Matrix (Λ → S) (Λ → S) ℂ} :
    0 ≤ embedLocalSpin Λ x ↔ x.PosSemidef :=
  embedLocalSpin_nonneg_iff.trans Matrix.nonneg_iff_posSemidef

/-- Every positive semidefinite local observable embeds as a positive element of
`QuasiLocalSpinAlgebra L S`. -/
theorem embedLocalSpin_nonneg_of_posSemidef {Λ : Finset L} {x : Matrix (Λ → S) (Λ → S) ℂ}
    (hx : x.PosSemidef) : 0 ≤ embedLocalSpin Λ x :=
  embedLocalSpin_posSemidef_iff.mpr hx

/-- Local embeddings into `QuasiLocalSpinAlgebra L S` commute with the Banach-algebra
exponential. -/
theorem exp_embedLocalSpin (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    exp (embedLocalSpin (L := L) (S := S) Λ x) = embedLocalSpin Λ (exp x) :=
  (map_exp_of_mem_ball (𝕂 := ℂ) (embedLocalSpin Λ) (continuous_embedLocalSpin Λ) x
    (by simp [expSeries_radius_eq_top])).symm

end QuasiLocal

/-! ### Section 4: Universal Extension of Local Linear Functionals and States -/

section Extension

variable {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S]

private lemma opNorm_localState_eq_one {Λ : Finset L}
    (ω : Matrix (Λ → S) (Λ → S) ℂ →P[ℂ] ℂ) (h1 : ω 1 = 1) :
    ‖(ω : Matrix (Λ → S) (Λ → S) ℂ →L[ℂ] ℂ)‖ = 1 :=
  Complex.ofReal_injective <| by
    rw [PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one, h1, Complex.ofReal_one]

private lemma norm_localState_apply_le
    (ω : ∀ Λ : Finset L, Matrix (Λ → S) (Λ → S) ℂ →P[ℂ] ℂ)
    (h1 : ∀ Λ : Finset L, ω Λ 1 = 1) (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖(ω Λ : Matrix (Λ → S) (Λ → S) ℂ →L[ℂ] ℂ) x‖ ≤ 1 * ‖x‖ := by
  have hn := opNorm_localState_eq_one (ω Λ) (h1 Λ)
  simpa [hn] using (ω Λ : Matrix (Λ → S) (Λ → S) ℂ →L[ℂ] ℂ).le_opNorm x

variable [Nonempty S]

section FunctionalExtension

variable (φ : ∀ Λ : Finset L, Matrix (Λ → S) (Λ → S) ℂ →L[ℂ] ℂ)
  (C : ℝ) (hC : 0 ≤ C)
  (hbdd : ∀ (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ), ‖φ Λ x‖ ≤ C * ‖x‖)
  (hcompat : ∀ {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) ℂ),
    φ Λ' (inclusion h x) = φ Λ x)

/-- Universal continuous extension of a uniformly bounded compatible family of local linear
functionals `φ Λ : M_{S^Λ}(ℂ) →L[ℂ] ℂ` to `QuasiLocalSpinAlgebra L S →L[ℂ] ℂ`. -/
def extendLocalFunctional : QuasiLocalSpinAlgebra L S →L[ℂ] ℂ :=
  let φ₀ : LocalSpinAlgebra L S →ₗ[ℂ] ℂ :=
    LocalSpinAlgebra.liftLinear (fun Λ ↦ (φ Λ).toLinearMap) hcompat
  have hlip : LipschitzWith ⟨C, hC⟩ φ₀ :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact LocalSpinAlgebra.induction (fun Λ a ↦ by
        change ‖φ Λ a‖ ≤ C * ‖LocalSpinAlgebra.ofLocal Λ a‖
        rw [LocalSpinAlgebra.norm_ofLocal]
        exact hbdd Λ a) (x - y)
  ({ toLinearMap := φ₀, cont := hlip.continuous } :
    LocalSpinAlgebra L S →L[ℂ] ℂ).fromCompletion

/-- On each finite-volume local algebra, `extendLocalFunctional` recovers `φ Λ`. -/
@[simp]
theorem extendLocalFunctional_embedLocalSpin (Λ : Finset L)
    (x : Matrix (Λ → S) (Λ → S) ℂ) :
    extendLocalFunctional φ C hC hbdd hcompat (embedLocalSpin Λ x) = φ Λ x := by
  change ContinuousLinearMap.fromCompletion _ (LocalSpinAlgebra.ofLocal Λ x :
    QuasiLocalSpinAlgebra L S) = φ Λ x
  rw [ContinuousLinearMap.fromCompletion_apply_coe]; rfl

/-- The operator norm of `extendLocalFunctional` is bounded above by the uniform bound `C`. -/
theorem norm_extendLocalFunctional_le :
    ‖extendLocalFunctional φ C hC hbdd hcompat‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun a ↦ ?_
  induction a using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih u =>
    obtain ⟨Λ, x, rfl⟩ := LocalSpinAlgebra.exists_ofLocal u
    change ‖extendLocalFunctional φ C hC hbdd hcompat (embedLocalSpin Λ x)‖ ≤
      C * ‖embedLocalSpin Λ x‖
    rw [extendLocalFunctional_embedLocalSpin, norm_embedLocalSpin]
    exact hbdd Λ x

end FunctionalExtension

section StateExtension

variable (ω : ∀ Λ : Finset L, Matrix (Λ → S) (Λ → S) ℂ →P[ℂ] ℂ)
  (h1 : ∀ Λ : Finset L, ω Λ 1 = 1)
  (hcompat : ∀ {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) ℂ),
    ω Λ' (inclusion h x) = ω Λ x)

/-- Universal extension of a compatible family of local states `ω Λ : M_{S^Λ}(ℂ) →P[ℂ] ℂ`
to a state on `QuasiLocalSpinAlgebra L S`. -/
def extendLocalState : QuasiLocalSpinAlgebra L S →P[ℂ] ℂ :=
  let φ : QuasiLocalSpinAlgebra L S →L[ℂ] ℂ :=
    extendLocalFunctional (fun Λ ↦ (ω Λ : Matrix (Λ → S) (Λ → S) ℂ →L[ℂ] ℂ))
      1 zero_le_one (norm_localState_apply_le ω h1) hcompat
  have hφ1 : φ 1 = 1 := by
    rw [← map_one (embedLocalSpin (L := L) (S := S) ∅)]
    exact (extendLocalFunctional_embedLocalSpin _ _ _ _ _ ∅ 1).trans (h1 ∅)
  have hnorm_eq : ‖φ‖ = 1 := le_antisymm (norm_extendLocalFunctional_le _ _ _ _ _) <| by
    have hle := φ.le_opNorm (1 : QuasiLocalSpinAlgebra L S)
    simpa [hφ1] using hle
  { toContinuousLinearMap := φ
    monotone' := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr
      (by rw [hnorm_eq, hφ1]; simp) }

/-- On each finite-volume local algebra, `extendLocalState` recovers `ω Λ`. -/
@[simp]
theorem extendLocalState_embedLocalSpin (Λ : Finset L) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    extendLocalState ω h1 hcompat (embedLocalSpin Λ x) = ω Λ x :=
  extendLocalFunctional_embedLocalSpin
    (fun Γ ↦ (ω Γ : Matrix (Γ → S) (Γ → S) ℂ →L[ℂ] ℂ)) 1 zero_le_one
    (norm_localState_apply_le ω h1) hcompat Λ x

/-- The extended local state is normalized (`ω 1 = 1`). -/
@[simp]
theorem extendLocalState_one : extendLocalState ω h1 hcompat 1 = 1 := by
  rw [← map_one (embedLocalSpin (L := L) (S := S) ∅), extendLocalState_embedLocalSpin, h1 ∅]

/-- The extended local state has operator norm `1`. -/
theorem norm_extendLocalState :
    ‖(extendLocalState ω h1 hcompat : QuasiLocalSpinAlgebra L S →L[ℂ] ℂ)‖ = 1 :=
  Complex.ofReal_injective <| by
    rw [PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one, extendLocalState_one,
      Complex.ofReal_one]

end StateExtension
end Extension

/-! ### Section 5: Covariant Site-Embedding Endomorphisms -/

section SiteEmbedding

/-- Configuration bijection `(Λ → S) ≃ (Λ.map f → S)` from an injective site map `f`. -/
@[expose]
def siteMapConfigEquiv {L : Type u} {L' : Type u'} {S : Type v} (f : L ↪ L') (Λ : Finset L) :
    (Λ → S) ≃ (Λ.map f → S) :=
  Equiv.arrowCongr
    { toFun := fun i ↦ ⟨f i.val, Finset.mem_map_of_mem f i.property⟩
      invFun := fun j ↦
        ⟨(Finset.mem_map.mp j.property).choose, (Finset.mem_map.mp j.property).choose_spec.1⟩
      left_inv := fun i ↦ Subtype.ext <| f.injective (Finset.mem_map.mp
        (Finset.mem_map_of_mem f i.property)).choose_spec.2
      right_inv := fun j ↦ Subtype.ext (Finset.mem_map.mp j.property).choose_spec.2 }
    (Equiv.refl S)

variable {L : Type u} {L' : Type u'} {L'' : Type u''} {S : Type v}
  [DecidableEq L] [DecidableEq L'] [DecidableEq L''] [Fintype S] [DecidableEq S]

/-- Unital $*$-homomorphism `A_Λ →⋆ₐ[ℂ] A_{Λ.map f}` induced on local matrix algebras by
an injective site map `f : L ↪ L'`. -/
@[expose]
def spinMapRegion (f : L ↪ L') (Λ : Finset L) :
    Matrix (Λ → S) (Λ → S) ℂ →⋆ₐ[ℂ] Matrix (Λ.map f → S) (Λ.map f → S) ℂ :=
  (Matrix.reindexStarAlgEquiv ℂ ℂ (siteMapConfigEquiv (S := S) f Λ)).toStarAlgHom

@[simp]
theorem spinMapRegion_apply (f : L ↪ L') (Λ : Finset L)
    (x : Matrix (Λ → S) (Λ → S) ℂ) (σ τ : Λ.map f → S) :
    spinMapRegion f Λ x σ τ =
      x (fun i ↦ σ ⟨f i.val, Finset.mem_map_of_mem f i.property⟩)
        (fun i ↦ τ ⟨f i.val, Finset.mem_map_of_mem f i.property⟩) := rfl

/-- Every local site-relabelling morphism `spinMapRegion f Λ` is injective. -/
theorem spinMapRegion_injective (f : L ↪ L') (Λ : Finset L) :
    Function.Injective (spinMapRegion (S := S) f Λ) :=
  (Matrix.reindexStarAlgEquiv ℂ ℂ (siteMapConfigEquiv (S := S) f Λ)).injective

/-- Every local site-relabelling morphism `spinMapRegion f Λ` preserves the operator norm. -/
@[simp]
theorem norm_spinMapRegion (f : L ↪ L') (Λ : Finset L)
    (x : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖spinMapRegion f Λ x‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map (spinMapRegion f Λ).toNonUnitalStarAlgHom
    (spinMapRegion_injective f Λ) x

/-- Local site-relabelling commutes with local spin inclusions. -/
theorem spinMapRegion_inclusion (f : L ↪ L') {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (x : Matrix (Λ → S) (Λ → S) ℂ) :
    spinMapRegion f Λ' (inclusion h x) =
      inclusion (Finset.map_subset_map.mpr h) (spinMapRegion f Λ x) := by
  ext σ τ
  change inclusion h x ((siteMapConfigEquiv f Λ').symm σ) ((siteMapConfigEquiv f Λ').symm τ) =
    inclusion (Finset.map_subset_map.mpr h) (spinMapRegion f Λ x) σ τ
  simp only [inclusion_apply]
  have hcond : (∀ i : Λ', (i : L) ∉ Λ →
      σ ⟨f i.val, Finset.mem_map_of_mem f i.property⟩ =
        τ ⟨f i.val, Finset.mem_map_of_mem f i.property⟩) ↔
      (∀ k : Λ'.map f, (k : L') ∉ Λ.map f → σ k = τ k) := by
    refine ⟨fun H k hk ↦ ?_, fun H i hi ↦
      H ⟨f i.val, Finset.mem_map_of_mem f i.property⟩ (by simpa [Finset.mem_map' f] using hi)⟩
    obtain ⟨j, hj, hfj⟩ := Finset.mem_map.mp k.property
    have hnot : j ∉ Λ := fun hjΛ ↦ hk (hfj ▸ Finset.mem_map_of_mem f hjΛ)
    have hk_eq : (⟨f j, Finset.mem_map_of_mem f hj⟩ : Λ'.map f) = k := Subtype.ext hfj
    simpa [hk_eq] using H ⟨j, hj⟩ hnot
  exact if_congr hcond rfl rfl

variable [Nonempty S]

/-- Covariant unital $*$-homomorphism
`QuasiLocalSpinAlgebra L S →⋆ₐ[ℂ] QuasiLocalSpinAlgebra L' S` induced by a site map
`f : L ↪ L'`. -/
def quasiLocalSpinAlgebraMap (f : L ↪ L') :
    QuasiLocalSpinAlgebra L S →⋆ₐ[ℂ] QuasiLocalSpinAlgebra L' S :=
  quasiLocalSpinAlgebraLift
    (fun Λ ↦ (embedLocalSpin (Λ.map f)).comp (spinMapRegion f Λ))
    fun _ _ h x ↦ by
      simp only [StarAlgHom.comp_apply, spinMapRegion_inclusion, embedLocalSpin_inclusion]

@[simp]
theorem quasiLocalSpinAlgebraMap_embedLocalSpin (f : L ↪ L') (Λ : Finset L)
    (x : Matrix (Λ → S) (Λ → S) ℂ) :
    quasiLocalSpinAlgebraMap (S := S) f (embedLocalSpin Λ x) =
      embedLocalSpin (Λ.map f) (spinMapRegion f Λ x) :=
  quasiLocalSpinAlgebraLift_embedLocalSpin _ _ Λ x

/-- The identity site embedding induces the identity $*$-homomorphism on
`QuasiLocalSpinAlgebra L S`. -/
@[simp]
theorem quasiLocalSpinAlgebraMap_id :
    quasiLocalSpinAlgebraMap (S := S) (Function.Embedding.refl L) =
      StarAlgHom.id ℂ (QuasiLocalSpinAlgebra L S) := by
  refine quasiLocalSpin_starAlgHom_ext fun Λ x ↦ ?_
  rw [quasiLocalSpinAlgebraMap_embedLocalSpin]
  change embedLocalSpin (Λ.map (.refl L)) (spinMapRegion (.refl L) Λ x) = embedLocalSpin Λ x
  have hsub : Λ.map (Function.Embedding.refl L) ⊆ Λ := by simp
  rw [← embedLocalSpin_inclusion hsub]
  congr 1; ext σ τ
  have hmem : ∀ i : Λ, (i : L) ∈ Λ.map (Function.Embedding.refl L) := fun i ↦ by simp [i.property]
  simp only [inclusion_apply, hmem, not_true_eq_false, IsEmpty.forall_iff,
    implies_true, ↓reduceIte]
  rfl

/-- Functoriality of `quasiLocalSpinAlgebraMap` under composition of site embeddings. -/
theorem quasiLocalSpinAlgebraMap_comp (f : L ↪ L') (g : L' ↪ L'') :
    (quasiLocalSpinAlgebraMap (S := S) g).comp (quasiLocalSpinAlgebraMap (S := S) f) =
      quasiLocalSpinAlgebraMap (S := S) (f.trans g) := by
  refine quasiLocalSpin_starAlgHom_ext fun Λ x ↦ ?_
  simp only [StarAlgHom.comp_apply, quasiLocalSpinAlgebraMap_embedLocalSpin]
  have hsub : (Λ.map f).map g ⊆ Λ.map (f.trans g) := by rw [Finset.map_map]
  rw [← embedLocalSpin_inclusion hsub]
  congr 1; ext σ τ
  have hmem : ∀ k : Λ.map (f.trans g), (k : L'') ∈ (Λ.map f).map g := fun k ↦ by
    simp [Finset.map_map]
  simp only [inclusion_apply, hmem, not_true_eq_false, IsEmpty.forall_iff,
    implies_true, ↓reduceIte]
  rfl

/-- Every site embedding induces a norm-preserving $*$-homomorphism on
`QuasiLocalSpinAlgebra`. -/
@[simp]
theorem norm_quasiLocalSpinAlgebraMap (f : L ↪ L') (z : QuasiLocalSpinAlgebra L S) :
    ‖quasiLocalSpinAlgebraMap (S := S) f z‖ = ‖z‖ := by
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_norm.comp (map_continuous _)) continuous_norm
  | ih w =>
    obtain ⟨Λ, x, rfl⟩ := LocalSpinAlgebra.exists_ofLocal w
    change ‖quasiLocalSpinAlgebraMap (S := S) f (embedLocalSpin Λ x)‖ =
      ‖embedLocalSpin Λ x‖
    rw [quasiLocalSpinAlgebraMap_embedLocalSpin, norm_embedLocalSpin, norm_spinMapRegion,
      norm_embedLocalSpin]

/-- For every injective site map `f`, `quasiLocalSpinAlgebraMap f` is an isometry. -/
theorem quasiLocalSpinAlgebraMap_isometry (f : L ↪ L') :
    Isometry (quasiLocalSpinAlgebraMap (S := S) f) :=
  AddMonoidHomClass.isometry_of_norm (quasiLocalSpinAlgebraMap f)
    (norm_quasiLocalSpinAlgebraMap f)

end SiteEmbedding

/-! ### Section 6: Projective States, Single-Region Extensions, and Weak-* Convergence -/

section ProjectiveAndWeakStar

variable {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S]

/-- Projective compatibility of a sequence of local states `φ n` along a monotone chain of
finite regions `Λ : ℕ → Finset L`. -/
def IsProjectiveLocalStateSeq {Λ : ℕ → Finset L} (hmono : Monotone Λ)
    (φ : ∀ n : ℕ, WeakDual ℂ (Matrix (Λ n → S) (Λ n → S) ℂ)) : Prop :=
  (∀ n : ℕ, φ n ∈ TauCeti.stateSpace (Matrix (Λ n → S) (Λ n → S) ℂ)) ∧
    ∀ (n : ℕ) (x : Matrix (Λ n → S) (Λ n → S) ℂ),
      φ (n + 1) (inclusion (hmono (Nat.le_succ n)) x) = φ n x

/-- Characterization of `IsProjectiveLocalStateSeq` in terms of local states and compatibility. -/
theorem isProjectiveLocalStateSeq_iff {Λ : ℕ → Finset L} (hmono : Monotone Λ)
    (φ : ∀ n : ℕ, WeakDual ℂ (Matrix (Λ n → S) (Λ n → S) ℂ)) :
    IsProjectiveLocalStateSeq hmono φ ↔
      (∀ n : ℕ, φ n ∈ TauCeti.stateSpace (Matrix (Λ n → S) (Λ n → S) ℂ)) ∧
        ∀ (n : ℕ) (x : Matrix (Λ n → S) (Λ n → S) ℂ),
          φ (n + 1) (inclusion (hmono (Nat.le_succ n)) x) = φ n x :=
  Iff.rfl

/-- Multi-step compatibility of a projective local state sequence for arbitrary `m ≤ n`. -/
theorem IsProjectiveLocalStateSeq.map_inclusion {Λ : ℕ → Finset L} {hmono : Monotone Λ}
    {φ : ∀ n : ℕ, WeakDual ℂ (Matrix (Λ n → S) (Λ n → S) ℂ)}
    (hφ : IsProjectiveLocalStateSeq hmono φ) {m n : ℕ} (hmn : m ≤ n)
    (x : Matrix (Λ m → S) (Λ m → S) ℂ) :
    φ n (inclusion (hmono hmn) x) = φ m x := by
  induction n with
  | zero => obtain rfl := Nat.le_zero.mp hmn; simp
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h; simp
    · have hle : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hmn h)
      rw [show hmono hmn = (hmono hle).trans (hmono (Nat.le_succ n)) from rfl,
        ← inclusion_inclusion (hmono hle) (hmono (Nat.le_succ n)), hφ.2 n _, ih hle]

section ProjectiveStateExtension

variable {Λ : ℕ → Finset L}
  {φ : ∀ n : ℕ, WeakDual ℂ (Matrix (Λ n → S) (Λ n → S) ℂ)}

private def projAlgebraFunctional (hmono : Monotone Λ) (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n)
    (φ : ∀ n : ℕ, WeakDual ℂ (Matrix (Λ n → S) (Λ n → S) ℂ)) (Δ : Finset L) :
    Matrix (Δ → S) (Δ → S) ℂ →L[ℂ] ℂ := by
  classical
  let idx := Nat.find (exists_subset_of_exhausting hcov hmono Δ)
  have hidx : Δ ⊆ Λ idx := Nat.find_spec (exists_subset_of_exhausting hcov hmono Δ)
  exact (WeakDual.toStrongDual (φ idx)).comp
    (LinearMap.toContinuousLinearMap (inclusion (R := ℂ) (S := S) hidx).toLinearMap)

private lemma projAlgebraFunctional_eq_of_subset {hmono : Monotone Λ}
    (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n) (hφ : IsProjectiveLocalStateSeq hmono φ)
    {Δ : Finset L} {n : ℕ} (hΔ : Δ ⊆ Λ n) (x : Matrix (Δ → S) (Δ → S) ℂ) :
    projAlgebraFunctional hmono hcov φ Δ x = φ n (inclusion hΔ x) := by
  classical
  let idx := Nat.find (exists_subset_of_exhausting hcov hmono Δ)
  have hidx : Δ ⊆ Λ idx := Nat.find_spec (exists_subset_of_exhausting hcov hmono Δ)
  change φ idx (inclusion hidx x) = φ n (inclusion hΔ x)
  rw [← hφ.map_inclusion (le_max_left idx n), ← hφ.map_inclusion (le_max_right idx n),
    inclusion_inclusion, inclusion_inclusion]

private lemma projAlgebraFunctional_compat {hmono : Monotone Λ}
    (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n) (hφ : IsProjectiveLocalStateSeq hmono φ)
    {Δ₁ Δ₂ : Finset L} (h : Δ₁ ⊆ Δ₂) (x : Matrix (Δ₁ → S) (Δ₁ → S) ℂ) :
    projAlgebraFunctional hmono hcov φ Δ₂ (inclusion h x) =
      projAlgebraFunctional hmono hcov φ Δ₁ x := by
  obtain ⟨n, h₂⟩ := exists_subset_of_exhausting hcov hmono Δ₂
  rw [projAlgebraFunctional_eq_of_subset hcov hφ h₂,
    projAlgebraFunctional_eq_of_subset hcov hφ (h.trans h₂), inclusion_inclusion]

variable [Nonempty S]

private lemma projAlgebraFunctional_norm_le {hmono : Monotone Λ}
    (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n) (hφ : IsProjectiveLocalStateSeq hmono φ)
    (Δ : Finset L) (x : Matrix (Δ → S) (Δ → S) ℂ) :
    ‖projAlgebraFunctional hmono hcov φ Δ x‖ ≤ 1 * ‖x‖ := by
  obtain ⟨n, hΔ⟩ := exists_subset_of_exhausting hcov hmono Δ
  rw [one_mul, projAlgebraFunctional_eq_of_subset hcov hφ hΔ]
  exact (TauCeti.norm_apply_le_of_mem_stateSpace (hφ.1 n) _).trans
    (norm_quantumSpinInclusion hΔ x).le

/-- Unique global state on `QuasiLocalSpinAlgebra L S` extending a projective sequence of local
states along a monotone exhausting sequence of finite regions `Λ : ℕ → Finset L`. -/
def projectiveSpinAlgebraState (hmono : Monotone Λ) (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n)
    (hφ : IsProjectiveLocalStateSeq hmono φ) : WeakDual ℂ (QuasiLocalSpinAlgebra L S) :=
  StrongDual.toWeakDual <|
    extendLocalFunctional (projAlgebraFunctional hmono hcov φ) 1 zero_le_one
      (projAlgebraFunctional_norm_le hcov hφ)
      (fun {_ _} h x ↦ projAlgebraFunctional_compat hcov hφ h x)

/-- Evaluation of `projectiveSpinAlgebraState` on any region `Δ ⊆ Λ n` agrees with `φ n`
composed with `inclusion`. -/
theorem projectiveSpinAlgebraState_embedLocalSpin_of_subset (hmono : Monotone Λ)
    (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n) (hφ : IsProjectiveLocalStateSeq hmono φ)
    {Δ : Finset L} {n : ℕ} (hΔ : Δ ⊆ Λ n) (x : Matrix (Δ → S) (Δ → S) ℂ) :
    projectiveSpinAlgebraState hmono hcov hφ (embedLocalSpin Δ x) = φ n (inclusion hΔ x) := by
  refine (extendLocalFunctional_embedLocalSpin (projAlgebraFunctional hmono hcov φ) 1 zero_le_one
    (projAlgebraFunctional_norm_le hcov hφ)
    (fun {_ _} h x ↦ projAlgebraFunctional_compat hcov hφ h x) Δ x).trans
    (projAlgebraFunctional_eq_of_subset hcov hφ hΔ x)

@[simp]
theorem projectiveSpinAlgebraState_embedLocalSpin (hmono : Monotone Λ)
    (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n) (hφ : IsProjectiveLocalStateSeq hmono φ) (n : ℕ)
    (x : Matrix (Λ n → S) (Λ n → S) ℂ) :
    projectiveSpinAlgebraState hmono hcov hφ (embedLocalSpin (Λ n) x) = φ n x := by
  simpa using projectiveSpinAlgebraState_embedLocalSpin_of_subset hmono hcov hφ
    (subset_refl (Λ n)) x

/-- `projectiveSpinAlgebraState` belongs to
`TauCeti.stateSpace (QuasiLocalSpinAlgebra L S)`. -/
theorem projectiveSpinAlgebraState_mem_stateSpace (hmono : Monotone Λ)
    (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n) (hφ : IsProjectiveLocalStateSeq hmono φ) :
    projectiveSpinAlgebraState hmono hcov hφ ∈
      TauCeti.stateSpace (QuasiLocalSpinAlgebra L S) := by
  let ω := projectiveSpinAlgebraState hmono hcov hφ
  have h1 : ω 1 = 1 := by
    rw [← map_one (embedLocalSpin (L := L) (S := S) (Λ 0)),
      projectiveSpinAlgebraState_embedLocalSpin]
    exact TauCeti.map_one_of_mem_stateSpace (hφ.1 0)
  refine TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr ⟨le_antisymm ?_ ?_, h1⟩
  · exact norm_extendLocalFunctional_le (projAlgebraFunctional hmono hcov φ) 1 zero_le_one
      (projAlgebraFunctional_norm_le hcov hφ)
      (fun {_ _} h x ↦ projAlgebraFunctional_compat hcov hφ h x)
  · have hle := (WeakDual.toStrongDual ω).le_opNorm (1 : QuasiLocalSpinAlgebra L S)
    simpa [h1] using hle

/-- Uniqueness of the global functional extending a projective sequence of local states along an
exhausting sequence of finite regions. -/
theorem eq_projectiveSpinAlgebraState_of_forall_embed (hmono : Monotone Λ)
    (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n) (hφ : IsProjectiveLocalStateSeq hmono φ)
    {ω : WeakDual ℂ (QuasiLocalSpinAlgebra L S)}
    (hω : ∀ (n : ℕ) (x : Matrix (Λ n → S) (Λ n → S) ℂ),
      ω (embedLocalSpin (Λ n) x) = φ n x) :
    ω = projectiveSpinAlgebraState hmono hcov hφ := by
  refine DFunLike.ext _ _ fun z ↦ ?_
  induction z using Completion.induction_on with
  | hp =>
    exact isClosed_eq (WeakDual.toStrongDual ω).continuous
      (WeakDual.toStrongDual (projectiveSpinAlgebraState hmono hcov hφ)).continuous
  | ih u =>
    obtain ⟨Δ, y, rfl⟩ := LocalSpinAlgebra.exists_ofLocal u
    obtain ⟨n, hΔ⟩ := exists_subset_of_exhausting hcov hmono Δ
    change ω (embedLocalSpin Δ y) =
      projectiveSpinAlgebraState hmono hcov hφ (embedLocalSpin Δ y)
    rw [← embedLocalSpin_inclusion hΔ y, hω n _, projectiveSpinAlgebraState_embedLocalSpin]

end ProjectiveStateExtension

variable [Nonempty S]

section SingleRegionStateExtension

private def singleRegionLocalFamily (Λ : Finset L)
    (ω : WeakDual ℂ (Matrix (Λ → S) (Λ → S) ℂ))
    (hω : ω ∈ TauCeti.stateSpace (Matrix (Λ → S) (Λ → S) ℂ)) (Δ : Finset L) :
    Matrix (Δ → S) (Δ → S) ℂ →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.mk₀
    ((WeakDual.toStrongDual ω).comp
      (LinearMap.toContinuousLinearMap
        ((quantumSpinExpectation (S := S)
            (Finset.subset_union_left : Λ ⊆ Λ ∪ Δ)).toLinearMap.comp
          (inclusion (R := ℂ) (S := S)
            (Finset.subset_union_right : Δ ⊆ Λ ∪ Δ)).toLinearMap)))
    fun _ hx ↦ TauCeti.map_nonneg_of_mem_stateSpace hω <|
      (quantumSpinExpectation Finset.subset_union_left).map_nonneg
        (map_nonneg (inclusion Finset.subset_union_right) hx)

private lemma singleRegionLocalFamily_one (Λ : Finset L)
    (ω : WeakDual ℂ (Matrix (Λ → S) (Λ → S) ℂ))
    (hω : ω ∈ TauCeti.stateSpace (Matrix (Λ → S) (Λ → S) ℂ)) (Δ : Finset L) :
    singleRegionLocalFamily Λ ω hω Δ 1 = 1 := by
  change ω (quantumSpinExpectation Finset.subset_union_left
    (inclusion Finset.subset_union_right 1)) = 1
  rw [map_one, quantumSpinExpectation_one, TauCeti.map_one_of_mem_stateSpace hω]

private lemma singleRegionLocalFamily_compat (Λ : Finset L)
    (ω : WeakDual ℂ (Matrix (Λ → S) (Λ → S) ℂ))
    (hω : ω ∈ TauCeti.stateSpace (Matrix (Λ → S) (Λ → S) ℂ))
    {Δ₁ Δ₂ : Finset L} (h : Δ₁ ⊆ Δ₂) (x : Matrix (Δ₁ → S) (Δ₁ → S) ℂ) :
    singleRegionLocalFamily Λ ω hω Δ₂ (inclusion h x) =
      singleRegionLocalFamily Λ ω hω Δ₁ x := by
  change ω (quantumSpinExpectation Finset.subset_union_left
      (inclusion Finset.subset_union_right (inclusion h x))) =
    ω (quantumSpinExpectation Finset.subset_union_left
      (inclusion Finset.subset_union_right x))
  have hU : Λ ∪ Δ₁ ⊆ Λ ∪ Δ₂ := Finset.union_subset_union (subset_refl Λ) h
  rw [inclusion_inclusion,
    show (Finset.subset_union_left : Λ ⊆ Λ ∪ Δ₂) =
      (Finset.subset_union_left : Λ ⊆ Λ ∪ Δ₁).trans hU from rfl,
    ← quantumSpinExpectation_quantumSpinExpectation Finset.subset_union_left hU,
    quantumSpinExpectation_inclusion_of_subset Finset.subset_union_right hU
      (h.trans Finset.subset_union_right)]

/-- Canonical conditional-expectation extension of a local state `ω` on region `Λ` to a global
state on `QuasiLocalSpinAlgebra L S` (extending outside `Λ` by the normalized tracial state). -/
def extendSingleRegionState (Λ : Finset L)
    (ω : WeakDual ℂ (Matrix (Λ → S) (Λ → S) ℂ))
    (hω : ω ∈ TauCeti.stateSpace (Matrix (Λ → S) (Λ → S) ℂ)) :
    WeakDual ℂ (QuasiLocalSpinAlgebra L S) :=
  StrongDual.toWeakDual
    (extendLocalState (singleRegionLocalFamily Λ ω hω) (singleRegionLocalFamily_one Λ ω hω)
      (singleRegionLocalFamily_compat Λ ω hω) : QuasiLocalSpinAlgebra L S →L[ℂ] ℂ)

/-- The canonical extension `extendSingleRegionState Λ ω hω` belongs to the global state space
`TauCeti.stateSpace (QuasiLocalSpinAlgebra L S)`. -/
theorem extendSingleRegionState_mem_stateSpace (Λ : Finset L)
    (ω : WeakDual ℂ (Matrix (Λ → S) (Λ → S) ℂ))
    (hω : ω ∈ TauCeti.stateSpace (Matrix (Λ → S) (Λ → S) ℂ)) :
    extendSingleRegionState Λ ω hω ∈ TauCeti.stateSpace (QuasiLocalSpinAlgebra L S) :=
  (PositiveContinuousLinearMap.toWeakDual_mem_stateSpace_iff
    (extendLocalState (singleRegionLocalFamily Λ ω hω) (singleRegionLocalFamily_one Λ ω hω)
      (singleRegionLocalFamily_compat Λ ω hω))).mpr (norm_extendLocalState _ _ _)

/-- On any subregion `Δ ⊆ Λ`, `extendSingleRegionState Λ ω hω` agrees with `ω` composed with
`inclusion h`. -/
theorem extendSingleRegionState_embedLocalSpin_of_subset {Δ Λ : Finset L} (h : Δ ⊆ Λ)
    (ω : WeakDual ℂ (Matrix (Λ → S) (Λ → S) ℂ))
    (hω : ω ∈ TauCeti.stateSpace (Matrix (Λ → S) (Λ → S) ℂ))
    (x : Matrix (Δ → S) (Δ → S) ℂ) :
    extendSingleRegionState Λ ω hω (embedLocalSpin Δ x) = ω (inclusion h x) := by
  refine (extendLocalState_embedLocalSpin (singleRegionLocalFamily Λ ω hω)
    (singleRegionLocalFamily_one Λ ω hω)
    (fun {_ _} h y ↦ singleRegionLocalFamily_compat Λ ω hω h y) Δ x).trans ?_
  change ω (quantumSpinExpectation Finset.subset_union_left
    (inclusion Finset.subset_union_right x)) = ω (inclusion h x)
  rw [quantumSpinExpectation_inclusion_of_subset h Finset.subset_union_left
    Finset.subset_union_right]

@[simp]
theorem extendSingleRegionState_embedLocalSpin_self (Λ : Finset L)
    (ω : WeakDual ℂ (Matrix (Λ → S) (Λ → S) ℂ))
    (hω : ω ∈ TauCeti.stateSpace (Matrix (Λ → S) (Λ → S) ℂ))
    (x : Matrix (Λ → S) (Λ → S) ℂ) :
    extendSingleRegionState Λ ω hω (embedLocalSpin Λ x) = ω x := by
  simpa using extendSingleRegionState_embedLocalSpin_of_subset (subset_refl Λ) ω hω x

end SingleRegionStateExtension

/-- **Weak-* convergence criterion on `TauCeti.stateSpace (QuasiLocalSpinAlgebra L S)`**: along
any monotone exhausting sequence of finite regions `Λ : ℕ → Finset L`, a sequence of states
converges weak-* to a state `ω` if and only if it converges pointwise on every local algebra
`A_{Λ N}`. -/
theorem tendsto_stateSpace_quasiLocalSpinAlgebra_iff {Λ : ℕ → Finset L} (hmono : Monotone Λ)
    (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n)
    {ω_seq : ℕ → WeakDual ℂ (QuasiLocalSpinAlgebra L S)}
    {ω : WeakDual ℂ (QuasiLocalSpinAlgebra L S)}
    (hseq : ∀ k : ℕ, ω_seq k ∈ TauCeti.stateSpace (QuasiLocalSpinAlgebra L S))
    (hω : ω ∈ TauCeti.stateSpace (QuasiLocalSpinAlgebra L S)) :
    Tendsto ω_seq atTop (𝓝 ω) ↔
      ∀ (N : ℕ) (x : Matrix (Λ N → S) (Λ N → S) ℂ),
        Tendsto (fun k ↦ ω_seq k (embedLocalSpin (Λ N) x))
          atTop (𝓝 (ω (embedLocalSpin (Λ N) x))) := by
  refine ⟨fun h N x ↦ ((WeakDual.continuous_eval continuous_id _).tendsto ω).comp h, fun hloc ↦ ?_⟩
  refine WeakDual.tendsto_iff_forall_eval_tendsto.mpr fun z ↦ ?_
  rw [Metric.tendsto_atTop]; intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨w, hzw, hw_mem⟩ := Metric.dense_iff.mp
    (dense_iUnion_range_embedLocalSpin_of_exhausting (S := S) hcov hmono) z (ε / 3) hε3
  rcases Set.mem_iUnion.mp hw_mem with ⟨N, x, rfl⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hzw
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hloc N x) (ε / 3) hε3
  refine ⟨K, fun k hk ↦ ?_⟩
  have h1 : dist (ω_seq k z) (ω_seq k (embedLocalSpin (Λ N) x)) ≤
      ‖z - embedLocalSpin (Λ N) x‖ := by
    rw [dist_eq_norm, ← map_sub (ω_seq k)]
    exact TauCeti.norm_apply_le_of_mem_stateSpace (hseq k) _
  have h2 : dist (ω (embedLocalSpin (Λ N) x)) (ω z) ≤ ‖z - embedLocalSpin (Λ N) x‖ := by
    rw [dist_eq_norm, ← map_sub ω, norm_sub_rev]
    exact TauCeti.norm_apply_le_of_mem_stateSpace hω _
  have h3 := hK k hk
  have htri1 := dist_triangle (ω_seq k z) (ω_seq k (embedLocalSpin (Λ N) x)) (ω z)
  have htri2 :=
    dist_triangle (ω_seq k (embedLocalSpin (Λ N) x)) (ω (embedLocalSpin (Λ N) x)) (ω z)
  linarith

end ProjectiveAndWeakStar

/-! ### Section 7: Lifted Finite-Volume Gibbs States and the KMS Condition -/

section GibbsKMS

variable {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S] [Nonempty S]

/-- Local state family on each finite region `Γ` obtained by extending the finite-volume Gibbs
state of `(Φ, Λ, β)` to `Λ ∪ Γ` and pulling back along `Γ ⊆ Λ ∪ Γ`. -/
private def gibbsLocalFamily (Φ : Interaction ℂ L S) (Λ : Finset L) (β : ℝ) (Γ : Finset L) :
    Matrix (Γ → S) (Γ → S) ℂ →P[ℂ] ℂ :=
  .mk₀ ((Φ.gibbsExtension β (Finset.subset_union_left (s₁ := Λ) (s₂ := Γ)) :
        Matrix ((Λ ∪ Γ : Finset L) → S) _ ℂ →L[ℂ] ℂ).comp
      (LinearMap.toContinuousLinearMap
        (inclusion (R := ℂ) (S := S)
          (Finset.subset_union_right : Γ ⊆ Λ ∪ Γ)).toLinearMap))
    fun x hx ↦ by
      obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      refine (Φ.gibbsExtension β _).map_nonneg ?_
      change 0 ≤ inclusion _ (star y * y); rw [map_mul, map_star]
      exact star_mul_self_nonneg _

private lemma gibbsLocalFamily_one (Φ : Interaction ℂ L S) (Λ : Finset L) (β : ℝ)
    (Γ : Finset L) : gibbsLocalFamily Φ Λ β Γ 1 = 1 := by
  change Φ.gibbsExtension β Finset.subset_union_left (inclusion Finset.subset_union_right 1) = 1
  rw [map_one, Φ.gibbsExtension_one]

private lemma gibbsLocalFamily_compat (Φ : Interaction ℂ L S) (Λ : Finset L) (β : ℝ)
    {Γ Γ' : Finset L} (h : Γ ⊆ Γ') (x : Matrix (Γ → S) (Γ → S) ℂ) :
    gibbsLocalFamily Φ Λ β Γ' (inclusion h x) = gibbsLocalFamily Φ Λ β Γ x := by
  change Φ.gibbsExtension β Finset.subset_union_left
      (inclusion Finset.subset_union_right (inclusion h x)) =
    Φ.gibbsExtension β Finset.subset_union_left (inclusion Finset.subset_union_right x)
  have hsub : Λ ∪ Γ ⊆ Λ ∪ Γ' := Finset.union_subset_union_right h
  rw [inclusion_inclusion,
    ← inclusion_inclusion (Finset.subset_union_right (s₁ := Λ) (s₂ := Γ)) hsub]
  exact Φ.gibbsExtension_inclusion_of_subset β Finset.subset_union_left hsub _

/-- The finite-volume Gibbs state of an interaction `Φ` on a finite region `Λ` at inverse
temperature `β`, canonically lifted to a state on `QuasiLocalSpinAlgebra L S` by taking the
normalized trace outside `Λ`. -/
def gibbsQuasiLocalState (Φ : Interaction ℂ L S) (Λ : Finset L) (β : ℝ) :
    QuasiLocalSpinAlgebra L S →P[ℂ] ℂ :=
  extendLocalState (gibbsLocalFamily Φ Λ β) (gibbsLocalFamily_one Φ Λ β)
    (gibbsLocalFamily_compat Φ Λ β)

/-- On any finite region `Λ' ⊇ Λ`, the lifted finite-volume Gibbs state agrees with
`TauCeti.QuantumSpin.Interaction.gibbsExtension`. -/
theorem gibbsQuasiLocalState_embedLocalSpin_of_subset
    (Φ : Interaction ℂ L S) {Λ Λ' : Finset L} (β : ℝ) (h : Λ ⊆ Λ')
    (x : Matrix (Λ' → S) (Λ' → S) ℂ) :
    gibbsQuasiLocalState Φ Λ β (embedLocalSpin Λ' x) = Φ.gibbsExtension β h x := by
  rw [gibbsQuasiLocalState, extendLocalState_embedLocalSpin]
  exact Φ.gibbsExtension_inclusion_of_subset β h Finset.subset_union_right x

/-- On the region `Λ` itself, the lifted finite-volume Gibbs state agrees with the finite-volume
matrix Gibbs state of `Φ.localHamiltonian Λ`. -/
theorem gibbsQuasiLocalState_embedLocalSpin (Φ : Interaction ℂ L S) (Λ : Finset L) (β : ℝ)
    (x : Matrix (Λ → S) (Λ → S) ℂ) :
    gibbsQuasiLocalState Φ Λ β (embedLocalSpin Λ x) =
      Matrix.gibbsState (Φ.localHamiltonian Λ) (Φ.isHermitian_localHamiltonian Λ) β x := by
  rw [gibbsQuasiLocalState_embedLocalSpin_of_subset Φ β (Finset.Subset.refl Λ) x,
    Φ.gibbsExtension_self]

/-- On any subregion `Γ ⊆ Λ`, the lifted finite-volume Gibbs state evaluates the matrix Gibbs
state of `Φ.localHamiltonian Λ` on the included observable. -/
theorem gibbsQuasiLocalState_embedLocalSpin_of_supset
    (Φ : Interaction ℂ L S) {Γ Λ : Finset L} (β : ℝ) (h : Γ ⊆ Λ)
    (x : Matrix (Γ → S) (Γ → S) ℂ) :
    gibbsQuasiLocalState Φ Λ β (embedLocalSpin Γ x) =
      Matrix.gibbsState (Φ.localHamiltonian Λ) (Φ.isHermitian_localHamiltonian Λ) β
        (inclusion h x) := by
  rw [← embedLocalSpin_inclusion h x, gibbsQuasiLocalState_embedLocalSpin]

/-- The lifted finite-volume Gibbs state is normalized (`ω 1 = 1`). -/
@[simp]
theorem gibbsQuasiLocalState_one (Φ : Interaction ℂ L S) (Λ : Finset L) (β : ℝ) :
    gibbsQuasiLocalState Φ Λ β 1 = 1 :=
  extendLocalState_one _ _ _

/-- The lifted finite-volume Gibbs state has operator norm `1`. -/
theorem norm_gibbsQuasiLocalState (Φ : Interaction ℂ L S) (Λ : Finset L) (β : ℝ) :
    ‖(gibbsQuasiLocalState Φ Λ β : QuasiLocalSpinAlgebra L S →L[ℂ] ℂ)‖ = 1 :=
  norm_extendLocalState _ _ _

/-- The inner one-parameter $*$-automorphism group on `QuasiLocalSpinAlgebra L S` generated by the
embedded local Hamiltonian `embedLocalSpin Λ (Φ.localHamiltonian Λ)`. -/
@[expose]
def localSpinInnerAction (Φ : Interaction ℂ L S) (Λ : Finset L) :
    TauCeti.CStarAction (Multiplicative ℝ) (QuasiLocalSpinAlgebra L S) :=
  selfAdjoint.cstarAction
    ⟨embedLocalSpin Λ (Φ.localHamiltonian Λ),
      (Φ.isHermitian_localHamiltonian Λ).isSelfAdjoint.map (embedLocalSpin Λ)⟩

/-- Definitional unfolding of `CStarAlgebra.localSpinInnerAction`. -/
lemma localSpinInnerAction_def (Φ : Interaction ℂ L S) (Λ : Finset L) :
    localSpinInnerAction Φ Λ = selfAdjoint.cstarAction
      ⟨embedLocalSpin Λ (Φ.localHamiltonian Λ),
        (Φ.isHermitian_localHamiltonian Λ).isSelfAdjoint.map (embedLocalSpin Λ)⟩ :=
  rfl

/-- On any finite region `Λ' ⊇ Λ`, the inner local Hamiltonian dynamics restricts to the inner
dynamics generated by the included Hamiltonian `H_Φ(Λ) ⊗ 1`. -/
theorem localSpinInnerAction_embedLocalSpin (Φ : Interaction ℂ L S) {Λ Λ' : Finset L}
    (h : Λ ⊆ Λ') (t : Multiplicative ℝ) (x : Matrix (Λ' → S) (Λ' → S) ℂ) :
    localSpinInnerAction Φ Λ t (embedLocalSpin Λ' x) =
      embedLocalSpin Λ' (selfAdjoint.cstarAction
        ⟨inclusion h (Φ.localHamiltonian Λ),
          (Φ.isHermitian_inclusion_localHamiltonian h).isSelfAdjoint⟩ t x) := by
  simp only [localSpinInnerAction_def, selfAdjoint.cstarAction_apply]
  rw [← embedLocalSpin_inclusion h (Φ.localHamiltonian Λ),
    ← map_smul (embedLocalSpin Λ'), ← map_smul (embedLocalSpin Λ'),
    exp_embedLocalSpin, exp_embedLocalSpin, ← map_mul, ← map_mul]

/-- On the region `Λ` itself, the inner local Hamiltonian dynamics agrees with
`TauCeti.QuantumSpin.Interaction.localDynamics`. -/
theorem localSpinInnerAction_embedLocalSpin_self (Φ : Interaction ℂ L S)
    (Λ : Finset L) (t : Multiplicative ℝ) (x : Matrix (Λ → S) (Λ → S) ℂ) :
    localSpinInnerAction Φ Λ t (embedLocalSpin Λ x) =
      embedLocalSpin Λ (Φ.localDynamics Λ t x) := by
  have h := localSpinInnerAction_embedLocalSpin Φ (Finset.Subset.refl Λ) t x
  simpa [Interaction.localDynamics_def] using h

/-- Complex-time analytic extension of `localSpinInnerAction` on any finite region `Λ' ⊇ Λ`. -/
theorem entireExtension_localSpinInnerAction_embedLocalSpin (Φ : Interaction ℂ L S)
    {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (x : Matrix (Λ' → S) (Λ' → S) ℂ) (z : ℂ) :
    (localSpinInnerAction Φ Λ).entireExtension (embedLocalSpin Λ' x) z =
      embedLocalSpin Λ' ((selfAdjoint.cstarAction
        ⟨inclusion h (Φ.localHamiltonian Λ),
          (Φ.isHermitian_inclusion_localHamiltonian h).isSelfAdjoint⟩).entireExtension x z) := by
  simp only [localSpinInnerAction_def, selfAdjoint.entireExtension_cstarAction]
  rw [← embedLocalSpin_inclusion h (Φ.localHamiltonian Λ),
    ← map_smul (embedLocalSpin Λ'), ← map_smul (embedLocalSpin Λ'),
    exp_embedLocalSpin, exp_embedLocalSpin, ← map_mul, ← map_mul]

/-- **KMS property of the lifted finite-volume Gibbs state.** For any interaction `Φ`, finite
region `Λ`, and inverse temperature `β ∈ ℝ`, `gibbsQuasiLocalState Φ Λ β` is a `β`-KMS
state for the inner local Hamiltonian dynamics `localSpinInnerAction Φ Λ` on
`QuasiLocalSpinAlgebra L S`. -/
theorem isKMSState_gibbsQuasiLocalState (Φ : Interaction ℂ L S) (Λ : Finset L) (β : ℝ) :
    (localSpinInnerAction Φ Λ).IsKMSState β (gibbsQuasiLocalState Φ Λ β) := by
  let s : Set (QuasiLocalSpinAlgebra L S) :=
    ⋃ Λ' : {Λ' : Finset L // Λ ⊆ Λ'}, Set.range (embedLocalSpin (L := L) (S := S) Λ'.val)
  have hs : Dense s := dense_iUnion_range_embedLocalSpin_of_subset Λ
  have hinv : IsInvariant (fun t a ↦ localSpinInnerAction Φ Λ t a) s := by
    rintro t _ ⟨_, ⟨⟨Λ', hΛ'⟩, rfl⟩, x, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨Λ', hΛ'⟩,
      selfAdjoint.cstarAction ⟨inclusion hΛ' (Φ.localHamiltonian Λ),
        (Φ.isHermitian_inclusion_localHamiltonian hΛ').isSelfAdjoint⟩ t x,
      (localSpinInnerAction_embedLocalSpin Φ hΛ' t x).symm⟩
  have hentire : ∀ b ∈ s, (localSpinInnerAction Φ Λ).IsEntireAnalytic b := fun b _ ↦
    selfAdjoint.isEntireAnalytic_cstarAction _ b
  rw [TauCeti.CStarAction.isKMSState_iff_of_dense hs hinv hentire]
  refine ⟨norm_gibbsQuasiLocalState Φ Λ β, ?_⟩
  rintro _ ⟨_, ⟨⟨Λ₁, h₁⟩, rfl⟩, x₁, rfl⟩
  rintro _ ⟨_, ⟨⟨Λ₂, h₂⟩, rfl⟩, x₂, rfl⟩
  let Λ' : Finset L := Λ₁ ∪ Λ₂
  have hΛ' : Λ ⊆ Λ' := h₁.trans Finset.subset_union_left
  let x : Matrix (Λ' → S) (Λ' → S) ℂ := inclusion Finset.subset_union_left x₁
  let y : Matrix (Λ' → S) (Λ' → S) ℂ := inclusion Finset.subset_union_right x₂
  have hx : embedLocalSpin Λ₁ x₁ = embedLocalSpin Λ' x :=
    (embedLocalSpin_inclusion Finset.subset_union_left x₁).symm
  have hy : embedLocalSpin Λ₂ x₂ = embedLocalSpin Λ' y :=
    (embedLocalSpin_inclusion Finset.subset_union_right x₂).symm
  rw [hx, hy, entireExtension_localSpinInnerAction_embedLocalSpin Φ hΛ' y (β * I),
    ← map_mul, ← map_mul, gibbsQuasiLocalState_embedLocalSpin_of_subset Φ β hΛ',
    gibbsQuasiLocalState_embedLocalSpin_of_subset Φ β hΛ']
  have hkms := (Φ.isKMSState_iff_eq_gibbsExtension β hΛ').mpr rfl
  exact hkms.apply_mul_entireExtension_mul_I x (selfAdjoint.isEntireAnalytic_cstarAction _ y)

end GibbsKMS

/-! ### Section 8: Concrete Spin-1/2 Chain Witnesses -/

section ConcreteWitness

private def pauliXAt (n : ℕ) :
    Matrix (({n} : Finset ℕ) → Fin 2) (({n} : Finset ℕ) → Fin 2) ℂ :=
  Matrix.of fun σ τ ↦
    if σ ⟨n, Finset.mem_singleton_self n⟩ ≠
      τ ⟨n, Finset.mem_singleton_self n⟩ then 1 else 0

private def pauliZAt (n : ℕ) :
    Matrix (({n} : Finset ℕ) → Fin 2) (({n} : Finset ℕ) → Fin 2) ℂ :=
  Matrix.of fun σ τ ↦
    if σ = τ then (if σ ⟨n, Finset.mem_singleton_self n⟩ = 0 then 1 else -1) else 0

private lemma isHermitian_pauliZAt (n : ℕ) : (pauliZAt n).IsHermitian := by
  ext σ τ; simp only [Matrix.conjTranspose_apply, pauliZAt, Matrix.of_apply]
  by_cases h : σ = τ
  · subst h; split_ifs <;> simp
  · have h' : τ ≠ σ := Ne.symm h; simp [h, h']

/-- The quasi-local $C^*$-algebra of the one-dimensional spin-1/2 chain on `ℕ` is nontrivial. -/
theorem nontrivial_quasiLocalSpinAlgebra_nat_finTwo :
    Nontrivial (QuasiLocalSpinAlgebra ℕ (Fin 2)) :=
  inferInstance

/-- Non-degeneracy witness on the spin-1/2 chain: `QuasiLocalSpinAlgebra ℕ (Fin 2)` contains
non-commuting observables localized at site `{0}` as well as commuting nontrivial observables
localized at disjoint sites `{0}` and `{1}`. -/
theorem exists_noncommuting_quasiLocalSpinAlgebra_nat_finTwo :
    ∃ a b c : QuasiLocalSpinAlgebra ℕ (Fin 2),
      a * b ≠ b * a ∧ Commute a c ∧ a ≠ 0 ∧ c ≠ 0 := by
  refine ⟨embedLocalSpin {0} (pauliXAt 0), embedLocalSpin {0} (pauliZAt 0),
    embedLocalSpin {1} (pauliZAt 1), ?_, ?_, ?_, ?_⟩
  · intro hcomm; rw [← map_mul, ← map_mul] at hcomm
    have hmat := injective_embedLocalSpin (L := ℕ) (S := Fin 2) {0} hcomm
    let σ₀ : ({0} : Finset ℕ) → Fin 2 := fun _ ↦ 0
    let σ₁ : ({0} : Finset ℕ) → Fin 2 := fun _ ↦ 1
    have hent := congrFun (congrFun hmat σ₀) σ₁
    have hsum1 : (pauliXAt 0 * pauliZAt 0) σ₀ σ₁ = -1 := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single σ₁]
      · simp [pauliXAt, pauliZAt, σ₀, σ₁]
      · intro τ hτ; simp [pauliZAt, hτ]
    have hsum2 : (pauliZAt 0 * pauliXAt 0) σ₀ σ₁ = 1 := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single σ₀]
      · simp [pauliXAt, pauliZAt, σ₀, σ₁]
      · intro τ hτ; simp [pauliZAt, hτ.symm]
    rw [hsum1, hsum2] at hent; norm_num at hent
  · exact commute_embedLocalSpin (by simp) (pauliXAt 0) (pauliZAt 1)
  · intro h0; rw [← map_zero (embedLocalSpin (L := ℕ) (S := Fin 2) {0})] at h0
    have hmat := injective_embedLocalSpin (L := ℕ) (S := Fin 2) {0} h0
    simpa [pauliXAt] using congrFun (congrFun hmat (fun _ ↦ 0)) (fun _ ↦ 1)
  · intro h0; rw [← map_zero (embedLocalSpin (L := ℕ) (S := Fin 2) {1})] at h0
    have hmat := injective_embedLocalSpin (L := ℕ) (S := Fin 2) {1} h0
    simpa [pauliZAt] using congrFun (congrFun hmat (fun _ ↦ 0)) (fun _ ↦ 0)

/-- Concrete non-degenerate Gibbs-KMS witness on the spin-1/2 chain: for every inverse temperature
`β ∈ ℝ`, a single-site Zeeman interaction on `QuasiLocalSpinAlgebra ℕ (Fin 2)` has a `β`-KMS
lifted finite-volume Gibbs state with nonzero local Hamiltonian. -/
theorem exists_isKMSState_quasiLocalSpinAlgebra_nat_finTwo (β : ℝ) :
    ∃ (Φ : Interaction ℂ ℕ (Fin 2)) (ω : QuasiLocalSpinAlgebra ℕ (Fin 2) →P[ℂ] ℂ),
      (localSpinInnerAction Φ {0}).IsKMSState β ω ∧ Φ.localHamiltonian {0} ≠ 0 := by
  let Φ : Interaction ℂ ℕ (Fin 2) :=
    { toFun := fun X ↦ if h : X = {0} then h ▸ pauliZAt 0 else 0
      isHermitian' := fun X ↦ by
        split_ifs with h
        · subst h; exact isHermitian_pauliZAt 0
        · exact Matrix.isHermitian_zero
      apply_empty' := by simp }
  refine ⟨Φ, gibbsQuasiLocalState Φ {0} β, isKMSState_gibbsQuasiLocalState Φ {0} β, ?_⟩
  have hH : Φ.localHamiltonian {0} = pauliZAt 0 := by
    rw [Interaction.localHamiltonian_def]
    have hpow : ({0} : Finset ℕ).powerset = {∅, {0}} := by decide
    rw [Finset.sum_eq_single ⟨{0}, by simp⟩]
    · simp [Φ]
    · intro ⟨X, hX⟩ _ hne
      rcases Finset.mem_insert.mp (hpow ▸ hX) with rfl | hX0
      · simp [Φ]
      · exact False.elim (hne (Subtype.ext (Finset.mem_singleton.mp hX0)))
    · simp
  intro h0; rw [hH] at h0
  simpa [pauliZAt] using congrFun (congrFun h0 (fun _ ↦ 0)) (fun _ ↦ 0)
end ConcreteWitness
end CStarAlgebra

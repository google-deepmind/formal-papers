module

public import PaperLib.Algebra.Star.UniversalQuotient
public import PaperLib.Analysis.StarAlgebra.CStarSeminorm
public import TauCeti.Analysis.CStarAlgebra.State.Space

import PaperLib.Analysis.CStarAlgebra.PureState
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Maximal $C^*$-Tensor Powers and Symmetric Product States
This module constructs the Guichardet–Takesaki maximal $C^*$-tensor power $D^{\otimes_{\max} \iota}$
(`CStarAlgebra.MaxTensor ι D`, specializing for $\iota = \mathrm{Fin}\, n$ to
`CStarAlgebra.MaxTensorPow D n`) of a unital complex $C^*$-algebra $D$ over an arbitrary index type
$\iota$, establishes its universal property for pairwise commuting families of unital
$*$-homomorphisms, proves isometricity of injective reindexing maps (under the sharp condition
`Nonempty ι ∨ Nontrivial D`) via restricted GNS Hilbert tensor products, constructs currying and
contiguous block reassociation $*$-isomorphisms, constructs the symmetric product states
$\Pi_\sigma^\iota \in K(D^{\otimes_{\max} \iota})$ (`CStarAlgebra.productState`) with weak-*
continuity of $\sigma \mapsto \Pi_\sigma^\iota(x)$ on $K(D)$, and proves preservation of norm
separability for countable index types.

## Main declarations
* `CStarAlgebra.AlgMaxTensorRel`, `CStarAlgebra.AlgMaxTensor`, `CStarAlgebra.algCopy`,
  `CStarAlgebra.algLift`, `CStarAlgebra.instIsCStarBoundedAlgMaxTensor`: universal $\iota$-indexed
  commuting unital $*$-algebra and uniform $C^*$-seminorm boundedness.
* `CStarAlgebra.MaxTensor`, `CStarAlgebra.MaxTensorPow`, `CStarAlgebra.includeCopy`,
  `CStarAlgebra.commute_includeCopy`, `CStarAlgebra.liftMaxTensor`,
  `CStarAlgebra.liftMaxTensorEquiv`, `CStarAlgebra.prodIncludeCopy`,
  `CStarAlgebra.dense_adjoin_includeCopy`, `CStarAlgebra.span_prodIncludeCopy_eq_adjoin`,
  `CStarAlgebra.dense_span_prodIncludeCopy`: maximal $C^*$-tensor power, universal property,
  elementary finite-support products, and algebraic norm density.
* `CStarAlgebra.reindexHom`, `CStarAlgebra.reindexEquiv`, `CStarAlgebra.permAut`,
  `CStarAlgebra.castLeHom`, `CStarAlgebra.curryEquiv`, `CStarAlgebra.blockEquiv`,
  `CStarAlgebra.norm_reindexHom`, `CStarAlgebra.isometry_reindexHom`,
  `CStarAlgebra.norm_includeCopy`: functorial reindexing, isometricity of injections, symmetric
  group actions, and block reassociation.
* `CStarAlgebra.productState`, `CStarAlgebra.productStatePow`,
  `CStarAlgebra.productState_mem_stateSpace`, `CStarAlgebra.productState_prod_includeCopy`,
  `CStarAlgebra.productState_includeCopy`, `CStarAlgebra.productState_reindexHom`,
  `CStarAlgebra.productState_reindexEquiv`, `CStarAlgebra.productState_permAut`,
  `CStarAlgebra.continuous_productState_eval`, `CStarAlgebra.productStateEvalContinuousMap`,
  `CStarAlgebra.instSeparableSpaceMaxTensor`: symmetric product states, weak-* continuity on the
  state space, and separability preservation.

## References

* Laurens T. Ligthart, David Gross, *The inflation hierarchy and the polarization hierarchy are
  complete for the quantum bilocal scenario*, arXiv:2212.11299 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section
noncomputable section
open Set Filter WeakDual TopologicalSpace
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace lp Topology

universe u v w

namespace CStarAlgebra

/-! ### 1. Universal Indexed Commuting $*$-Algebra `AlgMaxTensor` and $C^*$-Boundedness -/

section AlgMaxTensor
/-- Defining relations on `TauCeti.StarPolynomial ℂ (ι × D)` presenting the universal
$\iota$-indexed commuting unital $*$-algebra of `D`: unital $\mathbb{C}$-linear $*$-algebra
homomorphism laws on each copy `i : ι` together with inter-site commutation for `i ≠ j`. -/
inductive AlgMaxTensorRel (ι : Type v) (D : Type u) [Ring D] [StarRing D] [Algebra ℂ D] :
    TauCeti.StarPolynomial ℂ (ι × D) → TauCeti.StarPolynomial ℂ (ι × D) → Prop
  | /-- Each copy preserves `1`. -/
    map_one (i : ι) : AlgMaxTensorRel ι D (TauCeti.StarPolynomial.X (i, (1 : D))) 1
  | /-- Each copy preserves addition. -/
    map_add (i : ι) (a b : D) : AlgMaxTensorRel ι D (TauCeti.StarPolynomial.X (i, a + b))
      (TauCeti.StarPolynomial.X (i, a) + TauCeti.StarPolynomial.X (i, b))
  | /-- Each copy preserves $\mathbb{C}$-scalar multiplication. -/
    map_smul (i : ι) (c : ℂ) (a : D) : AlgMaxTensorRel ι D
      (TauCeti.StarPolynomial.X (i, c • a)) (c • TauCeti.StarPolynomial.X (i, a))
  | /-- Each copy preserves multiplication. -/
    map_mul (i : ι) (a b : D) : AlgMaxTensorRel ι D (TauCeti.StarPolynomial.X (i, a * b))
      (TauCeti.StarPolynomial.X (i, a) * TauCeti.StarPolynomial.X (i, b))
  | /-- Each copy preserves `star`. -/
    map_star (i : ι) (a : D) : AlgMaxTensorRel ι D
      (TauCeti.StarPolynomial.X (i, star a)) (star (TauCeti.StarPolynomial.X (i, a)))
  | /-- Elements in distinct copies `i ≠ j` commute. -/
    comm {i j : ι} (hij : i ≠ j) (a b : D) : AlgMaxTensorRel ι D
      (TauCeti.StarPolynomial.X (i, a) * TauCeti.StarPolynomial.X (j, b))
      (TauCeti.StarPolynomial.X (j, b) * TauCeti.StarPolynomial.X (i, a))
/-- The universal $\iota$-indexed commuting unital complex $*$-algebra
$\mathcal{A}_{\max}(\iota, D)$ generated by pairwise commuting copies of `D`. -/
abbrev AlgMaxTensor (ι : Type v) (D : Type u) [Ring D] [StarRing D] [Algebra ℂ D] :
    Type (max u v) :=
  UniversalStarQuot ℂ (ι × D) (AlgMaxTensorRel ι D)
section AlgAPI
variable {ι : Type v} {D : Type u} [Ring D] [StarRing D] [Algebra ℂ D]
/-- The `i`-th canonical algebraic copy inclusion $\iota_i^{\mathrm{alg}} : D \to
\mathcal{A}_{\max}(\iota, D)$. -/
def algCopy (i : ι) : D →⋆ₐ[ℂ] AlgMaxTensor ι D where
  toFun a := UniversalStarQuot.gen (AlgMaxTensorRel ι D) (i, a)
  map_one' := by simpa using UniversalStarQuot.mk_rel (AlgMaxTensorRel.map_one (D := D) i)
  map_mul' a b := by simpa [map_mul] using UniversalStarQuot.mk_rel (AlgMaxTensorRel.map_mul i a b)
  map_zero' := by
    simpa [map_smul] using UniversalStarQuot.mk_rel (AlgMaxTensorRel.map_smul i (0 : ℂ) (0 : D))
  map_add' a b := by simpa [map_add] using UniversalStarQuot.mk_rel (AlgMaxTensorRel.map_add i a b)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have h1 : UniversalStarQuot.gen (AlgMaxTensorRel ι D) (i, c • (1 : D)) =
        c • UniversalStarQuot.gen (AlgMaxTensorRel ι D) (i, (1 : D)) := by
      simpa [map_smul] using UniversalStarQuot.mk_rel (AlgMaxTensorRel.map_smul i c (1 : D))
    have h2 : UniversalStarQuot.gen (AlgMaxTensorRel ι D) (i, (1 : D)) = 1 := by
      simpa using UniversalStarQuot.mk_rel (AlgMaxTensorRel.map_one (D := D) i)
    exact h1.trans (congrArg (c • ·) h2)
  map_star' a := by simpa [map_star] using UniversalStarQuot.mk_rel (AlgMaxTensorRel.map_star i a)
/-- Definitional formula for `algCopy`. -/
theorem algCopy_def (i : ι) (a : D) :
    algCopy i a = UniversalStarQuot.gen (AlgMaxTensorRel ι D) (i, a) := rfl
/-- Distinct algebraic copy inclusions into `AlgMaxTensor ι D` commute pairwise. -/
theorem commute_algCopy {i j : ι} (hij : i ≠ j) (a b : D) :
    Commute (algCopy i a) (algCopy j b) := by
  rw [Commute, SemiconjBy, algCopy_def, algCopy_def]
  simpa [map_mul] using UniversalStarQuot.mk_rel (AlgMaxTensorRel.comm hij a b)
/-- Universal lifting of a pairwise commuting family of unital $*$-homomorphisms out of
`AlgMaxTensor ι D`. -/
def algLift {E : Type w} [Ring E] [StarRing E] [Algebra ℂ E] [StarModule ℂ E]
    (f : ι → (D →⋆ₐ[ℂ] E)) (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) :
    AlgMaxTensor ι D →⋆ₐ[ℂ] E :=
  UniversalStarQuot.liftEquiv ⟨fun p : ι × D ↦ f p.1 p.2, fun _ _ hrel ↦ by
    cases hrel with
    | map_one i => simp
    | map_add i a b => simp [map_add]
    | map_smul i c a => simp [map_smul]
    | map_mul i a b => simp [map_mul]
    | map_star i a => simp [map_star]
    | comm hij a b => simpa using (hf _ _ hij a b).eq⟩
@[simp, grind =] theorem algLift_algCopy {E : Type w} [Ring E] [StarRing E] [Algebra ℂ E]
    [StarModule ℂ E] (f : ι → (D →⋆ₐ[ℂ] E)) (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (i : ι) (a : D) : algLift f hf (algCopy i a) = f i a :=
  UniversalStarQuot.liftEquiv_gen _ (i, a)
/-- Unital $*$-homomorphisms out of `AlgMaxTensor ι D` are determined by their compositions with
every `algCopy i`. -/
@[ext] theorem algMaxTensor_hom_ext {E : Type w} [Ring E] [StarRing E] [Algebra ℂ E]
    {φ ψ : AlgMaxTensor ι D →⋆ₐ[ℂ] E} (h : ∀ (i : ι) (a : D), φ (algCopy i a) = ψ (algCopy i a)) :
    φ = ψ :=
  UniversalStarQuot.hom_ext fun ⟨i, a⟩ ↦ h i a
/-- The union of the ranges of `algCopy i` generates `AlgMaxTensor ι D` as a unital $*$-algebra. -/
theorem adjoin_iUnion_range_algCopy :
    StarAlgebra.adjoin ℂ (⋃ i : ι, Set.range (algCopy (D := D) i)) = ⊤ := by
  have heq : (⋃ i : ι, Set.range (algCopy (D := D) i)) =
      Set.range (UniversalStarQuot.gen (AlgMaxTensorRel ι D)) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_range, algCopy_def]
    exact ⟨fun ⟨i, a, h⟩ ↦ ⟨(i, a), h⟩, fun ⟨⟨i, a⟩, h⟩ ↦ ⟨i, a, h⟩⟩
  rw [heq]; exact UniversalStarQuot.adjoin_range_gen (AlgMaxTensorRel ι D)
end AlgAPI
section CStarBounded
/-- Every $C^*$-seminorm `p` on `AlgMaxTensor ι D` satisfies `p (algCopy i d) ≤ ‖d‖`. -/
theorem cstarSeminorm_algCopy_le {ι : Type v} {D : Type u} [CStarAlgebra D]
    (p : CStarSeminorm (AlgMaxTensor ι D)) (i : ι) (d : D) : p (algCopy i d) ≤ ‖d‖ := by
  rw [← p.norm_toCompletionAlgHom]
  exact StarAlgebra.norm_starHom_le_norm (p.toCompletionAlgHom.comp (algCopy i)) d
/-- **Uniform $C^*$-seminorm boundedness**: `AlgMaxTensor ι D` is $C^*$-bounded for every unital
complex $C^*$-algebra `D` and index type `ι`. -/
instance instIsCStarBoundedAlgMaxTensor (ι : Type v) (D : Type u) [CStarAlgebra D] :
    StarAlgebra.IsCStarBounded (AlgMaxTensor ι D) where
  bddAbove_range x := by
    obtain ⟨q, rfl⟩ := UniversalStarQuot.mk_surjective (AlgMaxTensorRel ι D) x
    suffices ∃ C : ℝ, ∀ p : CStarSeminorm (AlgMaxTensor ι D),
        p (UniversalStarQuot.mk (AlgMaxTensorRel ι D) q) ≤ C from
      let ⟨C, hC⟩ := this; ⟨C, by rintro _ ⟨p, rfl⟩; exact hC p⟩
    induction q using TauCeti.StarPolynomial.induction with
    | algebraMap r =>
      refine ⟨‖r‖, fun p ↦ ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, p.map_smul_eq_mul]
      exact mul_le_of_le_one_right (norm_nonneg r) p.map_one_le_one
    | X ia =>
      refine ⟨‖ia.2‖, fun p ↦ ?_⟩
      rcases ia with ⟨i, d⟩
      rw [UniversalStarQuot.mk_X, ← algCopy_def]
      exact cstarSeminorm_algCopy_le p i d
    | star_X ia =>
      refine ⟨‖ia.2‖, fun p ↦ ?_⟩
      rcases ia with ⟨i, d⟩
      rw [map_star, p.map_star, UniversalStarQuot.mk_X, ← algCopy_def]
      exact cstarSeminorm_algCopy_le p i d
    | mul q₁ q₂ ih₁ ih₂ =>
      obtain ⟨C₁, h₁⟩ := ih₁; obtain ⟨C₂, h₂⟩ := ih₂
      refine ⟨max C₁ 0 * max C₂ 0, fun p ↦ ?_⟩
      rw [map_mul]
      exact (p.map_mul_le_mul _ _).trans
        (mul_le_mul ((h₁ p).trans (le_max_left _ _)) ((h₂ p).trans (le_max_left _ _))
          (p.apply_nonneg _) (le_max_right _ _))
    | add q₁ q₂ ih₁ ih₂ =>
      obtain ⟨C₁, h₁⟩ := ih₁; obtain ⟨C₂, h₂⟩ := ih₂
      refine ⟨C₁ + C₂, fun p ↦ ?_⟩
      rw [map_add]; exact (p.map_add_le_add _ _).trans (add_le_add (h₁ p) (h₂ p))
end CStarBounded
end AlgMaxTensor

/-! ### 2. Maximal $C^*$-Tensor Power `MaxTensor`, Universal Property, and Density -/
section MaxTensorDef
/-- The **Guichardet–Takesaki maximal $C^*$-tensor power** $D^{\otimes_{\max} \iota}$ of a unital
complex $C^*$-algebra `D` indexed by `ι`, constructed as the universal enveloping $C^*$-algebra of
`AlgMaxTensor ι D`. -/
def MaxTensor (ι : Type v) (D : Type u) [CStarAlgebra D] : Type (max u v) :=
  StarAlgebra.EnvelopingCStarAlgebra (AlgMaxTensor ι D)
/-- The $n$-fold maximal $C^*$-tensor power $D^{\otimes_{\max} n}$ (`ι = Fin n`) residing in the
same universe as `D`. -/
abbrev MaxTensorPow (D : Type u) [CStarAlgebra D] (n : ℕ) : Type u := MaxTensor (Fin n) D
/-- Unital complex $C^*$-algebra structure on `MaxTensor ι D`. -/
instance instCStarAlgebraMaxTensor (ι : Type v) (D : Type u) [CStarAlgebra D] :
    CStarAlgebra (MaxTensor ι D) :=
  inferInstanceAs (CStarAlgebra (StarAlgebra.EnvelopingCStarAlgebra (AlgMaxTensor ι D)))
/-- Canonical spectral `PartialOrder` on `MaxTensor ι D`. -/
instance instPartialOrderMaxTensor (ι : Type v) (D : Type u) [CStarAlgebra D] :
    PartialOrder (MaxTensor ι D) := CStarAlgebra.spectralOrder (MaxTensor ι D)
/-- Canonical `StarOrderedRing` structure on `MaxTensor ι D`. -/
instance instStarOrderedRingMaxTensor (ι : Type v) (D : Type u) [CStarAlgebra D] :
    StarOrderedRing (MaxTensor ι D) := CStarAlgebra.spectralOrderedRing (MaxTensor ι D)
end MaxTensorDef
section UniversalAndDensity
variable {ι : Type v} {D : Type u} [CStarAlgebra D]
/-- Canonical dense unital $*$-homomorphism from `AlgMaxTensor ι D` into `MaxTensor ι D`. -/
def toMaxTensor : AlgMaxTensor ι D →⋆ₐ[ℂ] MaxTensor ι D :=
  StarAlgebra.toEnveloping (AlgMaxTensor ι D)
/-- Definitional formula for `toMaxTensor`. -/
theorem toMaxTensor_def :
    toMaxTensor (ι := ι) (D := D) = StarAlgebra.toEnveloping (AlgMaxTensor ι D) := rfl
/-- `toMaxTensor` has norm-dense range in `MaxTensor ι D`. -/
theorem denseRange_toMaxTensor : DenseRange (toMaxTensor (ι := ι) (D := D)) :=
  StarAlgebra.denseRange_toEnveloping
/-- The `i`-th canonical unital $*$-homomorphism $\iota_i : D \to D^{\otimes_{\max} \iota}$
embedding `D` as the `i`-th tensor factor. -/
def includeCopy (i : ι) : D →⋆ₐ[ℂ] MaxTensor ι D := toMaxTensor.comp (algCopy i)
/-- Definitional formula for `includeCopy`. -/
theorem includeCopy_def (i : ι) : includeCopy (D := D) i = toMaxTensor.comp (algCopy i) := rfl
@[simp, grind =] theorem toMaxTensor_algCopy (i : ι) (a : D) :
    toMaxTensor (algCopy i a) = includeCopy i a := rfl
/-- Each copy inclusion `includeCopy i` is contractive (`‖includeCopy i a‖ ≤ ‖a‖`). -/
theorem norm_includeCopy_le (i : ι) (a : D) : ‖includeCopy i a‖ ≤ ‖a‖ :=
  StarAlgebra.norm_starHom_le_norm (includeCopy i) a
/-- Distinct tensor-factor inclusions `includeCopy i` and `includeCopy j` (`i ≠ j`) commute. -/
theorem commute_includeCopy {i j : ι} (hij : i ≠ j) (a b : D) :
    Commute (includeCopy i a) (includeCopy j b) :=
  (commute_algCopy hij a b).map toMaxTensor
/-- **Universal property of `MaxTensor ι D`**: any $\iota$-indexed family `f` of pairwise commuting
unital $*$-homomorphisms from `D` into a unital $C^*$-algebra `E` lifts to a unital
$*$-homomorphism `MaxTensor ι D →⋆ₐ[ℂ] E`. -/
def liftMaxTensor {E : Type w} [CStarAlgebra E] (f : ι → (D →⋆ₐ[ℂ] E))
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) : MaxTensor ι D →⋆ₐ[ℂ] E :=
  StarAlgebra.envelopingLiftEquiv.symm (algLift f hf)
/-- Definitional formula for `liftMaxTensor`. -/
theorem liftMaxTensor_def {E : Type w} [CStarAlgebra E] (f : ι → (D →⋆ₐ[ℂ] E))
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) :
    liftMaxTensor f hf = StarAlgebra.envelopingLiftEquiv.symm (algLift f hf) := rfl
@[simp, grind =] theorem liftMaxTensor_toMaxTensor {E : Type w} [CStarAlgebra E]
    (f : ι → (D →⋆ₐ[ℂ] E)) (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (z : AlgMaxTensor ι D) : liftMaxTensor f hf (toMaxTensor z) = algLift f hf z :=
  StarAlgebra.envelopingLiftEquiv_symm_apply (algLift f hf) z
@[simp, grind =] theorem liftMaxTensor_includeCopy {E : Type w} [CStarAlgebra E]
    (f : ι → (D →⋆ₐ[ℂ] E)) (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) (i : ι) (a : D) :
    liftMaxTensor f hf (includeCopy i a) = f i a := by
  rw [includeCopy_def, StarAlgHom.comp_apply, liftMaxTensor_toMaxTensor, algLift_algCopy]
@[simp] theorem liftMaxTensor_comp_includeCopy {E : Type w} [CStarAlgebra E]
    (f : ι → (D →⋆ₐ[ℂ] E)) (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) (i : ι) :
    (liftMaxTensor f hf).comp (includeCopy i) = f i :=
  StarAlgHom.ext (liftMaxTensor_includeCopy f hf i)
/-- Unital $*$-homomorphisms out of `MaxTensor ι D` into any unital $C^*$-algebra are uniquely
determined by their restrictions along `includeCopy i` for all `i : ι`. -/
@[ext] theorem maxTensor_hom_ext {E : Type w} [CStarAlgebra E] {φ ψ : MaxTensor ι D →⋆ₐ[ℂ] E}
    (h : ∀ (i : ι) (a : D), φ (includeCopy i a) = ψ (includeCopy i a)) : φ = ψ :=
  StarAlgebra.enveloping_hom_ext (algMaxTensor_hom_ext fun i a ↦ h i a)
/-- Uniqueness characterization of `liftMaxTensor`. -/
theorem eq_liftMaxTensor_of_comp_eq {E : Type w} [CStarAlgebra E] {f : ι → (D →⋆ₐ[ℂ] E)}
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) {g : MaxTensor ι D →⋆ₐ[ℂ] E}
    (hg : ∀ i : ι, g.comp (includeCopy i) = f i) : g = liftMaxTensor f hf :=
  maxTensor_hom_ext fun i a ↦ (congr($(hg i) a)).trans (liftMaxTensor_includeCopy f hf i a).symm
/-- Lifting the canonical copy inclusions `includeCopy` recovers the identity on `MaxTensor ι D`. -/
theorem liftMaxTensor_includeCopy_eq_id :
    liftMaxTensor (includeCopy (ι := ι) (D := D)) (fun _ _ hij ↦ commute_includeCopy hij) =
      StarAlgHom.id ℂ (MaxTensor ι D) :=
  maxTensor_hom_ext fun i a ↦ liftMaxTensor_includeCopy _ _ i a
/-- **Universal equivalence for `MaxTensor ι D`**: precomposition with `includeCopy` identifies
unital $*$-homomorphisms `MaxTensor ι D →⋆ₐ[ℂ] E` with pairwise commuting $\iota$-indexed families
of unital $*$-homomorphisms `D →⋆ₐ[ℂ] E`. -/
def liftMaxTensorEquiv {E : Type w} [CStarAlgebra E] :
    (MaxTensor ι D →⋆ₐ[ℂ] E) ≃
      {f : ι → (D →⋆ₐ[ℂ] E) // ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)} where
  toFun Φ := ⟨fun i ↦ Φ.comp (includeCopy i), fun _ _ hij a b ↦ (commute_includeCopy hij a b).map Φ⟩
  invFun f := liftMaxTensor f.val f.property
  left_inv _ := (eq_liftMaxTensor_of_comp_eq _ fun _ ↦ rfl).symm
  right_inv f := Subtype.ext (funext (liftMaxTensor_comp_includeCopy f.val f.property))
@[simp, grind =] theorem liftMaxTensorEquiv_apply {E : Type w} [CStarAlgebra E]
    (Φ : MaxTensor ι D →⋆ₐ[ℂ] E) (i : ι) : (liftMaxTensorEquiv Φ).val i = Φ.comp (includeCopy i) :=
  rfl
@[simp, grind =] theorem liftMaxTensorEquiv_symm_apply {E : Type w} [CStarAlgebra E]
    (f : {f : ι → (D →⋆ₐ[ℂ] E) // ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)}) :
    liftMaxTensorEquiv.symm f = liftMaxTensor f.val f.property := rfl
/-- Elementary finite-support product $\prod_{i \in s} \iota_i(a_i)$ in `MaxTensor ι D`, defined
without any commutativity hypothesis on `D` via `Finset.noncommProd`. -/
def prodIncludeCopy (s : Finset ι) (a : ι → D) : MaxTensor ι D :=
  s.noncommProd (fun i ↦ includeCopy i (a i)) fun _ _ _ _ hij ↦ commute_includeCopy hij _ _
/-- Definitional formula for `prodIncludeCopy`. -/
theorem prodIncludeCopy_def (s : Finset ι) (a : ι → D) :
    prodIncludeCopy s a = s.noncommProd (fun i ↦ includeCopy i (a i))
      (fun _ _ _ _ hij ↦ commute_includeCopy hij _ _) := rfl
@[simp, grind =] theorem prodIncludeCopy_empty (a : ι → D) :
    prodIncludeCopy (∅ : Finset ι) a = 1 := rfl
@[simp, grind =] theorem prodIncludeCopy_singleton (i : ι) (a : ι → D) :
    prodIncludeCopy ({i} : Finset ι) a = includeCopy i (a i) := mul_one _
theorem prodIncludeCopy_cons (s : Finset ι) (i : ι) (hi : i ∉ s) (a : ι → D) :
    prodIncludeCopy (s.cons i hi) a = includeCopy i (a i) * prodIncludeCopy s a :=
  Finset.noncommProd_cons s i (fun j ↦ includeCopy j (a j)) hi _
theorem prodIncludeCopy_insert [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s) (a : ι → D) :
    prodIncludeCopy (insert i s) a = includeCopy i (a i) * prodIncludeCopy s a :=
  Finset.noncommProd_insert_of_notMem s i (fun j ↦ includeCopy j (a j)) _ hi
theorem prodIncludeCopy_congr {s₁ s₂ : Finset ι} (hs : s₁ = s₂) {a b : ι → D}
    (hab : ∀ i ∈ s₂, a i = b i) : prodIncludeCopy s₁ a = prodIncludeCopy s₂ b :=
  Finset.noncommProd_congr hs (fun i hi ↦ congrArg (includeCopy i) (hab i hi)) _
@[simp] theorem prodIncludeCopy_one (s : Finset ι) :
    prodIncludeCopy s (fun _ : ι ↦ (1 : D)) = 1 := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s hi ih => rw [prodIncludeCopy_cons, map_one, one_mul, ih]
theorem prodIncludeCopy_union [DecidableEq ι] {s t : Finset ι} (hst : Disjoint s t) (a : ι → D) :
    prodIncludeCopy (s ∪ t) a = prodIncludeCopy s a * prodIncludeCopy t a :=
  Finset.noncommProd_union_of_disjoint hst (fun j ↦ includeCopy j (a j)) _
theorem prodIncludeCopy_mul_distrib (s : Finset ι) (a b : ι → D) :
    prodIncludeCopy s (fun i ↦ a i * b i) = prodIncludeCopy s a * prodIncludeCopy s b := by
  have hfg : (fun i ↦ includeCopy i (a i * b i)) =
      (fun i ↦ includeCopy i (a i)) * (fun i ↦ includeCopy i (b i)) := by ext i; simp [map_mul]
  rw [prodIncludeCopy_def, prodIncludeCopy_def, prodIncludeCopy_def]
  exact (Finset.noncommProd_congr rfl (fun i _ ↦ congrFun hfg i) _).trans
    (Finset.noncommProd_mul_distrib (fun i ↦ includeCopy i (a i)) (fun i ↦ includeCopy i (b i))
      (fun _ _ _ _ hij ↦ commute_includeCopy hij _ _)
      (fun _ _ _ _ hij ↦ commute_includeCopy hij _ _)
      (fun _ _ _ _ hij ↦ commute_includeCopy hij _ _))
@[simp] theorem star_prodIncludeCopy (s : Finset ι) (a : ι → D) :
    star (prodIncludeCopy s a) = prodIncludeCopy s (fun i ↦ star (a i)) := by
  induction s using Finset.cons_induction with
  | empty => rw [prodIncludeCopy_empty, prodIncludeCopy_empty, star_one]
  | cons i s hi ih =>
    rw [prodIncludeCopy_cons, prodIncludeCopy_cons, star_mul, ih, ← map_star, prodIncludeCopy_def]
    exact (Finset.noncommProd_commute s (fun j ↦ includeCopy j (star (a j))) _
      (includeCopy i (star (a i))) fun j hj ↦
        commute_includeCopy (fun hij : i = j ↦ hi (hij ▸ hj)) _ _).symm.eq
theorem map_prodIncludeCopy {E F : Type*} [Monoid E] [FunLike F (MaxTensor ι D) E]
    [MonoidHomClass F (MaxTensor ι D) E] (g : F) (s : Finset ι) (a : ι → D) :
    g (prodIncludeCopy s a) = s.noncommProd (fun i ↦ g (includeCopy i (a i)))
      (fun _ _ _ _ hij ↦ (commute_includeCopy hij _ _).map g) :=
  Finset.map_noncommProd s (fun i ↦ includeCopy i (a i)) _ g
/-- The range of `toMaxTensor` coincides with the unital $*$-subalgebra generated by all copy
inclusions `includeCopy i`. -/
theorem range_toMaxTensor_eq_adjoin :
    (toMaxTensor (ι := ι) (D := D)).range =
      StarAlgebra.adjoin ℂ (⋃ i : ι, Set.range (includeCopy (D := D) i)) := by
  rw [StarAlgHom.range_eq_map_top, ← adjoin_iUnion_range_algCopy, StarAlgHom.map_adjoin]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_iUnion, Set.mem_range]
  exact ⟨fun ⟨y, ⟨i, a, h⟩, hy⟩ ↦ ⟨i, a, hy ▸ h ▸ rfl⟩,
    fun ⟨i, a, h⟩ ↦ ⟨algCopy i a, ⟨i, a, rfl⟩, h⟩⟩
/-- The unital $*$-subalgebra generated by $\bigcup_{i : \iota} \mathrm{ran}(\iota_i)$ is
norm-dense in `MaxTensor ι D`. -/
theorem dense_adjoin_includeCopy :
    Dense (StarAlgebra.adjoin ℂ
      (⋃ i : ι, Set.range (includeCopy (D := D) i)) : Set (MaxTensor ι D)) := by
  rw [← range_toMaxTensor_eq_adjoin]; exact denseRange_toMaxTensor
/-- Every elementary product `prodIncludeCopy s a` belongs to the unital $*$-subalgebra generated by
$\bigcup_{i : \iota} \mathrm{ran}(\iota_i)$. -/
theorem prodIncludeCopy_mem_adjoin (s : Finset ι) (a : ι → D) :
    prodIncludeCopy s a ∈
      StarAlgebra.adjoin ℂ (⋃ i : ι, Set.range (includeCopy (D := D) i)) := by
  induction s using Finset.cons_induction with
  | empty => exact one_mem _
  | cons i s hi ih =>
    rw [prodIncludeCopy_cons]
    exact mul_mem (StarAlgebra.subset_adjoin ℂ _ (Set.mem_iUnion.mpr ⟨i, a i, rfl⟩)) ih
/-- The $\mathbb{C}$-linear span of all elementary finite-support products `prodIncludeCopy s a`
equals the underlying submodule of the unital $*$-subalgebra generated by all `includeCopy i`. -/
theorem span_prodIncludeCopy_eq_adjoin :
    Submodule.span ℂ {x : MaxTensor ι D | ∃ (s : Finset ι) (a : ι → D), x = prodIncludeCopy s a} =
      (StarAlgebra.adjoin ℂ (⋃ i : ι, Set.range (includeCopy (D := D) i))).toSubmodule := by
  classical
  let P : Set (MaxTensor ι D) :=
    {x : MaxTensor ι D | ∃ (s : Finset ι) (a : ι → D), x = prodIncludeCopy s a}
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨s, a, h⟩ ↦ h ▸ prodIncludeCopy_mem_adjoin s a) ?_
  have hpad (s u : Finset ι) (hsu : s ⊆ u) (a : ι → D) :
      prodIncludeCopy u (fun i ↦ if i ∈ s then a i else 1) = prodIncludeCopy s a := by
    rw [(Finset.union_sdiff_of_subset hsu).symm, prodIncludeCopy_union Finset.disjoint_sdiff]
    have h1 : prodIncludeCopy (u \ s) (fun i ↦ if i ∈ s then a i else 1) = 1 :=
      (prodIncludeCopy_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]).trans
        (prodIncludeCopy_one _)
    rw [h1, mul_one]; exact prodIncludeCopy_congr rfl fun i hi ↦ by simp [hi]
  have hmul_P : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P := by
    rintro _ ⟨s, a, rfl⟩ _ ⟨t, b, rfl⟩
    exact ⟨s ∪ t, fun i ↦ (if i ∈ s then a i else 1) * (if i ∈ t then b i else 1), by
      rw [prodIncludeCopy_mul_distrib, hpad s _ Finset.subset_union_left,
        hpad t _ Finset.subset_union_right]⟩
  let spanP : Submodule ℂ (MaxTensor ι D) := Submodule.span ℂ P
  let S : StarSubalgebra ℂ (MaxTensor ι D) :=
    { carrier := (spanP : Set (MaxTensor ι D))
      add_mem' := spanP.add_mem
      zero_mem' := spanP.zero_mem
      one_mem' := Submodule.subset_span ⟨∅, fun _ ↦ 1, rfl⟩
      mul_mem' := fun {x y} hx hy ↦ by
        have h : x * y ∈ Submodule.span ℂ P * Submodule.span ℂ P := Submodule.mul_mem_mul hx hy
        rw [Submodule.span_mul_span] at h
        exact Submodule.span_mono (by rintro _ ⟨u, hu, v, hv, rfl⟩; exact hmul_P u hu v hv) h
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact spanP.smul_mem c (Submodule.subset_span ⟨∅, fun _ ↦ 1, rfl⟩)
      star_mem' := fun {x} hx ↦ by
        refine Submodule.span_induction (fun y hy ↦ ?_)
          (by rw [star_zero]; exact spanP.zero_mem)
          (fun _ _ _ _ ih₁ ih₂ ↦ by rw [star_add]; exact spanP.add_mem ih₁ ih₂)
          (fun c _ _ ih ↦ by rw [star_smul]; exact spanP.smul_mem (star c) ih) hx
        obtain ⟨s, a, rfl⟩ := hy
        exact Submodule.subset_span ⟨s, fun i ↦ star (a i), star_prodIncludeCopy s a⟩ }
  have hle : StarAlgebra.adjoin ℂ (⋃ i : ι, Set.range (includeCopy (D := D) i)) ≤ S := by
    refine StarAlgebra.adjoin_le fun x hx ↦ ?_
    rw [Set.mem_iUnion] at hx; obtain ⟨i, a, rfl⟩ := hx
    exact Submodule.subset_span ⟨{i}, fun _ : ι ↦ a,
      (prodIncludeCopy_singleton i (fun _ : ι ↦ a)).symm⟩
  exact hle
/-- The $\mathbb{C}$-linear span of all elementary finite-support products `prodIncludeCopy s a` is
norm-dense in `MaxTensor ι D`. -/
theorem dense_span_prodIncludeCopy :
    Dense (Submodule.span ℂ
      {x : MaxTensor ι D | ∃ (s : Finset ι) (a : ι → D), x = prodIncludeCopy s a} :
        Set (MaxTensor ι D)) := by
  rw [span_prodIncludeCopy_eq_adjoin]; exact dense_adjoin_includeCopy
private lemma commute_map_of_includeCopy {E : Type w} [CStarAlgebra E]
    (φ : MaxTensor ι D →⋆ₐ[ℂ] E) (z₀ : E)
    (hgen : ∀ (i : ι) (a : D), Commute z₀ (φ (includeCopy i a))) (y : MaxTensor ι D) :
    Commute z₀ (φ y) := by
  have hφ_cont : Continuous φ := StarAlgebra.continuous_starHom φ
  have hclosed : IsClosed {w : MaxTensor ι D | Commute z₀ (φ w)} :=
    isClosed_eq (continuous_const.mul hφ_cont) (hφ_cont.mul continuous_const)
  let M : Submodule ℂ (MaxTensor ι D) :=
    { carrier := {u | Commute z₀ (φ u)}
      zero_mem' := by simp [Commute.zero_right]
      add_mem' := fun {u₁ u₂} h₁ h₂ ↦ by rw [Set.mem_ofPred_eq, map_add]; exact h₁.add_right h₂
      smul_mem' := fun c {u} hu ↦ by rw [Set.mem_ofPred_eq, map_smul]; exact hu.smul_right c }
  have hsub : (Submodule.span ℂ
      {x : MaxTensor ι D | ∃ (s : Finset ι) (a : ι → D), x = prodIncludeCopy s a} :
        Set (MaxTensor ι D)) ⊆ (M : Set (MaxTensor ι D)) := by
    refine Submodule.span_le (p := M).mpr ?_
    rintro _ ⟨s, a, rfl⟩
    change Commute z₀ (φ (prodIncludeCopy s a))
    induction s using Finset.cons_induction with
    | empty => simp [Commute.one_right]
    | cons i s hi ih => rw [prodIncludeCopy_cons, map_mul]; exact (hgen i (a i)).mul_right ih
  exact closure_minimal hsub hclosed (dense_span_prodIncludeCopy y)
end UniversalAndDensity

/-! ### 3. Reindexing, Permutations, Currying, and Block Grouping -/
section Reindexing
variable {ι : Type v} {κ : Type w} {D : Type u} [CStarAlgebra D]
/-- Functorial unital $*$-homomorphism
$e_* : D^{\otimes_{\max} \iota} \to D^{\otimes_{\max} \kappa}$ induced by `e : ι ↪ κ`. -/
def reindexHom (e : ι ↪ κ) : MaxTensor ι D →⋆ₐ[ℂ] MaxTensor κ D :=
  liftMaxTensor (fun i ↦ includeCopy (e i)) fun _ _ hij a b ↦
    commute_includeCopy (e.injective.ne hij) a b
/-- Definitional formula for `reindexHom`. -/
theorem reindexHom_def (e : ι ↪ κ) :
    reindexHom (D := D) e = liftMaxTensor (fun i ↦ includeCopy (e i))
      (fun _ _ hij a b ↦ commute_includeCopy (e.injective.ne hij) a b) := rfl
@[simp, grind =] theorem reindexHom_includeCopy (e : ι ↪ κ) (i : ι) (a : D) :
    reindexHom e (includeCopy i a) = includeCopy (e i) a :=
  liftMaxTensor_includeCopy _ _ i a
@[simp] theorem reindexHom_comp_includeCopy (e : ι ↪ κ) (i : ι) :
    (reindexHom (D := D) e).comp (includeCopy i) = includeCopy (e i) :=
  StarAlgHom.ext (reindexHom_includeCopy e i)
@[simp] theorem reindexHom_refl :
    reindexHom (D := D) (Function.Embedding.refl ι) = StarAlgHom.id ℂ (MaxTensor ι D) :=
  maxTensor_hom_ext fun i a ↦ by simp
theorem reindexHom_trans {μ : Type*} (e₁ : ι ↪ κ) (e₂ : κ ↪ μ) :
    (reindexHom (D := D) e₂).comp (reindexHom e₁) = reindexHom (e₁.trans e₂) :=
  maxTensor_hom_ext fun i a ↦ by simp
theorem reindexHom_prodIncludeCopy (e : ι ↪ κ) (s : Finset ι) (a : κ → D) :
    reindexHom e (prodIncludeCopy s (a ∘ e)) = prodIncludeCopy (s.map e) a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [prodIncludeCopy_cons, map_mul, reindexHom_includeCopy, ih, Finset.map_cons,
      prodIncludeCopy_cons]; rfl
/-- Isometric unital $*$-isomorphism
$e_* : D^{\otimes_{\max} \iota} \simeq_* D^{\otimes_{\max} \kappa}$ induced by `e : ι ≃ κ`. -/
def reindexEquiv (e : ι ≃ κ) : MaxTensor ι D ≃⋆ₐ[ℂ] MaxTensor κ D :=
  StarAlgEquiv.ofStarAlgHom (reindexHom e.toEmbedding) (reindexHom e.symm.toEmbedding)
    (maxTensor_hom_ext fun i a ↦ by simp) (maxTensor_hom_ext fun k a ↦ by simp)
/-- Underlying `StarAlgHom` of `reindexEquiv e`. -/
theorem toStarAlgHom_reindexEquiv (e : ι ≃ κ) :
    (reindexEquiv (D := D) e).toStarAlgHom = reindexHom e.toEmbedding := rfl
theorem reindexEquiv_apply (e : ι ≃ κ) (x : MaxTensor ι D) :
    reindexEquiv e x = reindexHom e.toEmbedding x := rfl
@[simp] theorem reindexEquiv_symm (e : ι ≃ κ) :
    (reindexEquiv (D := D) e).symm = reindexEquiv e.symm := rfl
@[simp, grind =] theorem reindexEquiv_includeCopy (e : ι ≃ κ) (i : ι) (a : D) :
    reindexEquiv e (includeCopy i a) = includeCopy (e i) a :=
  reindexHom_includeCopy e.toEmbedding i a
@[simp] theorem reindexEquiv_refl :
    reindexEquiv (D := D) (Equiv.refl ι) = StarAlgEquiv.refl ℂ (MaxTensor ι D) :=
  StarAlgEquiv.ext fun x ↦ by simp [reindexEquiv_apply]
theorem reindexEquiv_trans {μ : Type*} (e₁ : ι ≃ κ) (e₂ : κ ≃ μ) :
    (reindexEquiv (D := D) e₁).trans (reindexEquiv e₂) = reindexEquiv (e₁.trans e₂) :=
  StarAlgEquiv.ext fun x ↦ by simp [reindexEquiv_apply, ← StarAlgHom.comp_apply, reindexHom_trans]
@[simp] theorem norm_reindexEquiv (e : ι ≃ κ) (x : MaxTensor ι D) : ‖reindexEquiv e x‖ = ‖x‖ :=
  (StarAlgEquiv.isometry (reindexEquiv e)).norm_map_of_map_zero (map_zero _) x
/-- Canonical $*$-automorphism of $D^{\otimes_{\max} n}$ induced by a permutation $\pi \in S_n$. -/
def permAut {n : ℕ} (π : Equiv.Perm (Fin n)) : MaxTensorPow D n ≃⋆ₐ[ℂ] MaxTensorPow D n :=
  reindexEquiv π
/-- Definitional formula for `permAut`. -/
theorem permAut_def {n : ℕ} (π : Equiv.Perm (Fin n)) : permAut (D := D) π = reindexEquiv π := rfl
@[simp, grind =] theorem permAut_includeCopy {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) (a : D) :
    permAut π (includeCopy i a) = includeCopy (π i) a :=
  reindexEquiv_includeCopy π i a
@[simp] theorem permAut_one {n : ℕ} :
    permAut (D := D) (1 : Equiv.Perm (Fin n)) = StarAlgEquiv.refl ℂ (MaxTensorPow D n) :=
  reindexEquiv_refl
theorem permAut_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    permAut (D := D) (π₁ * π₂) = (permAut π₂).trans (permAut π₁) :=
  (reindexEquiv_trans π₂ π₁).symm
@[simp] theorem permAut_symm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permAut (D := D) π).symm = permAut π⁻¹ := rfl
@[simp] theorem norm_permAut {n : ℕ} (π : Equiv.Perm (Fin n)) (x : MaxTensorPow D n) :
    ‖permAut π x‖ = ‖x‖ := norm_reindexEquiv π x
/-- Canonical prefix unital $*$-homomorphism $D^{\otimes_{\max} m} \to D^{\otimes_{\max} n}$ for
`m ≤ n`. -/
def castLeHom {m n : ℕ} (h : m ≤ n) : MaxTensorPow D m →⋆ₐ[ℂ] MaxTensorPow D n :=
  reindexHom (Fin.castLEEmb h)
/-- Definitional formula for `castLeHom`. -/
theorem castLeHom_def {m n : ℕ} (h : m ≤ n) :
    castLeHom (D := D) h = reindexHom (Fin.castLEEmb h) := rfl
@[simp, grind =] theorem castLeHom_includeCopy {m n : ℕ} (h : m ≤ n) (i : Fin m) (a : D) :
    castLeHom h (includeCopy i a) = includeCopy (Fin.castLE h i) a :=
  reindexHom_includeCopy (Fin.castLEEmb h) i a
@[simp] theorem castLeHom_refl (n : ℕ) :
    castLeHom (D := D) (le_refl n) = StarAlgHom.id ℂ (MaxTensorPow D n) :=
  maxTensor_hom_ext fun i a ↦ by simp
theorem castLeHom_trans {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) :
    (castLeHom (D := D) h₂).comp (castLeHom h₁) = castLeHom (h₁.trans h₂) :=
  maxTensor_hom_ext fun i a ↦ by simp
end Reindexing
section CurryingAndBlocks
/-- Canonical unital $*$-isomorphism $D^{\otimes_{\max} \mathrm{Unit}} \simeq_* D$. -/
def maxTensorUnitEquiv (D : Type u) [CStarAlgebra D] : MaxTensor Unit D ≃⋆ₐ[ℂ] D :=
  StarAlgEquiv.ofStarAlgHom
    (liftMaxTensor (fun _ ↦ StarAlgHom.id ℂ D) fun _ _ h _ _ ↦ absurd (Subsingleton.elim _ _) h)
    (includeCopy ()) (maxTensor_hom_ext fun u a ↦ by cases u; simp) (StarAlgHom.ext fun a ↦ by simp)
@[simp, grind =] theorem maxTensorUnitEquiv_includeCopy {D : Type u} [CStarAlgebra D] (a : D) :
    maxTensorUnitEquiv D (includeCopy () a) = a := by simp [maxTensorUnitEquiv]
@[simp, grind =] theorem maxTensorUnitEquiv_symm_apply {D : Type u} [CStarAlgebra D] (a : D) :
    (maxTensorUnitEquiv D).symm a = includeCopy () a := rfl
/-- Slice homomorphism embedding `MaxTensor ι D` at outer index `q : κ` inside
`MaxTensor (κ × ι) D`. -/
def currySlice (κ : Type w) (ι : Type v) (D : Type u) [CStarAlgebra D] (q : κ) :
    MaxTensor ι D →⋆ₐ[ℂ] MaxTensor (κ × ι) D :=
  liftMaxTensor (fun r ↦ includeCopy (q, r)) fun _ _ hr a b ↦
    commute_includeCopy (fun h ↦ hr (Prod.mk.inj h).2) a b
@[simp, grind =] theorem currySlice_includeCopy {κ : Type w} {ι : Type v} {D : Type u}
    [CStarAlgebra D] (q : κ) (r : ι) (a : D) :
    currySlice κ ι D q (includeCopy r a) = includeCopy (q, r) a :=
  liftMaxTensor_includeCopy _ _ r a
/-- Slice embeddings `currySlice` at distinct outer indices `q₁ ≠ q₂` commute pairwise. -/
theorem commute_currySlice {κ : Type w} {ι : Type v} {D : Type u} [CStarAlgebra D]
    {q₁ q₂ : κ} (hq : q₁ ≠ q₂) (x y : MaxTensor ι D) :
    Commute (currySlice κ ι D q₁ x) (currySlice κ ι D q₂ y) := by
  have h1 (r₁ : ι) (a : D) (z : MaxTensor ι D) :
      Commute (includeCopy (q₁, r₁) a) (currySlice κ ι D q₂ z) :=
    commute_map_of_includeCopy (currySlice κ ι D q₂) (includeCopy (q₁, r₁) a)
      (fun r₂ b ↦ by
        simp only [currySlice_includeCopy]
        exact commute_includeCopy (fun h ↦ hq (Prod.mk.inj h).1) a b) z
  refine (commute_map_of_includeCopy (currySlice κ ι D q₁) (currySlice κ ι D q₂ y) (fun r₁ a ↦ ?_)
    x).symm
  simp only [currySlice_includeCopy]; exact (h1 r₁ a y).symm
/-- Canonical currying unital $*$-isomorphism
$D^{\otimes_{\max} (\kappa \times \iota)} \simeq_*
(D^{\otimes_{\max} \iota})^{\otimes_{\max} \kappa}$ sending $\iota_{(q, r)}(a)$ to
$\iota_q(\iota_r(a))$. -/
def curryEquiv (κ : Type w) (ι : Type v) (D : Type u) [CStarAlgebra D] :
    MaxTensor (κ × ι) D ≃⋆ₐ[ℂ] MaxTensor κ (MaxTensor ι D) :=
  let fwd : MaxTensor (κ × ι) D →⋆ₐ[ℂ] MaxTensor κ (MaxTensor ι D) :=
    liftMaxTensor (fun p ↦ (includeCopy p.1).comp (includeCopy p.2)) fun p₁ p₂ hp a b ↦ by
      rcases eq_or_ne p₁.1 p₂.1 with hq | hq
      · have hr : p₁.2 ≠ p₂.2 := fun hr ↦ hp (Prod.ext hq hr)
        simpa only [StarAlgHom.comp_apply, hq] using
          (commute_includeCopy hr a b).map (includeCopy p₂.1)
      · exact commute_includeCopy hq (includeCopy p₁.2 a) (includeCopy p₂.2 b)
  let bwd : MaxTensor κ (MaxTensor ι D) →⋆ₐ[ℂ] MaxTensor (κ × ι) D :=
    liftMaxTensor (currySlice κ ι D) fun _ _ hq x y ↦ commute_currySlice hq x y
  StarAlgEquiv.ofStarAlgHom fwd bwd
    (maxTensor_hom_ext fun ⟨q, r⟩ a ↦ by simp [fwd, bwd])
    (maxTensor_hom_ext fun q x ↦ DFunLike.congr_fun
      (maxTensor_hom_ext (φ := (fwd.comp bwd).comp (includeCopy q)) (ψ := includeCopy q)
        fun r a ↦ by simp [fwd, bwd]) x)
@[simp, grind =] theorem curryEquiv_includeCopy {κ : Type w} {ι : Type v} {D : Type u}
    [CStarAlgebra D] (q : κ) (r : ι) (a : D) :
    curryEquiv κ ι D (includeCopy (q, r) a) = includeCopy q (includeCopy r a) := by
  simp [curryEquiv]
@[simp, grind =] theorem curryEquiv_symm_includeCopy_includeCopy {κ : Type w} {ι : Type v}
    {D : Type u} [CStarAlgebra D] (q : κ) (r : ι) (a : D) :
    (curryEquiv κ ι D).symm (includeCopy q (includeCopy r a)) = includeCopy (q, r) a := by
  simp [curryEquiv]
/-- Contiguous block index equivalence `(q, r) ↦ r + m * q` between `Fin k × Fin m` and
`Fin (m * k)`. -/
def blockIndexEquiv (m k : ℕ) : Fin k × Fin m ≃ Fin (m * k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k m))
@[simp] theorem val_blockIndexEquiv (m k : ℕ) (q : Fin k) (r : Fin m) :
    (blockIndexEquiv m k (q, r) : ℕ) = r + m * q := rfl
/-- Canonical contiguous block reassociation $*$-isomorphism
$D^{\otimes_{\max} (m k)} \simeq_* (D^{\otimes_{\max} m})^{\otimes_{\max} k}$ grouping `m * k`
copies into `k` contiguous blocks of size `m`. -/
def blockEquiv {D : Type u} [CStarAlgebra D] (m k : ℕ) :
    MaxTensorPow D (m * k) ≃⋆ₐ[ℂ] MaxTensorPow (MaxTensorPow D m) k :=
  (reindexEquiv (blockIndexEquiv m k).symm).trans (curryEquiv (Fin k) (Fin m) D)
/-- Definitional formula for `blockEquiv`. -/
theorem blockEquiv_def {D : Type u} [CStarAlgebra D] (m k : ℕ) :
    blockEquiv (D := D) m k =
      (reindexEquiv (blockIndexEquiv m k).symm).trans (curryEquiv (Fin k) (Fin m) D) := rfl
@[simp, grind =] theorem blockEquiv_includeCopy {D : Type u} [CStarAlgebra D] (m k : ℕ)
    (q : Fin k) (r : Fin m) (a : D) :
    blockEquiv m k (includeCopy (blockIndexEquiv m k (q, r)) a) =
      includeCopy q (includeCopy r a) := by simp [blockEquiv_def]
@[simp, grind =] theorem blockEquiv_symm_includeCopy_includeCopy {D : Type u} [CStarAlgebra D]
    (m k : ℕ) (q : Fin k) (r : Fin m) (a : D) :
    (blockEquiv m k).symm (includeCopy q (includeCopy r a)) =
      includeCopy (blockIndexEquiv m k (q, r)) a := by simp [blockEquiv_def]
end CurryingAndBlocks
end CStarAlgebra
end
end

public section
noncomputable section
open Set Filter WeakDual TopologicalSpace
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace lp Topology
universe u v w
namespace CStarAlgebra

/-! ### 4. Restricted GNS Hilbert Space Machinery and Isometricity of `reindexHom` -/
section RestrictedGNSMachinery
private abbrev l2Single {α : Type*} [DecidableEq α] (a : α) (c : ℂ) : ℓ²(α, ℂ) :=
  lp.single (E := fun _ : α ↦ ℂ) 2 a c
private def lpCurry (α β : Type*) : ℓ²(α × β, ℂ) ≃ₗᵢ[ℂ] lp (fun _ : α ↦ ℓ²(β, ℂ)) 2 :=
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem_slice (f : ℓ²(α × β, ℂ)) (a : α) : Memℓp (fun b : β ↦ f (a, b)) 2 :=
    memℓp_gen (((summable_prod_of_nonneg fun _ ↦ by positivity).mp
      ((memℓp_gen_iff hp2).mp (lp.memℓp f))).1 a)
  let slice (f : ℓ²(α × β, ℂ)) (a : α) : ℓ²(β, ℂ) := ⟨fun b ↦ f (a, b), hmem_slice f a⟩
  have hnorm_slice (f : ℓ²(α × β, ℂ)) (a : α) :
      ‖slice f a‖ ^ (2 : ℝ≥0∞).toReal = ∑' b : β, ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_eq_tsum_rpow hp2 (slice f a), ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity)]
    have hmul : 1 / (2 : ℝ≥0∞).toReal * (2 : ℝ≥0∞).toReal = 1 := by norm_num
    rw [hmul, Real.rpow_one]
    rfl
  let fwd (f : ℓ²(α × β, ℂ)) : lp (fun _ : α ↦ ℓ²(β, ℂ)) 2 :=
    ⟨slice f, by
      refine memℓp_gen ?_; simp_rw [hnorm_slice f]
      exact ((summable_prod_of_nonneg fun _ ↦ by positivity).mp
        ((memℓp_gen_iff hp2).mp (lp.memℓp f))).2⟩
  let bwd (g : lp (fun _ : α ↦ ℓ²(β, ℂ)) 2) : ℓ²(α × β, ℂ) :=
    ⟨fun p ↦ g p.1 p.2, memℓp_gen ((summable_prod_of_nonneg fun _ ↦ by positivity).mpr
      ⟨fun a ↦ (memℓp_gen_iff hp2).mp (lp.memℓp (g a)),
        ((memℓp_gen_iff hp2).mp (lp.memℓp g)).congr fun a ↦ by
          rw [lp.norm_eq_tsum_rpow hp2 (g a), ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity)]
          have hmul : 1 / (2 : ℝ≥0∞).toReal * (2 : ℝ≥0∞).toReal = 1 := by norm_num
          rw [hmul, Real.rpow_one]⟩)⟩
  have hnorm (f : ℓ²(α × β, ℂ)) : ‖fwd f‖ = ‖f‖ := by
    have hf := (memℓp_gen_iff hp2).mp (lp.memℓp f)
    have hprod := (summable_prod_of_nonneg fun _ ↦ by positivity).mp hf
    rw [lp.norm_eq_tsum_rpow hp2 (fwd f), lp.norm_eq_tsum_rpow hp2 f]; congr 1
    exact (tsum_congr (hnorm_slice f)).trans (hf.tsum_prod' hprod.1).symm
  { toFun := fwd, invFun := bwd, map_add' := fun _ _ ↦ by ext; rfl,
    map_smul' := fun _ _ ↦ by ext; rfl, left_inv := fun _ ↦ by ext ⟨_, _⟩; rfl,
    right_inv := fun _ ↦ by ext; rfl, norm_map' := hnorm }
@[simp] private lemma lpCurry_apply {α β : Type*} (f : ℓ²(α × β, ℂ)) (a : α) (b : β) :
    lpCurry α β f a b = f (a, b) := rfl
@[simp] private lemma lpCurry_symm_apply {α β : Type*} (g : lp (fun _ : α ↦ ℓ²(β, ℂ)) 2)
    (a : α) (b : β) : (lpCurry α β).symm g (a, b) = g a b := rfl
private lemma lpCurry_single {α β : Type*} [DecidableEq α] [DecidableEq β] (a : α) (b : β) (c : ℂ) :
    lpCurry α β (l2Single (a, b) c) = lp.single 2 a (l2Single b c) := by
  ext a' b'; rw [lpCurry_apply, lp.coeFn_single, lp.coeFn_single, Pi.single_apply, Pi.single_apply]
  by_cases ha : a' = a
  · subst ha; simp [Pi.single_apply, eq_comm]
  · simp [ha]
private def liftFactor {Ω α β : Type*} (e : Ω ≃ α × β) :
    (ℓ²(β, ℂ) →L[ℂ] ℓ²(β, ℂ)) →⋆ₐ[ℂ] (ℓ²(Ω, ℂ) →L[ℂ] ℓ²(Ω, ℂ)) :=
  (((LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ e).trans (lpCurry α β)).symm).conjStarAlgEquiv
    |>.toStarAlgHom.comp (lp.ampliationStarAlgHom α ℂ ℓ²(β, ℂ))
private lemma norm_liftFactor {Ω α β : Type*} [Nonempty α] (e : Ω ≃ α × β)
    (T : ℓ²(β, ℂ) →L[ℂ] ℓ²(β, ℂ)) : ‖liftFactor e T‖ = ‖T‖ := by
  let U := ((LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ e).trans (lpCurry α β)).symm
  change ‖U.conjStarAlgEquiv (lp.ampliationStarAlgHom α ℂ ℓ²(β, ℂ) T)‖ = ‖T‖
  rw [(StarAlgEquiv.isometry U.conjStarAlgEquiv).norm_map_of_map_zero (map_zero _),
    lp.ampliationStarAlgHom_apply, lp.norm_ampliation]
private lemma liftFactor_apply {Ω α β : Type*} (e : Ω ≃ α × β) (T : ℓ²(β, ℂ) →L[ℂ] ℓ²(β, ℂ))
    (v : ℓ²(Ω, ℂ)) (ω : Ω) :
    liftFactor e T v ω =
      T (lpCurry α β (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ e v) (e ω).1) (e ω).2 := by
  change (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ e).symm ((lpCurry α β).symm
    (lp.ampliationStarAlgHom α ℂ ℓ²(β, ℂ) T
      (lpCurry α β (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ e v)))) ω = _
  rw [lp.ampliationStarAlgHom_apply, LinearIsometryEquiv.lpCongrLeft_symm,
    LinearIsometryEquiv.lpCongrLeft_apply, Equiv.symm_symm]
  rcases e ω with ⟨a, b⟩; simp
private lemma liftFactor_congr_fst {Ω α₁ α₂ β : Type*} (e : Ω ≃ α₁ × β) (g : α₁ ≃ α₂)
    (T : ℓ²(β, ℂ) →L[ℂ] ℓ²(β, ℂ)) :
    liftFactor (e.trans (g.prodCongr (Equiv.refl β))) T = liftFactor e T := by
  ext v ω; rw [liftFactor_apply, liftFactor_apply]
  have hslice :
      lpCurry α₂ β (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ
          (e.trans (g.prodCongr (Equiv.refl β))) v) (g (e ω).1) =
      lpCurry α₁ β (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ e v) (e ω).1 := by
    ext b; simp [LinearIsometryEquiv.lpCongrLeft_apply]
  simp [hslice]
private lemma liftFactor_single_apply {Ω α β : Type*} [DecidableEq Ω] [DecidableEq α]
    [DecidableEq β] (e : Ω ≃ α × β) (T : ℓ²(β, ℂ) →L[ℂ] ℓ²(β, ℂ)) (a : α) (b : β) (c : ℂ)
    (a' : α) (b' : β) :
    liftFactor e T (l2Single (e.symm (a, b)) c) (e.symm (a', b')) =
      if a' = a then T (l2Single b c) b' else 0 := by
  change (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ e).symm ((lpCurry α β).symm
    (lp.ampliationStarAlgHom α ℂ ℓ²(β, ℂ) T (lpCurry α β
      (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ e (l2Single (e.symm (a, b)) c)))))
    (e.symm (a', b')) = _
  rw [lp.ampliationStarAlgHom_apply, LinearIsometryEquiv.lpCongrLeft_single, e.apply_symm_apply,
    lpCurry_single, lp.ampliation_single, LinearIsometryEquiv.lpCongrLeft_symm,
    LinearIsometryEquiv.lpCongrLeft_apply, Equiv.symm_symm, e.apply_symm_apply,
    lpCurry_symm_apply, lp.coeFn_single, Pi.single_apply]
  split_ifs <;> simp
private lemma hasSum_liftFactor_single {Ω α β : Type*} [DecidableEq Ω] [DecidableEq β]
    (e : Ω ≃ α × β) (T : ℓ²(β, ℂ) →L[ℂ] ℓ²(β, ℂ)) (a : α) (b : β) (c : ℂ) :
    HasSum (fun b' : β ↦ l2Single (e.symm (a, b')) (T (l2Single b c) b'))
      (liftFactor e T (l2Single (e.symm (a, b)) c)) := by
  classical
  let Φ : ℓ²(β, ℂ) →L[ℂ] ℓ²(Ω, ℂ) :=
    (((LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ e).trans (lpCurry α β)).symm.toContinuousLinearEquiv :
      lp (fun _ : α ↦ ℓ²(β, ℂ)) 2 →L[ℂ] ℓ²(Ω, ℂ)).comp
      (lp.singleContinuousLinearMap ℂ (fun _ : α ↦ ℓ²(β, ℂ)) 2 a)
  have hΦ_single (b' : β) (z : ℂ) : Φ (l2Single b' z) = l2Single (e.symm (a, b')) z := by
    have h1 : (lpCurry α β).symm (lp.single 2 a (l2Single b' z)) = l2Single (a, b') z := by
      rw [← lpCurry_single]; exact (lpCurry α β).symm_apply_apply _
    change (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ e).symm
      ((lpCurry α β).symm (lp.single 2 a (l2Single b' z))) = _
    rw [h1, LinearIsometryEquiv.lpCongrLeft_symm]
    exact LinearIsometryEquiv.lpCongrLeft_single e.symm (a, b') z
  have hΦ_u : Φ (T (l2Single b c)) = liftFactor e T (l2Single (e.symm (a, b)) c) := by
    change (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ e).symm
        ((lpCurry α β).symm (lp.single 2 a (T (l2Single b c)))) =
      (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ e).symm ((lpCurry α β).symm
        (lp.ampliationStarAlgHom α ℂ ℓ²(β, ℂ) T (lpCurry α β
          (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ e (l2Single (e.symm (a, b)) c)))))
    rw [lp.ampliationStarAlgHom_apply, LinearIsometryEquiv.lpCongrLeft_single, e.apply_symm_apply,
      lpCurry_single, lp.ampliation_single]
  rw [← hΦ_u]
  exact ((lp.hasSum_single (p := 2) (by norm_num) (T (l2Single b c))).map Φ Φ.continuous).congr_fun
    fun b' ↦ (hΦ_single b' _).symm
private def assocSwapFst (δ β₁ β₂ : Type*) : (δ × β₁ × β₂) ≃ ((δ × β₂) × β₁) :=
  ⟨fun p ↦ ((p.1, p.2.2), p.2.1), fun q ↦ (q.1.1, q.2, q.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
private def assocSnd (δ β₁ β₂ : Type*) : (δ × β₁ × β₂) ≃ ((δ × β₁) × β₂) :=
  ⟨fun p ↦ ((p.1, p.2.1), p.2.2), fun q ↦ (q.1.1, q.1.2, q.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
private lemma eval_liftFactor_prod3_comp {Ω δ β₁ β₂ : Type*} [DecidableEq Ω] [DecidableEq δ]
    [DecidableEq β₁] [DecidableEq β₂] (e : Ω ≃ δ × β₁ × β₂)
    (T₁ : ℓ²(β₁, ℂ) →L[ℂ] ℓ²(β₁, ℂ)) (T₂ : ℓ²(β₂, ℂ) →L[ℂ] ℓ²(β₂, ℂ))
    (d d' : δ) (b₁ y₁ : β₁) (b₂ y₂ : β₂) :
    liftFactor (e.trans (assocSnd δ β₁ β₂)) T₂
      (liftFactor (e.trans (assocSwapFst δ β₁ β₂)) T₁ (l2Single (e.symm (d, b₁, b₂)) 1))
      (e.symm (d', y₁, y₂)) =
      if d' = d then T₁ (l2Single b₁ 1) y₁ * T₂ (l2Single b₂ 1) y₂ else 0 := by
  let e₁ := e.trans (assocSwapFst δ β₁ β₂)
  let e₂ := e.trans (assocSnd δ β₁ β₂)
  let A₂ := liftFactor e₂ T₂
  let ev := lp.evalCLM ℂ (fun _ : Ω ↦ ℂ) 2 (e.symm (d', y₁, y₂))
  have hs :=
    ((hasSum_liftFactor_single e₁ T₁ (d, b₂) b₁ 1).map A₂ A₂.continuous).map ev ev.continuous
  have hterm (x₁ : β₁) :
      ev (A₂ (l2Single (e.symm (d, x₁, b₂)) (T₁ (l2Single b₁ 1) x₁))) =
        if x₁ = y₁ then
          (if d' = d then T₁ (l2Single b₁ 1) y₁ * T₂ (l2Single b₂ 1) y₂ else 0)
        else 0 := by
    have hsc : l2Single (e.symm (d, x₁, b₂)) (T₁ (l2Single b₁ 1) x₁) =
        T₁ (l2Single b₁ 1) x₁ • l2Single (e.symm (d, x₁, b₂)) 1 := by
      rw [l2Single, ← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsc, map_smul, map_smul]
    change T₁ (l2Single b₁ 1) x₁ *
      A₂ (l2Single (e₂.symm ((d, x₁), b₂)) 1) (e₂.symm ((d', y₁), y₂)) = _
    rw [liftFactor_single_apply e₂ T₂ (d, x₁) b₂ 1 (d', y₁) y₂]
    by_cases hx : x₁ = y₁
    · subst hx; by_cases hd : d' = d <;> simp [hd]
    · simp [hx, show (d', y₁) ≠ (d, x₁) from fun h ↦ hx (Prod.mk.inj h).2.symm]
  exact (hs.congr_fun fun x₁ ↦ (hterm x₁).symm).unique (hasSum_ite_eq y₁ _)
private lemma commute_liftFactor_prod3 {Ω δ β₁ β₂ : Type*} (e : Ω ≃ δ × β₁ × β₂)
    (T₁ : ℓ²(β₁, ℂ) →L[ℂ] ℓ²(β₁, ℂ)) (T₂ : ℓ²(β₂, ℂ) →L[ℂ] ℓ²(β₂, ℂ)) :
    Commute (liftFactor (e.trans (assocSwapFst δ β₁ β₂)) T₁)
      (liftFactor (e.trans (assocSnd δ β₁ β₂)) T₂) := by
  classical
  let A₁ := liftFactor (e.trans (assocSwapFst δ β₁ β₂)) T₁
  let A₂ := liftFactor (e.trans (assocSnd δ β₁ β₂)) T₂
  let swap23 : (δ × β₁ × β₂) ≃ (δ × β₂ × β₁) :=
    ⟨fun ⟨d, b₁, b₂⟩ ↦ (d, b₂, b₁), fun ⟨d, b₂, b₁⟩ ↦ (d, b₁, b₂), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsingle (ω₀ : Ω) (c : ℂ) : (A₂ * A₁) (l2Single ω₀ c) = (A₁ * A₂) (l2Single ω₀ c) := by
    have hc : l2Single ω₀ c = c • l2Single ω₀ 1 := by
      rw [l2Single, ← lp.single_smul, smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul]; congr 1
    rcases hω₀ : e ω₀ with ⟨d, b₁, b₂⟩
    rw [show ω₀ = e.symm (d, b₁, b₂) by rw [← hω₀, e.symm_apply_apply]]
    ext ω'; rcases hω' : e ω' with ⟨d', y₁, y₂⟩
    rw [show ω' = e.symm (d', y₁, y₂) by rw [← hω', e.symm_apply_apply]]
    have h₁ := eval_liftFactor_prod3_comp e T₁ T₂ d d' b₁ y₁ b₂ y₂
    have h₂ := eval_liftFactor_prod3_comp (e.trans swap23) T₂ T₁ d d' b₂ y₂ b₁ y₁
    have h₂' : A₁ (A₂ (l2Single (e.symm (d, b₁, b₂)) 1)) (e.symm (d', y₁, y₂)) =
        if d' = d then T₂ (l2Single b₂ 1) y₂ * T₁ (l2Single b₁ 1) y₁ else 0 := h₂
    exact h₁.trans ((if_congr Iff.rfl (mul_comm _ _) rfl).trans h₂'.symm)
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hf := lp.hasSum_single (p := 2) (by norm_num) f
  exact (hf.map (A₁ * A₂) (A₁ * A₂).continuous).unique
    ((hf.map (A₂ * A₁) (A₂ * A₁).continuous).congr_fun fun ω₀ ↦ (hsingle ω₀ (f ω₀)).symm)
private def Pointed (α : Type u) : Type u := Option α
private instance (α : Type u) : Zero (Pointed α) := ⟨(none : Option α)⟩
private lemma exists_pointed_hilbertBasis {H₀ : Type u} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] (ξ₀ : H₀) (hξ₀ : ‖ξ₀‖ = 1) :
    ∃ (B₀' : Type u) (b₀ : HilbertBasis (Pointed B₀') ℂ H₀), b₀ (0 : Pointed B₀') = ξ₀ := by
  classical
  have hortho_s : Orthonormal ℂ ((↑) : ({ξ₀} : Set H₀) → H₀) :=
    ⟨by rintro ⟨_, rfl⟩; exact hξ₀, fun {x y} hxy ↦ absurd (Subtype.ext
        (x.property.trans y.property.symm)) hxy⟩
  obtain ⟨w, b, hsw, hb⟩ := hortho_s.exists_hilbertBasis_extension
  let z₀ : w := ⟨ξ₀, hsw (Set.mem_singleton ξ₀)⟩
  let B₀' : Type u := {v : w // v ≠ z₀}
  let e₀ : Pointed B₀' ≃ w :=
    { toFun := fun o ↦ Option.casesOn o z₀ Subtype.val
      invFun := fun v ↦ if hv : v = z₀ then (none : Option B₀') else some ⟨v, hv⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp [Pointed]
        | some v =>
          change (if hv : v.val = z₀ then (none : Option B₀') else some ⟨v.val, hv⟩) = some v
          simp [v.property]
      right_inv := fun v ↦ by by_cases hv : v = z₀ <;> simp [hv] }
  have hortho : Orthonormal ℂ (b ∘ e₀) := b.orthonormal.comp e₀ e₀.injective
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range (b ∘ e₀))).topologicalClosure := by
    rw [Set.range_comp, e₀.surjective.range_eq, Set.image_univ]; exact b.dense_span.ge
  refine ⟨B₀', HilbertBasis.mk hortho hsp, ?_⟩
  rw [HilbertBasis.coe_mk hortho hsp, Function.comp_apply, hb]; rfl
private def splitFinsuppAt {J : Type v} {M : Type u} [Zero M] (j : J) :
    (J →₀ M) ≃ ({k : J // k ≠ j} →₀ M) × M :=
  let _ : DecidableEq J := Classical.decEq J
  { toFun := fun m ↦ (m.subtypeDomain (· ≠ j), m j)
    invFun := fun p ↦ Finsupp.update p.1.extendDomain j p.2
    left_inv := fun m ↦ by
      ext k; by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    right_inv := fun ⟨r, b⟩ ↦ Prod.ext (by ext k; simp [k.property]) (by simp) }
@[simp] private lemma splitFinsuppAt_apply {J : Type v} {M : Type u} [Zero M]
    (j : J) (m : J →₀ M) : splitFinsuppAt j m = (m.subtypeDomain (· ≠ j), m j) := rfl
@[simp] private lemma splitFinsuppAt_symm_apply_self {J : Type v} {M : Type u} [Zero M]
    (j : J) (p : ({k : J // k ≠ j} →₀ M) × M) : (splitFinsuppAt j).symm p j = p.2 := by
  classical simp [splitFinsuppAt]
private lemma splitFinsuppAt_symm_apply_ne {J : Type v} {M : Type u} [Zero M]
    (j : J) (p : ({k : J // k ≠ j} →₀ M) × M) {k : J} (hk : k ≠ j) :
    (splitFinsuppAt j).symm p k = p.1 ⟨k, hk⟩ := by
  classical simp [splitFinsuppAt, hk]
@[simp] private lemma splitFinsuppAt_symm_zero {J : Type v} {M : Type u} [Zero M] (j : J) :
    (splitFinsuppAt j).symm ((0 : {k : J // k ≠ j} →₀ M), (0 : M)) = 0 := by
  classical ext k; by_cases hk : k = j <;> simp [splitFinsuppAt, hk]
private def splitFinsuppTwo {J : Type v} {M : Type u} [Zero M] {j₁ j₂ : J} (h : j₁ ≠ j₂) :
    (J →₀ M) ≃ ({k : J // k ≠ j₁ ∧ k ≠ j₂} →₀ M) × M × M :=
  let _ : DecidableEq J := Classical.decEq J
  { toFun := fun m ↦ (m.subtypeDomain (fun k ↦ k ≠ j₁ ∧ k ≠ j₂), m j₁, m j₂)
    invFun := fun p ↦ Finsupp.update (Finsupp.update p.1.extendDomain j₁ p.2.1) j₂ p.2.2
    left_inv := fun m ↦ by
      ext k; by_cases hk₂ : k = j₂
      · subst hk₂; simp
      · by_cases hk₁ : k = j₁
        · subst hk₁; simp [hk₂]
        · simp [hk₁, hk₂]
    right_inv := fun ⟨r, b₁, b₂⟩ ↦ Prod.ext (by ext ⟨k, hk₁, hk₂⟩; simp [hk₁, hk₂])
      (Prod.ext (by simp [h]) (by simp)) }
private def siteSplitEquiv {J : Type v} {M : Type u} {γ : Type*} [Zero M] (j : J) :
    ((J →₀ M) × γ) ≃ ((({k : J // k ≠ j} →₀ M) × γ) × M) :=
  ((splitFinsuppAt j).prodCongr (Equiv.refl γ)).trans
    ⟨fun ⟨⟨r, b⟩, g⟩ ↦ ((r, g), b), fun ⟨⟨r, g⟩, b⟩ ↦ ((r, b), g), fun _ ↦ rfl, fun _ ↦ rfl⟩
private def siteRep {J : Type v} {B₀' : Type u} {γ : Type*} {D : Type u} [CStarAlgebra D]
    (π₀' : D →⋆ₐ[ℂ] (ℓ²(Pointed B₀', ℂ) →L[ℂ] ℓ²(Pointed B₀', ℂ))) (j : J) :
    D →⋆ₐ[ℂ] (ℓ²((J →₀ Pointed B₀') × γ, ℂ) →L[ℂ] ℓ²((J →₀ Pointed B₀') × γ, ℂ)) :=
  (liftFactor (siteSplitEquiv j)).comp π₀'
private def restOneEquiv {J : Type v} {M : Type u} {γ : Type*} [Zero M] {j₁ j₂ : J}
    (hj : j₁ ≠ j₂) :
    ((({k : J // k ≠ j₁ ∧ k ≠ j₂} →₀ M) × γ) × M) ≃ (({k : J // k ≠ j₁} →₀ M) × γ) :=
  let sub : {x : {k : J // k ≠ j₁} // x ≠ ⟨j₂, hj.symm⟩} ≃ {k : J // k ≠ j₁ ∧ k ≠ j₂} :=
    ⟨fun x ↦ ⟨x.val.val, x.val.property, fun h ↦ x.property (Subtype.ext h)⟩,
     fun y ↦ ⟨⟨y.val, y.property.1⟩, fun h ↦ y.property.2
         (congrArg Subtype.val h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  { toFun := fun ⟨⟨r, g⟩, b₂⟩ ↦
      ((splitFinsuppAt ⟨j₂, hj.symm⟩).symm ((Finsupp.equivCongrLeft sub.symm) r, b₂), g)
    invFun := fun ⟨m, g⟩ ↦
      ((Finsupp.equivCongrLeft sub (splitFinsuppAt ⟨j₂, hj.symm⟩ m).1, g),
        (splitFinsuppAt ⟨j₂, hj.symm⟩ m).2)
    left_inv := fun ⟨⟨r, g⟩, b₂⟩ ↦ Prod.ext (Prod.ext (by ext k; simp) rfl) (by simp)
    right_inv := fun ⟨m, g⟩ ↦ Prod.ext (by
      apply (splitFinsuppAt ⟨j₂, hj.symm⟩).injective
      exact Prod.ext (by ext k; simp) (by simp)) rfl }
private lemma commute_siteRep {J : Type v} {B₀' : Type u} {γ : Type*} {D : Type u} [CStarAlgebra D]
    (π₀' : D →⋆ₐ[ℂ] (ℓ²(Pointed B₀', ℂ) →L[ℂ] ℓ²(Pointed B₀', ℂ)))
    {j₁ j₂ : J} (hj : j₁ ≠ j₂) (a b : D) :
    Commute (siteRep (γ := γ) π₀' j₁ a) (siteRep (γ := γ) π₀' j₂ b) := by
  let M := Pointed B₀'
  let R := {k : J // k ≠ j₁ ∧ k ≠ j₂} →₀ M
  let eBase : ((J →₀ M) × γ) ≃ (R × γ) × M × M :=
    ((splitFinsuppTwo hj).prodCongr (Equiv.refl γ)).trans
      ⟨fun ⟨⟨r, b₁, b₂⟩, g⟩ ↦ ((r, g), b₁, b₂), fun ⟨⟨r, g⟩, b₁, b₂⟩ ↦ ((r, b₁, b₂), g),
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  let andSymm : {k : J // k ≠ j₁ ∧ k ≠ j₂} ≃ {k : J // k ≠ j₂ ∧ k ≠ j₁} :=
    ⟨fun x ↦ ⟨x.val, x.property.2, x.property.1⟩, fun y ↦ ⟨y.val, y.property.2, y.property.1⟩, fun
        _ ↦ rfl, fun _ ↦ rfl⟩
  let g₁ := restOneEquiv (M := M) (γ := γ) hj
  let g₂ : ((R × γ) × M) ≃ (({k : J // k ≠ j₂} →₀ M) × γ) :=
    (((Finsupp.equivCongrLeft andSymm).prodCongr (Equiv.refl γ)).prodCongr (Equiv.refl M)).trans
      (restOneEquiv hj.symm)
  have he₁ : siteSplitEquiv (γ := γ) j₁ =
      (eBase.trans (assocSwapFst (R × γ) M M)).trans (g₁.prodCongr (Equiv.refl M)) := by
    refine Equiv.ext fun ⟨m, g⟩ ↦ Prod.ext (Prod.ext ?_ rfl) rfl
    ext ⟨k, hk₁⟩
    by_cases hk₂ : (⟨k, hk₁⟩ : {k : J // k ≠ j₁}) = ⟨j₂, hj.symm⟩
    · have hkj₂ : k = j₂ := congrArg Subtype.val hk₂; subst hkj₂
      simp [siteSplitEquiv, eBase, assocSwapFst, g₁, restOneEquiv, splitFinsuppTwo]
    · simp [siteSplitEquiv, eBase, assocSwapFst, g₁, restOneEquiv,
        splitFinsuppAt_symm_apply_ne _ _ hk₂, splitFinsuppTwo]
  have he₂ : siteSplitEquiv (γ := γ) j₂ =
      (eBase.trans (assocSnd (R × γ) M M)).trans (g₂.prodCongr (Equiv.refl M)) := by
    refine Equiv.ext fun ⟨m, g⟩ ↦ Prod.ext (Prod.ext ?_ rfl) rfl
    ext ⟨k, hk₂⟩
    by_cases hk₁ : (⟨k, hk₂⟩ : {k : J // k ≠ j₂}) = ⟨j₁, hj⟩
    · have hkj₁ : k = j₁ := congrArg Subtype.val hk₁; subst hkj₁
      simp [siteSplitEquiv, eBase, assocSnd, g₂, restOneEquiv, splitFinsuppTwo]
    · simp [siteSplitEquiv, eBase, assocSnd, g₂, restOneEquiv, andSymm,
        splitFinsuppAt_symm_apply_ne _ _ hk₁, splitFinsuppTwo]
  change Commute (liftFactor (siteSplitEquiv j₁) (π₀' a)) (liftFactor (siteSplitEquiv j₂) (π₀' b))
  rw [he₁, he₂, liftFactor_congr_fst, liftFactor_congr_fst]
  exact commute_liftFactor_prod3 eBase (π₀' a) (π₀' b)
private lemma commute_auxRep_siteRep {J : Type v} {B₀' : Type u} {γ : Type*} {D : Type u}
    [CStarAlgebra D] (π₀' : D →⋆ₐ[ℂ] (ℓ²(Pointed B₀', ℂ) →L[ℂ] ℓ²(Pointed B₀', ℂ)))
    (T : ℓ²(γ, ℂ) →L[ℂ] ℓ²(γ, ℂ)) (j : J) (b : D) :
    Commute (liftFactor (Equiv.refl ((J →₀ Pointed B₀') × γ)) T) (siteRep (γ := γ) π₀' j b) := by
  let M := Pointed B₀'; let R := {k : J // k ≠ j} →₀ M
  let eBase : ((J →₀ M) × γ) ≃ R × γ × M :=
    ((splitFinsuppAt j).prodCongr (Equiv.refl γ)).trans
      ⟨fun ⟨⟨r, m₀⟩, g⟩ ↦ (r, g, m₀), fun ⟨r, g, m₀⟩ ↦ ((r, m₀), g), fun _ ↦ rfl, fun _ ↦ rfl⟩
  let g₁ := (splitFinsuppAt (M := M) j).symm
  have he₁ : Equiv.refl ((J →₀ M) × γ) =
      (eBase.trans (assocSwapFst R γ M)).trans (g₁.prodCongr (Equiv.refl γ)) :=
    Equiv.ext fun ⟨m, _⟩ ↦ Prod.ext ((splitFinsuppAt j).symm_apply_apply m).symm rfl
  have he₂ : siteSplitEquiv (γ := γ) j = eBase.trans (assocSnd R γ M) :=
    Equiv.ext fun ⟨_, _⟩ ↦ rfl
  change Commute (liftFactor (Equiv.refl ((J →₀ M) × γ)) T) (liftFactor (siteSplitEquiv j) (π₀' b))
  rw [he₁, he₂, liftFactor_congr_fst]
  exact commute_liftFactor_prod3 eBase T (π₀' b)
private def reindexBranch {ι : Type v} {κ : Type w} {D : Type u} [CStarAlgebra D]
    {B₀' : Type u} {γ : Type*} {e : ι ↪ κ} [DecidablePred (· ∈ Set.range (⇑e))]
    (π₀' : D →⋆ₐ[ℂ] (ℓ²(Pointed B₀', ℂ) →L[ℂ] ℓ²(Pointed B₀', ℂ)))
    (g : ι → (D →⋆ₐ[ℂ] (ℓ²(γ, ℂ) →L[ℂ] ℓ²(γ, ℂ)))) (k : κ) :
    D →⋆ₐ[ℂ]
      (ℓ²(({k' : κ // k' ∉ Set.range e} →₀ Pointed B₀') × γ, ℂ) →L[ℂ]
        ℓ²(({k' : κ // k' ∉ Set.range e} →₀ Pointed B₀') × γ, ℂ)) :=
  if hk : k ∈ Set.range e then
    (liftFactor (Equiv.refl (({k' : κ // k' ∉ Set.range e} →₀ Pointed B₀') × γ))).comp
      (g hk.choose)
  else
    siteRep π₀' ⟨k, hk⟩
private lemma commute_reindexBranch {ι : Type v} {κ : Type w} {D : Type u} [CStarAlgebra D]
    {B₀' : Type u} {γ : Type*} {e : ι ↪ κ} [DecidablePred (· ∈ Set.range (⇑e))]
    (π₀' : D →⋆ₐ[ℂ] (ℓ²(Pointed B₀', ℂ) →L[ℂ] ℓ²(Pointed B₀', ℂ)))
    (g : ι → (D →⋆ₐ[ℂ] (ℓ²(γ, ℂ) →L[ℂ] ℓ²(γ, ℂ))))
    (hg : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ a b, Commute (g i₁ a) (g i₂ b))
    {k₁ k₂ : κ} (hk : k₁ ≠ k₂) (a b : D) :
    Commute (reindexBranch (e := e) π₀' g k₁ a) (reindexBranch (e := e) π₀' g k₂ b) := by
  dsimp only [reindexBranch]
  split_ifs with h₁ h₂ h₂
  · have hne : h₁.choose ≠ h₂.choose :=
      fun h' ↦ hk (by rw [← h₁.choose_spec, ← h₂.choose_spec, h'])
    exact (hg _ _ hne a b).map (liftFactor (Equiv.refl _))
  · rw [StarAlgHom.comp_apply]
    exact commute_auxRep_siteRep (J := {k' : κ // k' ∉ Set.range e}) π₀' (g h₁.choose a) ⟨k₂, h₂⟩ b
  · rw [StarAlgHom.comp_apply]
    exact (commute_auxRep_siteRep (J := {k' : κ // k' ∉ Set.range e}) π₀' (g h₂.choose b)
      ⟨k₁, h₁⟩ a).symm
  · exact commute_siteRep (J := {k' : κ // k' ∉ Set.range e}) π₀'
      (fun h' ↦ hk (congrArg Subtype.val h')) a b
private lemma norm_le_norm_reindexHom_of_reps {ι : Type v} {κ : Type w} {D : Type u}
    [CStarAlgebra D] {B₀' : Type u} {γ : Type*} (e : ι ↪ κ)
    (π₀' : D →⋆ₐ[ℂ] (ℓ²(Pointed B₀', ℂ) →L[ℂ] ℓ²(Pointed B₀', ℂ)))
    (π' : MaxTensor ι D →⋆ₐ[ℂ] (ℓ²(γ, ℂ) →L[ℂ] ℓ²(γ, ℂ))) (x : MaxTensor ι D) :
    ‖π' x‖ ≤ ‖reindexHom e x‖ := by
  classical
  let Ω := {k : κ // k ∉ Set.range e} →₀ Pointed B₀'
  have _ : Nonempty Ω := ⟨0⟩
  let g : ι → (D →⋆ₐ[ℂ] (ℓ²(γ, ℂ) →L[ℂ] ℓ²(γ, ℂ))) := fun i ↦ π'.comp (includeCopy i)
  have hg (i₁ i₂ : ι) (hne : i₁ ≠ i₂) (a b : D) : Commute (g i₁ a) (g i₂ b) :=
    (commute_includeCopy hne a b).map π'
  let Φ : MaxTensor κ D →⋆ₐ[ℂ] (ℓ²(Ω × γ, ℂ) →L[ℂ] ℓ²(Ω × γ, ℂ)) :=
    liftMaxTensor (reindexBranch (e := e) π₀' g) fun _ _ hk a b ↦
      commute_reindexBranch π₀' g hg hk a b
  let Ψ_ι := (liftFactor (Equiv.refl (Ω × γ))).comp π'
  have hΦ_comp : Φ.comp (reindexHom e) = Ψ_ι := maxTensor_hom_ext fun i a ↦ by
    rw [StarAlgHom.comp_apply, reindexHom_includeCopy]
    dsimp only [Φ]
    rw [liftMaxTensor_includeCopy]
    dsimp only [reindexBranch]
    have hi : e i ∈ Set.range e := ⟨i, rfl⟩
    rw [dite_eq_left hi]; simp only [StarAlgHom.comp_apply, g, Ψ_ι, e.injective hi.choose_spec]
    rfl
  have hΦx : Φ (reindexHom e x) = Ψ_ι x := DFunLike.congr_fun hΦ_comp x
  calc ‖π' x‖ = ‖Ψ_ι x‖ := (norm_liftFactor (Equiv.refl (Ω × γ)) (π' x)).symm
    _ = ‖Φ (reindexHom e x)‖ := by rw [hΦx]
    _ ≤ ‖reindexHom e x‖ := StarAlgebra.norm_starHom_le_norm Φ _
end RestrictedGNSMachinery
section IsometricReindexing
variable {ι : Type v} {κ : Type w} {D : Type u} [CStarAlgebra D]
/-- **Isometricity of injective reindexing maps**: for every injective map `e : ι ↪ κ`, whenever
`Nonempty ι ∨ Nontrivial D` holds, `reindexHom e : MaxTensor ι D →⋆ₐ[ℂ] MaxTensor κ D` preserves
norms (`‖reindexHom e x‖ = ‖x‖`). -/
theorem norm_reindexHom (e : ι ↪ κ) (h : Nonempty ι ∨ Nontrivial D) (x : MaxTensor ι D) :
    ‖reindexHom e x‖ = ‖x‖ := by
  refine le_antisymm (StarAlgebra.norm_starHom_le_norm (reindexHom e) x) ?_
  rcases subsingleton_or_nontrivial (MaxTensor ι D) with _ | _
  · rw [Subsingleton.elim x 0, norm_zero]; exact norm_nonneg _
  have _ : Nontrivial D := by
    rcases h with ⟨⟨i₀⟩⟩ | hntD
    · exact ⟨⟨1, 0, fun h10 ↦ one_ne_zero (α := MaxTensor ι D)
        (by rw [← map_one (includeCopy (D := D) i₀), h10, map_zero])⟩⟩
    · exact hntD
  let _ : PartialOrder D := CStarAlgebra.spectralOrder D
  have _ : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D
  obtain ⟨σ, hσ⟩ := TauCeti.stateSpace_nonempty (A := D)
  let ω : D →ₚ[ℂ] ℂ := TauCeti.StateSpace.toPositiveLinearMap ⟨σ, hσ⟩
  obtain ⟨B₀', b₀, _⟩ := exists_pointed_hilbertBasis ω.gnsVector
    (ω.norm_gnsVector ((TauCeti.StateSpace.toPositiveLinearMap_apply ⟨σ, hσ⟩ 1).trans
      (TauCeti.map_one_of_mem_stateSpace hσ)))
  let π₀' := b₀.repr.conjStarAlgEquiv.toStarAlgHom.comp ω.gnsStarAlgHom
  obtain ⟨H, _, _, _, π, hπ⟩ := exists_unital_isometric_starAlgHom (MaxTensor ι D)
  obtain ⟨γ, bH, -⟩ := exists_hilbertBasis ℂ H
  let π' := bH.repr.conjStarAlgEquiv.toStarAlgHom.comp π
  have hπ' : ‖π' x‖ = ‖x‖ := by
    change ‖bH.repr.conjStarAlgEquiv (π x)‖ = ‖x‖
    rw [(StarAlgEquiv.isometry bH.repr.conjStarAlgEquiv).norm_map_of_map_zero (map_zero _),
      hπ.norm_map_of_map_zero (map_zero π)]
  exact hπ' ▸ norm_le_norm_reindexHom_of_reps e π₀' π' x
/-- Under `Nonempty ι ∨ Nontrivial D`, `reindexHom e` is an isometry. -/
theorem isometry_reindexHom (e : ι ↪ κ) (h : Nonempty ι ∨ Nontrivial D) :
    Isometry (reindexHom (D := D) e) :=
  AddMonoidHomClass.isometry_of_norm (reindexHom e) (norm_reindexHom e h)
/-- Under `Nonempty ι ∨ Nontrivial D`, `reindexHom e` is injective. -/
theorem injective_reindexHom (e : ι ↪ κ) (h : Nonempty ι ∨ Nontrivial D) :
    Function.Injective (reindexHom (D := D) e) := (isometry_reindexHom e h).injective
/-- Every canonical copy inclusion `includeCopy i : D →⋆ₐ[ℂ] MaxTensor ι D` is norm-preserving. -/
@[simp] theorem norm_includeCopy (i : ι) (d : D) : ‖includeCopy (D := D) i d‖ = ‖d‖ := by
  let emb : Unit ↪ ι := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hcomp : reindexHom emb ((maxTensorUnitEquiv D).symm d) = includeCopy i d := by
    rw [maxTensorUnitEquiv_symm_apply, reindexHom_includeCopy]; rfl
  rw [← hcomp, norm_reindexHom emb (Or.inl ⟨()⟩)]
  exact (StarAlgEquiv.isometry (maxTensorUnitEquiv D).symm).norm_map_of_map_zero (map_zero _) d
/-- Every canonical copy inclusion `includeCopy i : D →⋆ₐ[ℂ] MaxTensor ι D` is an isometry. -/
theorem isometry_includeCopy (i : ι) : Isometry (includeCopy (D := D) i) :=
  AddMonoidHomClass.isometry_of_norm (includeCopy i) (norm_includeCopy i)
/-- Every canonical copy inclusion `includeCopy i : D →⋆ₐ[ℂ] MaxTensor ι D` is injective. -/
theorem injective_includeCopy (i : ι) : Function.Injective (includeCopy (D := D) i) :=
  (isometry_includeCopy i).injective
/-- For `m ≤ n` with `0 < m ∨ Nontrivial D`, `castLeHom h` is norm-preserving. -/
theorem norm_castLeHom {m n : ℕ} (h : m ≤ n) (hm : 0 < m ∨ Nontrivial D)
    (x : MaxTensorPow D m) : ‖castLeHom h x‖ = ‖x‖ :=
  norm_reindexHom (Fin.castLEEmb h) (hm.imp (fun hpos ↦ ⟨⟨0, hpos⟩⟩) id) x
end IsometricReindexing

/-! ### 5. Symmetric Product States and Weak-* Continuity on `TauCeti.stateSpace D` -/
section ProductStates
section StateAux
variable {D : Type u} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D)
private def stateBasisIdx : Type u :=
  let ω := TauCeti.StateSpace.toPositiveLinearMap ⟨σ, hσ⟩
  (exists_pointed_hilbertBasis ω.gnsVector
    (ω.norm_gnsVector ((TauCeti.StateSpace.toPositiveLinearMap_apply ⟨σ, hσ⟩ 1).trans
      (TauCeti.map_one_of_mem_stateSpace hσ)))).choose
private def stateBasis :
    HilbertBasis (Pointed (stateBasisIdx σ hσ)) ℂ
      (TauCeti.StateSpace.toPositiveLinearMap ⟨σ, hσ⟩).GNS :=
  let ω := TauCeti.StateSpace.toPositiveLinearMap ⟨σ, hσ⟩
  (exists_pointed_hilbertBasis ω.gnsVector
    (ω.norm_gnsVector ((TauCeti.StateSpace.toPositiveLinearMap_apply ⟨σ, hσ⟩ 1).trans
      (TauCeti.map_one_of_mem_stateSpace hσ)))).choose_spec.choose
private lemma stateBasis_zero :
    stateBasis σ hσ 0 = (TauCeti.StateSpace.toPositiveLinearMap ⟨σ, hσ⟩).gnsVector :=
  let ω := TauCeti.StateSpace.toPositiveLinearMap ⟨σ, hσ⟩
  (exists_pointed_hilbertBasis ω.gnsVector
    (ω.norm_gnsVector ((TauCeti.StateSpace.toPositiveLinearMap_apply ⟨σ, hσ⟩ 1).trans
      (TauCeti.map_one_of_mem_stateSpace hσ)))).choose_spec.choose_spec
private def stateSiteOneRep :
    D →⋆ₐ[ℂ] (ℓ²(Pointed (stateBasisIdx σ hσ), ℂ) →L[ℂ] ℓ²(Pointed (stateBasisIdx σ hσ), ℂ)) :=
  (stateBasis σ hσ).repr.conjStarAlgEquiv.toStarAlgHom.comp
    (TauCeti.StateSpace.toPositiveLinearMap ⟨σ, hσ⟩).gnsStarAlgHom
private def productStateRep (ι : Type v) :
    MaxTensor ι D →⋆ₐ[ℂ]
      (ℓ²((ι →₀ Pointed (stateBasisIdx σ hσ)) × Unit, ℂ) →L[ℂ]
        ℓ²((ι →₀ Pointed (stateBasisIdx σ hσ)) × Unit, ℂ)) :=
  liftMaxTensor (fun i ↦ siteRep (γ := Unit) (stateSiteOneRep σ hσ) i) fun _ _ hij a b ↦
    commute_siteRep (γ := Unit) (stateSiteOneRep σ hσ) hij a b
@[simp] private lemma productStateRep_includeCopy {ι : Type v} (i : ι) (a : D) :
    productStateRep σ hσ ι (includeCopy i a) = siteRep (γ := Unit) (stateSiteOneRep σ hσ) i a :=
  liftMaxTensor_includeCopy _ _ i a
private def productStateVac (ι : Type v) :
    ℓ²((ι →₀ Pointed (stateBasisIdx σ hσ)) × Unit, ℂ) :=
  @l2Single ((ι →₀ Pointed (stateBasisIdx σ hσ)) × Unit) (Classical.decEq _) (0, ()) 1
private def productStatePLM (ι : Type v) : MaxTensor ι D →ₚ[ℂ] ℂ :=
  let vac := productStateVac σ hσ ι
  let Ψ := productStateRep σ hσ ι
  PositiveLinearMap.mk₀
    { toFun := fun x ↦ ⟪vac, Ψ x vac⟫_ℂ
      map_add' := fun _ _ ↦ by simp [map_add, inner_add_right]
      map_smul' := fun _ _ ↦ by simp [map_smul, inner_smul_right] }
    fun x hx ↦ by
      obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      change 0 ≤ ⟪vac, Ψ (star y * y) vac⟫_ℂ
      rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      change 0 ≤ ((‖Ψ y vac‖ : ℂ) ^ 2)
      rw [← Complex.ofReal_pow]
      exact Complex.zero_le_real.mpr (sq_nonneg _)
private lemma productStatePLM_apply {ι : Type v} (x : MaxTensor ι D) :
    productStatePLM σ hσ ι x =
      ⟪productStateVac σ hσ ι, productStateRep σ hσ ι x (productStateVac σ hσ ι)⟫_ℂ := rfl
end StateAux
/-- **Symmetric product state** $\Pi_\sigma^\iota \in K(D^{\otimes_{\max} \iota})$ associated with a
state $\sigma \in K(D)$, constructed as the vacuum vector state of the restricted GNS Hilbert tensor
product representation of `(D, σ)`. -/
def productState (ι : Type v) {D : Type u} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D) : WeakDual ℂ (MaxTensor ι D) :=
  (productStatePLM σ hσ ι).toWeakDual
/-- The $n$-fold symmetric product state $\Pi_\sigma^n \in K(D^{\otimes_{\max} n})$ associated with
$\sigma \in K(D)$. -/
abbrev productStatePow {D : Type u} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (n : ℕ) (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D) :
    WeakDual ℂ (MaxTensorPow D n) := productState (Fin n) σ hσ
section ProductStateAPI
variable {ι : Type v} {κ : Type w} {D : Type u} [CStarAlgebra D] [PartialOrder D]
  [StarOrderedRing D]
private lemma productStateVac_apply (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D)
    (m : ι →₀ Pointed (stateBasisIdx σ hσ)) :
    productStateVac σ hσ ι (m, ()) = @ite _ (m = 0) (Classical.propDecidable _) 1 0 := by
  let _ := Classical.decEq ((ι →₀ Pointed (stateBasisIdx σ hσ)) × Unit)
  have h : productStateVac σ hσ ι = lp.single 2 (0, ()) (1 : ℂ) := rfl
  rw [h, lp.coeFn_single, Pi.single_apply]
  by_cases hm : m = 0 <;> simp [hm]
private lemma inner_productStateVac_apply (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D)
    (w : ℓ²((ι →₀ Pointed (stateBasisIdx σ hσ)) × Unit, ℂ)) :
    ⟪productStateVac σ hσ ι, w⟫_ℂ = w (0, ()) := by
  let _ := Classical.decEq ((ι →₀ Pointed (stateBasisIdx σ hσ)) × Unit)
  have h1 : ⟪(1 : ℂ), w (0, ())⟫_ℂ = w (0, ()) := by simp
  exact (lp.inner_single_left (0, ()) (1 : ℂ) w).trans h1
/-- `productState ι σ hσ` belongs to `TauCeti.stateSpace (MaxTensor ι D)`. -/
theorem productState_mem_stateSpace (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D) :
    productState ι σ hσ ∈ TauCeti.stateSpace (MaxTensor ι D) := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨fun x hx ↦ (productStatePLM σ hσ ι).map_nonneg hx, ?_⟩
  change productStatePLM σ hσ ι 1 = 1
  rw [productStatePLM_apply, map_one, one_apply_eq_self, inner_productStateVac_apply,
    productStateVac_apply]
  simp
/-- **Factorization of `productState` on elementary finite-support products**:
$\Pi_\sigma^\iota\bigl(\prod_{i \in s} \iota_i(a_i)\bigr) = \prod_{i \in s} \sigma(a_i)$. -/
theorem productState_prod_includeCopy (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D)
    (s : Finset ι) (a : ι → D) :
    productState ι σ hσ (prodIncludeCopy s a) = ∏ i ∈ s, σ (a i) := by
  classical
  let ω := TauCeti.StateSpace.toPositiveLinearMap ⟨σ, hσ⟩
  let B₀' := stateBasisIdx σ hσ
  let b₀ := stateBasis σ hσ
  let π₀' := stateSiteOneRep σ hσ
  let Ψ := productStateRep σ hσ ι
  let vac := productStateVac σ hσ ι
  have hπ₀_zero (d : D) : π₀' d (l2Single (0 : Pointed B₀') 1) (0 : Pointed B₀') = σ d := by
    have h1 : π₀' d (l2Single (0 : Pointed B₀') 1) =
        b₀.repr (ω.gnsStarAlgHom d ω.gnsVector) := by
      change b₀.repr (ω.gnsStarAlgHom d (b₀.repr.symm (lp.single 2 0 1))) = _
      rw [b₀.repr_symm_single, stateBasis_zero]
    rw [h1, b₀.repr_apply_apply, stateBasis_zero,
      show ω.gnsStarAlgHom d ω.gnsVector = (ω.toPreGNS d : ω.GNS) from
        ω.gnsNonUnitalStarAlgHom_apply_gnsVector d,
      PositiveLinearMap.inner_gnsVector_coe]
    exact TauCeti.StateSpace.toPositiveLinearMap_apply ⟨σ, hσ⟩ d
  have hind (t : Finset ι) :
      (∀ m : ι →₀ Pointed B₀', ¬ (m.support ⊆ t) → Ψ (prodIncludeCopy t a) vac (m, ()) = 0) ∧
        Ψ (prodIncludeCopy t a) vac (0, ()) = ∏ i ∈ t, σ (a i) := by
    induction t using Finset.cons_induction with
    | empty =>
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · rw [prodIncludeCopy_empty, map_one, one_apply_eq_self, productStateVac_apply]
        have hm0 : m ≠ 0 := fun h0 ↦ hm (by simp [h0])
        simp [hm0]
      · rw [prodIncludeCopy_empty, map_one, one_apply_eq_self, Finset.prod_empty,
          productStateVac_apply]
        simp
    | cons i t hi ih =>
      rcases ih with ⟨ih_supp, ih_val⟩
      let v := Ψ (prodIncludeCopy t a) vac
      have hΨ_cons : Ψ (prodIncludeCopy (t.cons i hi) a) vac =
          siteRep (γ := Unit) π₀' i (a i) v := by
        rw [prodIncludeCopy_cons, map_mul, mul_apply_eq_comp]
        exact congrArg (fun T : _ →L[ℂ] _ ↦ T v) (productStateRep_includeCopy σ hσ i (a i))
      rw [hΨ_cons]
      refine ⟨fun m' hm' ↦ ?_, ?_⟩
      · change liftFactor (siteSplitEquiv i) (π₀' (a i)) v (m', ()) = 0
        rw [liftFactor_apply]
        have hslice0 : lpCurry _ _ (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ (siteSplitEquiv i) v)
            (siteSplitEquiv i (m', ())).1 = 0 := by
          ext b; rw [lpCurry_apply, LinearIsometryEquiv.lpCongrLeft_apply]
          change v ((splitFinsuppAt i).symm (m'.subtypeDomain (· ≠ i), b), ()) = 0
          refine ih_supp _ fun hsub ↦ hm' fun k hk ↦ ?_
          by_cases hki : k = i
          · exact hki ▸ Finset.mem_cons_self i t
          · refine Finset.mem_cons_of_mem (hsub ?_)
            rw [Finsupp.mem_support_iff, splitFinsuppAt_symm_apply_ne i _ hki,
              Finsupp.subtypeDomain_apply]
            exact Finsupp.mem_support_iff.mp hk
        rw [hslice0, map_zero]; rfl
      · rw [Finset.prod_cons, ← ih_val]
        change liftFactor (siteSplitEquiv i) (π₀' (a i)) v (0, ()) = σ (a i) * v (0, ())
        rw [liftFactor_apply]
        have hslice_zero : lpCurry _ _ (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ (siteSplitEquiv i) v)
            (siteSplitEquiv i ((0 : ι →₀ Pointed B₀'), ())).1 =
            v (0, ()) • l2Single (0 : Pointed B₀') 1 := by
          ext b; rw [lpCurry_apply, LinearIsometryEquiv.lpCongrLeft_apply]
          change v ((splitFinsuppAt i).symm (0, b), ()) =
            (v (0, ()) • l2Single (0 : Pointed B₀') 1) b
          by_cases hb : b = 0
          · subst hb; simp [l2Single]
          · have hzero : v ((splitFinsuppAt i).symm (0, b), ()) = 0 := ih_supp _ fun hsub ↦
              hi (hsub (by rw [Finsupp.mem_support_iff, splitFinsuppAt_symm_apply_self]; exact hb))
            rw [hzero, l2Single, FunLike.coe_smul, Pi.smul_apply, lp.coeFn_single,
              Pi.single_eq_of_ne hb, smul_zero]
        have hsnd : (siteSplitEquiv i ((0 : ι →₀ Pointed B₀'), ())).2 = (0 : Pointed B₀') := rfl
        rw [hslice_zero, hsnd, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          hπ₀_zero (a i), mul_comm]
  change productStatePLM σ hσ ι (prodIncludeCopy s a) = _
  rw [productStatePLM_apply, inner_productStateVac_apply]
  exact (hind s).2
@[simp, grind =] theorem productState_includeCopy (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D)
    (i : ι) (a : D) : productState ι σ hσ (includeCopy i a) = σ a := by
  simpa using productState_prod_includeCopy (ι := ι) σ hσ {i} (fun _ ↦ a)
/-- Uniqueness of `productState`: any weak-* continuous linear functional agreeing with
$\prod_{i \in s} \sigma(a_i)$ on all elementary finite-support products equals
`productState ι σ hσ`. -/
theorem eq_productState_of_forall_prodIncludeCopy (σ : WeakDual ℂ D)
    (hσ : σ ∈ TauCeti.stateSpace D) {φ : WeakDual ℂ (MaxTensor ι D)}
    (hφ : ∀ (s : Finset ι) (a : ι → D), φ (prodIncludeCopy s a) = ∏ i ∈ s, σ (a i)) :
    φ = productState ι σ hσ := by
  have heq_clm : toStrongDual φ = toStrongDual (productState ι σ hσ) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hclosed : IsClosed {y : MaxTensor ι D |
        toStrongDual φ y = toStrongDual (productState ι σ hσ) y} :=
      isClosed_eq (toStrongDual φ).continuous (toStrongDual (productState ι σ hσ)).continuous
    let E := LinearMap.eqLocus (toStrongDual φ).toLinearMap
      (toStrongDual (productState ι σ hσ)).toLinearMap
    have hsub : (Submodule.span ℂ
        {z : MaxTensor ι D | ∃ (s : Finset ι) (a : ι → D), z = prodIncludeCopy s a} :
          Set (MaxTensor ι D)) ⊆ (E : Set (MaxTensor ι D)) :=
      Submodule.span_le (p := E).mpr (by
        rintro _ ⟨s, a, rfl⟩
        exact (hφ s a).trans (productState_prod_includeCopy σ hσ s a).symm)
    exact closure_minimal hsub hclosed (dense_span_prodIncludeCopy x)
  exact DFunLike.ext _ _ fun x ↦ DFunLike.congr_fun heq_clm x
/-- Invariance of symmetric product states along any injective reindexing map `e : ι ↪ κ`. -/
@[simp] theorem productState_reindexHom (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D)
    (e : ι ↪ κ) (x : MaxTensor ι D) :
    productState κ σ hσ (reindexHom e x) = productState ι σ hσ x := by
  classical
  let φ := TauCeti.pullbackFunctional (MaxTensor ι D) (reindexHom e) (productState κ σ hσ)
  suffices h : φ = productState ι σ hσ by simpa [φ] using DFunLike.congr_fun h x
  refine eq_productState_of_forall_prodIncludeCopy σ hσ fun s a ↦ ?_
  let b : κ → D := fun k ↦ if hk : k ∈ Set.range e then a hk.choose else 1
  have hbe : b ∘ e = a := by
    ext i; dsimp [b]; have hi : e i ∈ Set.range e := ⟨i, rfl⟩
    rw [dite_eq_left hi, e.injective hi.choose_spec]
  rw [show φ (prodIncludeCopy s a) = productState κ σ hσ (reindexHom e (prodIncludeCopy s a)) from
    TauCeti.pullbackFunctional_apply _ _ _, ← hbe, reindexHom_prodIncludeCopy,
    productState_prod_includeCopy, Finset.prod_map]
  rfl
/-- Invariance of symmetric product states along any bijective reindexing `e : ι ≃ κ`. -/
@[simp] theorem productState_reindexEquiv (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D)
    (e : ι ≃ κ) (x : MaxTensor ι D) :
    productState κ σ hσ (reindexEquiv e x) = productState ι σ hσ x :=
  productState_reindexHom σ hσ e.toEmbedding x
/-- Permutation invariance of `productStatePow n σ hσ` under $S_n$. -/
@[simp] theorem productState_permAut {n : ℕ} (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D)
    (π : Equiv.Perm (Fin n)) (x : MaxTensorPow D n) :
    productStatePow n σ hσ (permAut π x) = productStatePow n σ hσ x :=
  productState_reindexEquiv σ hσ π x
/-- **Weak-* continuity of symmetric product state evaluation**: for every fixed
`x : MaxTensor ι D`, `σ ↦ productState ι σ.1 σ.2 x` is continuous on `TauCeti.stateSpace D`. -/
theorem continuous_productState_eval (x : MaxTensor ι D) :
    Continuous (fun σ : TauCeti.stateSpace D ↦ productState ι σ.val σ.property x) := by
  let F : MaxTensor ι D → TauCeti.stateSpace D → ℂ := fun y σ ↦ productState ι σ.val σ.property y
  have hclosed : IsClosed {y : MaxTensor ι D | Continuous (F y)} := by
    rw [isClosed_iff_nhds]; intro y hy; rw [Set.mem_ofPred_eq, continuous_iff_continuousAt]
    intro σ₀; rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]; intro ε hε
    obtain ⟨z, hz_ball, hz_cont⟩ := hy (Metric.ball y (ε / 3))
      (Metric.ball_mem_nhds y (by positivity))
    have hyz : ‖y - z‖ < ε / 3 := by simpa [dist_eq_norm] using Metric.mem_ball'.mp hz_ball
    have hdiff (σ : TauCeti.stateSpace D) : dist (F y σ) (F z σ) < ε / 3 := by
      rw [dist_eq_norm, show F y σ - F z σ = productState ι σ.val σ.property (y - z) from
        ((toStrongDual (productState ι σ.val σ.property)).map_sub y z).symm]
      exact (TauCeti.norm_apply_le_of_mem_stateSpace
        (productState_mem_stateSpace σ.val σ.property) (y - z)).trans_lt hyz
    refine (Metric.nhds_basis_ball.tendsto_right_iff.mp (hz_cont.continuousAt (x := σ₀))
      (ε / 3) (by positivity)).mono fun σ hσ_dist ↦ ?_
    rw [Metric.mem_ball] at hσ_dist ⊢
    have h0 : dist (F z σ₀) (F y σ₀) < ε / 3 := by rw [dist_comm]; exact hdiff σ₀
    linarith [dist_triangle4 (F y σ) (F z σ) (F z σ₀) (F y σ₀), hdiff σ]
  let M : Submodule ℂ (MaxTensor ι D) :=
    { carrier := {w | Continuous (F w)}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, show F 0 = 0 from funext fun σ ↦ (toStrongDual _).map_zero]
        exact continuous_const
      add_mem' := fun {w₁ w₂} h₁ h₂ ↦ by
        rw [Set.mem_ofPred_eq, show F (w₁ + w₂) = fun σ ↦ F w₁ σ + F w₂ σ from
          funext fun σ ↦ (toStrongDual _).map_add w₁ w₂]
        exact h₁.add h₂
      smul_mem' := fun c {w} hw ↦ by
        rw [Set.mem_ofPred_eq, show F (c • w) = fun σ ↦ c • F w σ from
          funext fun σ ↦ (toStrongDual _).map_smul c w]
        exact hw.const_smul c }
  have hsub : (Submodule.span ℂ
      {z : MaxTensor ι D | ∃ (s : Finset ι) (a : ι → D), z = prodIncludeCopy s a} :
        Set (MaxTensor ι D)) ⊆ (M : Set (MaxTensor ι D)) := by
    refine Submodule.span_le (p := M).mpr ?_
    rintro _ ⟨s, a, rfl⟩
    change Continuous (fun σ : TauCeti.stateSpace D ↦ productState ι σ.val σ.property
        (prodIncludeCopy s a))
    rw [show (fun σ : TauCeti.stateSpace D ↦ productState ι σ.val σ.property
        (prodIncludeCopy s a)) =
        fun σ ↦ ∏ i ∈ s, σ.val
            (a i) from funext fun σ ↦ productState_prod_includeCopy σ.val σ.property s a]
    exact continuous_finsetProd s fun i _ ↦ continuous_eval continuous_subtypeVal (a i)
  exact closure_minimal hsub hclosed (dense_span_prodIncludeCopy x)
/-- Bundled continuous map $\sigma \mapsto \Pi_\sigma^\iota(x)$ in `C(TauCeti.stateSpace D, ℂ)`. -/
@[expose] def productStateEvalContinuousMap (x : MaxTensor ι D) : C(TauCeti.stateSpace D, ℂ) where
  toFun σ := productState ι σ.val σ.property x
  continuous_toFun := continuous_productState_eval x
@[simp, grind =] theorem productStateEvalContinuousMap_apply (x : MaxTensor ι D)
    (σ : TauCeti.stateSpace D) :
    productStateEvalContinuousMap x σ = productState ι σ.val σ.property x := rfl
end ProductStateAPI
end ProductStates

/-! ### 6. Preservation of Separability -/
section Separability
private lemma separableSpace_of_commuting_copies {ι : Type v} {D : Type u} {A : Type*}
    [CStarAlgebra D] [CStarAlgebra A] [Countable ι] [SeparableSpace D]
    (inc : ι → (D →⋆ₐ[ℂ] A))
    (hcomm : ∀ i j, i ≠ j → ∀ a b, Commute (inc i a) (inc j b))
    (hdense : Dense (Submodule.span ℂ
      {x : A | ∃ (s : Finset ι) (a : ι → D),
        x = s.noncommProd (fun i ↦ inc i (a i)) fun _ _ _ _ hij ↦ hcomm _ _ hij _ _} : Set A)) :
    SeparableSpace A := by
  classical
  let prodElem (s : Finset ι) (a : ι → D) : A :=
    s.noncommProd (fun i ↦ inc i (a i)) fun _ _ _ _ hij ↦ hcomm _ _ hij _ _
  have hcons (s : Finset ι) (i : ι) (hi : i ∉ s) (a : ι → D) :
      prodElem (s.cons i hi) a = inc i (a i) * prodElem s a :=
    Finset.noncommProd_cons s i (fun j ↦ inc j (a j)) hi _
  have hcongr {s₁ s₂ : Finset ι} (hs : s₁ = s₂) {a b : ι → D} (hab : ∀ k ∈ s₂, a k = b k) :
      prodElem s₁ a = prodElem s₂ b :=
    Finset.noncommProd_congr hs (fun k hk ↦ congrArg (inc k) (hab k hk)) _
  let P : Set A := {x : A | ∃ (s : Finset ι) (a : ι → D), x = prodElem s a}
  let prodOn (s : Finset ι) (g : s → D) : A :=
    prodElem s (fun i ↦ if hi : i ∈ s then g ⟨i, hi⟩ else 1)
  have hcont_prodOn (s : Finset ι) : Continuous (prodOn s) := by
    induction s using Finset.cons_induction with
    | empty =>
      rw [show prodOn ∅ = fun _ ↦ 1 from funext fun _ ↦ rfl]
      exact continuous_const
    | cons i s hi ih =>
      have hstep : prodOn (s.cons i hi) = fun g ↦
          inc i (g ⟨i, Finset.mem_cons_self i s⟩) *
            prodOn s (fun j ↦ g ⟨j.val, Finset.mem_cons_of_mem j.property⟩) := by
        ext g
        simp only [prodOn, hcons, Finset.mem_cons_self, ↓reduceDIte]
        congr 1
        exact hcongr rfl fun k hk ↦ by simp [hk]
      rw [hstep]
      have hc₁ : Continuous (fun g : s.cons i hi → D ↦
          inc i (g ⟨i, Finset.mem_cons_self i s⟩)) :=
        (StarAlgebra.continuous_starHom (inc i)).comp
          (continuous_apply (A := fun _ : s.cons i hi ↦ D) ⟨i, Finset.mem_cons_self i s⟩)
      have hc₂ : Continuous (fun g : s.cons i hi → D ↦
          prodOn s (fun j ↦ g ⟨j.val, Finset.mem_cons_of_mem j.property⟩)) :=
        ih.comp (continuous_pi fun j : s ↦
          continuous_apply (A :=
              fun _ : s.cons i hi ↦ D) ⟨j.val, Finset.mem_cons_of_mem j.property⟩)
      exact hc₁.mul hc₂
  have hP_eq : P = ⋃ s : Finset ι, Set.range (prodOn s) := by
    ext x; simp only [P, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range]
    refine ⟨fun ⟨s, a, h⟩ ↦ ⟨s, fun j ↦ a j.val, ?_⟩,
      fun ⟨s, g, h⟩ ↦ ⟨s, fun i ↦ if hi : i ∈ s then g ⟨i, hi⟩ else 1, h.symm⟩⟩
    exact (hcongr rfl fun _ hk ↦ by simp [hk]).trans h.symm
  have hsep_P : IsSeparable P := by
    rw [hP_eq]; exact .iUnion fun s ↦ isSeparable_range (hcont_prodOn s)
  refine isSeparable_univ_iff.mp ?_
  rw [← hdense.closure_eq]
  exact (hsep_P.span (R := ℂ)).closure
/-- **Preservation of separability**: when `ι` is countable and `D` is norm-separable,
`MaxTensor ι D` is norm-separable. -/
instance instSeparableSpaceMaxTensor (ι : Type v) (D : Type u) [CStarAlgebra D] [Countable ι]
    [SeparableSpace D] : SeparableSpace (MaxTensor ι D) :=
  separableSpace_of_commuting_copies (includeCopy (ι := ι) (D := D))
    (fun _ _ hij ↦ commute_includeCopy hij) dense_span_prodIncludeCopy
end Separability
end CStarAlgebra

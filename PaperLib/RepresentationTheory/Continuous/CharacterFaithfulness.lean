module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.RepresentationTheory.Continuous.Character

/-!
# Character Faithfulness, Hilbert–Schmidt Displacement, and Unitary Matrix Bridges

This module develops character faithfulness, Hilbert–Schmidt displacement trace identities, and the
canonical bridge between norm-continuous unitary representations on $\ell^2(d, \mathbb{C})$ and
continuous homomorphisms into $\mathrm{U}_d(\mathbb{C})$.

1. **Faithful characters and Hilbert–Schmidt displacement** (`ContRepresentation`):
   On a finite-dimensional inner product space $V$ over $\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$
   carrying a unitary representation $\pi : G \to \mathcal{B}(V)$, the squared displacement along a
   finite orthonormal basis $(e_i)_{i \in \iota}$ satisfies
   $\sum_{i \in \iota} \|\pi(g) e_i - e_i\|^2 = 2\,\mathrm{Re}(\chi_\pi(1) - \chi_\pi(g)) =
   2(\dim_{\mathbb{k}} V - \mathrm{Re}\,\chi_\pi(g))$, identifying $\ker \pi$ with
   $\{g \in G \mid \chi_\pi(g) = \chi_\pi(1)\}$ and injectivity of $\pi$ with
   `ContRepresentation.IsFaithfulCharacter`.
2. **Unitary matrix group equivalence**:
   `ContRepresentation.unitaryMatrixHomEquiv` establishes a canonical bijection between bundled
   norm-continuous unitary representations on `EuclideanSpace ℂ d` and
   `G →ₜ* Matrix.unitaryGroup d ℂ`, matching standard-basis inner products with matrix entries.
3. **Domain-authentic witnesses**:
   Positive and negative witnesses on `Circle` (`circleStdRep` vs constant character) and
   `Multiplicative ℝ` (`realExpScaleRep` continuous yet non-unitary).

## Main declarations

* `ContRepresentation.IsFaithfulCharacter`, `ContRepresentation.isFaithfulCharacter_iff`:
  faithful character predicate on monoids and groups.
* `ContRepresentation.IsUnitary.sum_norm_apply_sub_self_sq_eq_two_re_sub`,
  `ContRepresentation.IsUnitary.sum_norm_apply_sub_self_sq_eq_two_finrank_sub_re`,
  `ContRepresentation.IsUnitary.sum_norm_apply_sub_self_sq_eq_two_re_character_sub`,
  `ContRepresentation.IsUnitary.sum_norm_apply_sub_self_sq_eq_two_finrank_sub_re_character`:
  Hilbert–Schmidt displacement trace identities.
* `ContRepresentation.IsUnitary.apply_eq_one_iff_character_eq_one`,
  `ContRepresentation.IsUnitary.apply_eq_one_iff_re_character_eq_finrank`,
  `ContRepresentation.IsUnitary.ker_eq_setOf_character_eq_one`,
  `ContRepresentation.IsUnitary.injective_iff_isFaithfulCharacter`:
  kernel and faithfulness characterizations via characters.
* `ContRepresentation.ofUnitaryMatrixHom`, `ContRepresentation.toUnitaryMatrixHom`,
  `ContRepresentation.unitaryMatrixHomEquiv`,
  `ContRepresentation.inner_basisFun_ofUnitaryMatrixHom`,
  `ContRepresentation.matrixCoeff_ofUnitaryMatrixHom_basisFun`: canonical equivalence between
  norm-continuous unitary representations on `EuclideanSpace ℂ d` and
  `G →ₜ* Matrix.unitaryGroup d ℂ`.
* `ContRepresentation.circleStdRep`, `ContRepresentation.realExpScaleRep`: positive and negative
  witnesses for character faithfulness and unitarity.
-/

public section

open scoped InnerProductSpace Matrix

namespace ContRepresentation

section FaithfulCharacter

variable {G α : Type*} [One G]

/-- A function `χ : G → α` on a carrier with identity `1` is a *faithful character* if `χ g = χ
1` implies `g = 1` for every `g : G`. -/
def IsFaithfulCharacter (χ : G → α) : Prop :=
  ∀ g : G, χ g = χ 1 → g = 1

/-- Definitional unfolding of `ContRepresentation.IsFaithfulCharacter`. -/
@[simp, grind =] theorem isFaithfulCharacter_iff {χ : G → α} :
    IsFaithfulCharacter χ ↔ ∀ g : G, χ g = χ 1 → g = 1 := Iff.rfl

/-- Any injective function on a carrier with `1` is a faithful character. -/
theorem IsFaithfulCharacter.of_injective {χ : G → α} (hχ : Function.Injective χ) :
    IsFaithfulCharacter χ :=
  fun _ hg ↦ hχ hg

/-- Postcomposing a faithful character with an injective map preserves faithfulness. -/
theorem IsFaithfulCharacter.comp_injective {β : Type*} {χ : G → α}
    (hχ : IsFaithfulCharacter χ) {f : α → β} (hf : Function.Injective f) :
    IsFaithfulCharacter (f ∘ χ) :=
  fun g hg ↦ hχ g (hf hg)

end FaithfulCharacter

section DisplacementAndKernel

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

private lemma toRepresentation_character_eq_sum_inner {ι : Type*} [Fintype ι]
    (π : ContRepresentation 𝕜 G V) (e : OrthonormalBasis ι 𝕜 V) (g : G) :
    π.toRepresentation.character g = ∑ i : ι, ⟪e i, π g (e i)⟫_𝕜 :=
  LinearMap.trace_eq_sum_inner (π g : V →ₗ[𝕜] V) e

namespace IsUnitary

/-- **Hilbert–Schmidt character displacement identity**: for a unitary representation `π` and any
finite orthonormal basis `e` of `V`, `∑ i, ‖π g (e i) - e i‖ ^ 2 = 2 * RCLike.re
(π.toRepresentation.character 1 - π.toRepresentation.character g)`. -/
theorem sum_norm_apply_sub_self_sq_eq_two_re_sub {ι : Type*} [Fintype ι]
    {π : ContRepresentation 𝕜 G V} (hπ : π.IsUnitary) (e : OrthonormalBasis ι 𝕜 V) (g : G) :
    ∑ i : ι, ‖π g (e i) - e i‖ ^ 2 =
      2 * RCLike.re (π.toRepresentation.character 1 - π.toRepresentation.character g) := by
  have h1 : π.toRepresentation.character 1 = ∑ _i : ι, (1 : 𝕜) := by
    rw [toRepresentation_character_eq_sum_inner π e 1]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
  rw [h1, toRepresentation_character_eq_sum_inner π e g, ← Finset.sum_sub_distrib,
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_sub_rev, _root_.norm_sub_sq (𝕜 := 𝕜), hπ.norm_map, e.orthonormal.1 i, map_sub,
    RCLike.one_re]
  ring

/-- **Hilbert–Schmidt character displacement identity in terms of dimension**: for a unitary
representation `π` on a finite-dimensional inner product space `V` with finite orthonormal basis
`e`, `∑ i, ‖π g (e i) - e i‖ ^ 2 = 2 * ((Module.finrank 𝕜 V : ℝ) - RCLike.re
(π.toRepresentation.character g))`. -/
theorem sum_norm_apply_sub_self_sq_eq_two_finrank_sub_re {ι : Type*} [Fintype ι]
    [FiniteDimensional 𝕜 V] {π : ContRepresentation 𝕜 G V} (hπ : π.IsUnitary)
    (e : OrthonormalBasis ι 𝕜 V) (g : G) :
    ∑ i : ι, ‖π g (e i) - e i‖ ^ 2 =
      2 * ((Module.finrank 𝕜 V : ℝ) - RCLike.re (π.toRepresentation.character g)) := by
  rw [hπ.sum_norm_apply_sub_self_sq_eq_two_re_sub e g, Representation.char_one, map_sub,
    RCLike.natCast_re]

/-- Continuous-character version of the Hilbert–Schmidt displacement identity. -/
theorem sum_norm_apply_sub_self_sq_eq_two_re_character_sub {ι : Type*} [Fintype ι]
    [TopologicalSpace G] [FiniteDimensional 𝕜 V] {π : ContRepresentation 𝕜 G V}
    (hπ : π.IsUnitary) (hcont : Continuous π) (e : OrthonormalBasis ι 𝕜 V) (g : G) :
    ∑ i : ι, ‖π g (e i) - e i‖ ^ 2 =
      2 * RCLike.re (π.character hcont 1 - π.character hcont g) := by
  rw [congrFun (coe_character π hcont) 1, congrFun (coe_character π hcont) g]
  exact hπ.sum_norm_apply_sub_self_sq_eq_two_re_sub e g

/-- Continuous-character dimension version of the Hilbert–Schmidt displacement identity. -/
theorem sum_norm_apply_sub_self_sq_eq_two_finrank_sub_re_character {ι : Type*} [Fintype ι]
    [TopologicalSpace G] [FiniteDimensional 𝕜 V] {π : ContRepresentation 𝕜 G V}
    (hπ : π.IsUnitary) (hcont : Continuous π) (e : OrthonormalBasis ι 𝕜 V) (g : G) :
    ∑ i : ι, ‖π g (e i) - e i‖ ^ 2 =
      2 * ((Module.finrank 𝕜 V : ℝ) - RCLike.re (π.character hcont g)) := by
  rw [congrFun (coe_character π hcont) g]
  exact hπ.sum_norm_apply_sub_self_sq_eq_two_finrank_sub_re e g

/-- For a unitary representation `π` on a finite-dimensional inner product space `V`, an element
`g : G` acts as the identity if and only if the real part of its character attains `finrank 𝕜 V`. -/
theorem apply_eq_one_iff_re_character_eq_finrank [FiniteDimensional 𝕜 V]
    {π : ContRepresentation 𝕜 G V} (hπ : π.IsUnitary) (g : G) :
    π g = 1 ↔ RCLike.re (π.toRepresentation.character g) = (Module.finrank 𝕜 V : ℝ) := by
  let e := stdOrthonormalBasis 𝕜 V
  refine ⟨fun hg ↦ ?_, fun hre ↦ ?_⟩
  · have h1 : π g = π 1 := hg.trans (map_one π).symm
    have htr : π.toRepresentation.character g = π.toRepresentation.character 1 := by
      rw [toRepresentation_character_eq_sum_inner π e g,
        toRepresentation_character_eq_sum_inner π e 1, h1]
    rw [htr, Representation.char_one, RCLike.natCast_re]
  · have hsum : ∑ i, ‖π g (e i) - e i‖ ^ 2 = 0 := by
      rw [hπ.sum_norm_apply_sub_self_sq_eq_two_finrank_sub_re e g, hre, sub_self, mul_zero]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum
    refine ContinuousLinearMap.coe_injective (e.toBasis.ext fun i ↦ ?_)
    have hi : ‖π g (e i) - e i‖ = 0 := sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
    simpa [OrthonormalBasis.coe_toBasis] using sub_eq_zero.mp (norm_eq_zero.mp hi)

/-- For a unitary representation `π` on a finite-dimensional inner product space `V`, an element
`g : G` acts as the identity if and only if `π.toRepresentation.character g =
π.toRepresentation.character 1`. -/
theorem apply_eq_one_iff_character_eq_one [FiniteDimensional 𝕜 V]
    {π : ContRepresentation 𝕜 G V} (hπ : π.IsUnitary) (g : G) :
    π g = 1 ↔ π.toRepresentation.character g = π.toRepresentation.character 1 := by
  refine ⟨fun hg ↦ ?_, fun hchar ↦ (hπ.apply_eq_one_iff_re_character_eq_finrank g).mpr ?_⟩
  · let e := stdOrthonormalBasis 𝕜 V
    rw [toRepresentation_character_eq_sum_inner π e g,
      toRepresentation_character_eq_sum_inner π e 1, hg.trans (map_one π).symm]
  · rw [hchar, Representation.char_one, RCLike.natCast_re]

/-- Continuous-character version of `apply_eq_one_iff_character_eq_one`. -/
theorem apply_eq_one_iff_contCharacter_eq_one [TopologicalSpace G] [FiniteDimensional 𝕜 V]
    {π : ContRepresentation 𝕜 G V} (hπ : π.IsUnitary) (hcont : Continuous π) (g : G) :
    π g = 1 ↔ π.character hcont g = π.character hcont 1 := by
  rw [congrFun (coe_character π hcont) g, congrFun (coe_character π hcont) 1]
  exact hπ.apply_eq_one_iff_character_eq_one g

end IsUnitary

end DisplacementAndKernel

section GroupKernelFaithfulness

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

namespace IsUnitary

/-- On a group `G`, the set `{g : G | χ_π(g) = χ_π(1)}` coincides with the kernel of `π`. -/
theorem ker_eq_setOf_character_eq_one {π : ContRepresentation 𝕜 G V} (hπ : π.IsUnitary) :
    {g : G | π.toRepresentation.character g = π.toRepresentation.character 1} =
      (π.toMonoidHom.ker : Set G) := by
  ext g; exact (hπ.apply_eq_one_iff_character_eq_one g).symm

/-- Continuous-character version of `ker_eq_setOf_character_eq_one`. -/
theorem ker_eq_setOf_contCharacter_eq_one [TopologicalSpace G] {π : ContRepresentation 𝕜 G V}
    (hπ : π.IsUnitary) (hcont : Continuous π) :
    {g : G | π.character hcont g = π.character hcont 1} = (π.toMonoidHom.ker : Set G) := by
  ext g
  exact (hπ.apply_eq_one_iff_contCharacter_eq_one hcont g).symm

/-- A finite-dimensional unitary group representation `π` is injective if and only if its
character is a faithful character. -/
theorem injective_iff_isFaithfulCharacter {π : ContRepresentation 𝕜 G V} (hπ : π.IsUnitary) :
    Function.Injective π ↔ IsFaithfulCharacter π.toRepresentation.character := by
  have hinj : Function.Injective π ↔ Function.Injective π.toMonoidHom :=
    ⟨fun h _ _ hab ↦ h hab, fun h _ _ hab ↦ h hab⟩
  rw [hinj, ← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall, isFaithfulCharacter_iff]
  exact forall_congr' fun g ↦ by
    rw [MonoidHom.mem_ker, ContRepresentation.toMonoidHom_apply,
      hπ.apply_eq_one_iff_character_eq_one g]

/-- Continuous-character version of `injective_iff_isFaithfulCharacter`. -/
theorem injective_iff_isFaithfulContCharacter [TopologicalSpace G] {π : ContRepresentation 𝕜 G V}
    (hπ : π.IsUnitary) (hcont : Continuous π) :
    Function.Injective π ↔ IsFaithfulCharacter (π.character hcont) := by
  rw [coe_character π hcont]
  exact hπ.injective_iff_isFaithfulCharacter

end IsUnitary

end GroupKernelFaithfulness

section UnitaryMatrixBridge

variable {G d : Type*} [Group G] [TopologicalSpace G] [Fintype d] [DecidableEq d]

private noncomputable def toEuclideanContinuousLinearEquiv :
    Matrix d d ℂ ≃L[ℂ] (EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d) :=
  (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv

omit [TopologicalSpace G] in
private lemma toEuclideanCLM_symm_mem_unitaryGroup
    {π : ContRepresentation ℂ G (EuclideanSpace ℂ d)} (hunit : π.IsUnitary) (g : G) :
    (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ)).symm (π g) ∈ Matrix.unitaryGroup d ℂ := by
  have hmem := (Unitary.mem_iff).mp (hunit.mem_unitary g)
  rw [Unitary.mem_iff]
  exact ⟨by rw [← map_star, ← map_mul, hmem.1, map_one],
    by rw [← map_star, ← map_mul, hmem.2, map_one]⟩

/-- The norm-continuous unitary representation of `G` on `EuclideanSpace ℂ d` induced by a
continuous homomorphism `φ : G →ₜ* Matrix.unitaryGroup d ℂ` via matrix-vector multiplication. -/
noncomputable def ofUnitaryMatrixHom (φ : G →ₜ* Matrix.unitaryGroup d ℂ) :
    ContRepresentation ℂ G (EuclideanSpace ℂ d) :=
  .ofMonoidHom
    { toFun g := Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) (φ g : Matrix d d ℂ)
      map_one' := by simp [ContinuousLinearMap.one_def]
      map_mul' g h := by simp [ContinuousLinearMap.mul_def] }

/-- Definitional unfolding of `ContRepresentation.ofUnitaryMatrixHom`. -/
theorem ofUnitaryMatrixHom_def (φ : G →ₜ* Matrix.unitaryGroup d ℂ) (g : G) :
    ofUnitaryMatrixHom φ g = Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) (φ g : Matrix d d ℂ) := (rfl)

/-- Action of `ofUnitaryMatrixHom φ g` on a vector constructed via `WithLp.toLp 2`. -/
@[simp, grind =]
theorem ofUnitaryMatrixHom_apply_toLp (φ : G →ₜ* Matrix.unitaryGroup d ℂ) (g : G) (v : d → ℂ) :
    ofUnitaryMatrixHom φ g (WithLp.toLp 2 v) = WithLp.toLp 2 ((φ g : Matrix d d ℂ) *ᵥ v) := (rfl)

/-- Coordinate vector of `ofUnitaryMatrixHom φ g x` under `WithLp.ofLp`. -/
@[simp, grind =] theorem ofLp_ofUnitaryMatrixHom_apply (φ : G →ₜ* Matrix.unitaryGroup d ℂ) (g : G)
    (x : EuclideanSpace ℂ d) :
    WithLp.ofLp (ofUnitaryMatrixHom φ g x) = (φ g : Matrix d d ℂ) *ᵥ WithLp.ofLp x := (rfl)

/-- Every representation `ofUnitaryMatrixHom φ` has continuous operator-valued action. -/
theorem continuous_ofUnitaryMatrixHom (φ : G →ₜ* Matrix.unitaryGroup d ℂ) :
    Continuous (ofUnitaryMatrixHom φ) := by
  have heq : ⇑(ofUnitaryMatrixHom φ) =
      fun g ↦ toEuclideanContinuousLinearEquiv (d := d) (φ g : Matrix d d ℂ) := (rfl)
  rw [heq]
  exact (toEuclideanContinuousLinearEquiv (d := d)).continuous.comp
    (continuous_subtypeVal.comp φ.continuous)

/-- Every representation `ofUnitaryMatrixHom φ` is unitary. -/
theorem isUnitary_ofUnitaryMatrixHom (φ : G →ₜ* Matrix.unitaryGroup d ℂ) :
    (ofUnitaryMatrixHom φ).IsUnitary := by
  rw [isUnitary_iff_mem_unitary]
  intro g
  rw [Unitary.mem_iff]
  refine ⟨?_, ?_⟩
  · change star (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) (φ g : Matrix d d ℂ)) *
        Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) (φ g : Matrix d d ℂ) = 1
    rw [← map_star, ← map_mul, (φ g).property.1, map_one]
  · change Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) (φ g : Matrix d d ℂ) *
        star (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) (φ g : Matrix d d ℂ)) = 1
    rw [← map_star, ← map_mul, (φ g).property.2, map_one]

/-- Package a norm-continuous unitary representation `π` on `EuclideanSpace ℂ d` as a continuous
group homomorphism `G →ₜ* Matrix.unitaryGroup d ℂ`. -/
noncomputable def toUnitaryMatrixHom (π : ContRepresentation ℂ G (EuclideanSpace ℂ d))
    (hcont : Continuous π) (hunit : π.IsUnitary) : G →ₜ* Matrix.unitaryGroup d ℂ where
  toFun g := ⟨(Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ)).symm (π g),
    toEuclideanCLM_symm_mem_unitaryGroup hunit g⟩
  map_one' := Subtype.ext (by simp [ContinuousLinearMap.one_def])
  map_mul' g h := Subtype.ext (by simp only [Submonoid.coe_mul]; rw [map_mul, map_mul])
  continuous_toFun := by
    have heq : (fun g ↦ (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ)).symm (π g)) =
        fun g ↦ (toEuclideanContinuousLinearEquiv (d := d)).symm (π g) := (rfl)
    exact Continuous.subtype_mk
      (heq ▸ (toEuclideanContinuousLinearEquiv (d := d)).symm.continuous.comp hcont) _

/-- Definitional unfolding of `ContRepresentation.toUnitaryMatrixHom`. -/
@[simp, grind =]
theorem coe_toUnitaryMatrixHom_apply (π : ContRepresentation ℂ G (EuclideanSpace ℂ d))
    (hcont : Continuous π) (hunit : π.IsUnitary) (g : G) :
    (toUnitaryMatrixHom π hcont hunit g : Matrix d d ℂ) =
      (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ)).symm (π g) := (rfl)

/-- Canonical equivalence between norm-continuous unitary representations of `G` on
`EuclideanSpace ℂ d` and continuous group homomorphisms `G →ₜ* Matrix.unitaryGroup d ℂ`. -/
noncomputable def unitaryMatrixHomEquiv :
    {π : ContRepresentation ℂ G (EuclideanSpace ℂ d) // Continuous π ∧ π.IsUnitary} ≃
      (G →ₜ* Matrix.unitaryGroup d ℂ) where
  toFun π := toUnitaryMatrixHom π.val π.property.1 π.property.2
  invFun φ := ⟨ofUnitaryMatrixHom φ, continuous_ofUnitaryMatrixHom φ,
    isUnitary_ofUnitaryMatrixHom φ⟩
  left_inv π := Subtype.ext <| DFunLike.ext _ _ fun g ↦
    (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ)).apply_symm_apply (π.val g)
  right_inv φ := DFunLike.ext _ _ fun g ↦ Subtype.ext <|
    (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ)).symm_apply_apply (φ g : Matrix d d ℂ)

/-- Forward evaluation of `unitaryMatrixHomEquiv` as `toUnitaryMatrixHom`. -/
@[simp, grind =] theorem unitaryMatrixHomEquiv_apply
    (π : {π : ContRepresentation ℂ G (EuclideanSpace ℂ d) // Continuous π ∧ π.IsUnitary}) :
    unitaryMatrixHomEquiv π = toUnitaryMatrixHom π.val π.property.1 π.property.2 := (rfl)

/-- Underlying representation of `unitaryMatrixHomEquiv.symm φ`. -/
@[simp, grind =] theorem unitaryMatrixHomEquiv_symm_coe (φ : G →ₜ* Matrix.unitaryGroup d ℂ) :
    ((unitaryMatrixHomEquiv.symm φ).val : ContRepresentation ℂ G (EuclideanSpace ℂ d)) =
      ofUnitaryMatrixHom φ := (rfl)

/-- Right-slot inner product formula for matrix entries: `⟪e_i, (ofUnitaryMatrixHom φ g) e_j⟫_ℂ =
φ(g)_{i, j}`. -/
@[grind =]
theorem inner_basisFun_ofUnitaryMatrixHom (φ : G →ₜ* Matrix.unitaryGroup d ℂ) (g : G) (i j : d) :
    ⟪EuclideanSpace.basisFun d ℂ i,
      ofUnitaryMatrixHom φ g (EuclideanSpace.basisFun d ℂ j)⟫_ℂ =
        (φ g : Matrix d d ℂ) i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_ofUnitaryMatrixHom_apply]
  simp [EuclideanSpace.basisFun_apply, dotProduct, Matrix.mulVec, Pi.single_apply]

/-- Left-slot inner product formula for matrix entries (conjugate-linear first slot):
`⟪(ofUnitaryMatrixHom φ g) e_j, e_i⟫_ℂ = star (φ(g)_{i, j})`. -/
@[grind =]
theorem inner_ofUnitaryMatrixHom_basisFun (φ : G →ₜ* Matrix.unitaryGroup d ℂ) (g : G) (i j : d) :
    ⟪ofUnitaryMatrixHom φ g (EuclideanSpace.basisFun d ℂ j),
      EuclideanSpace.basisFun d ℂ i⟫_ℂ =
        star ((φ g : Matrix d d ℂ) i j) := by
  rw [← inner_conj_symm, inner_basisFun_ofUnitaryMatrixHom, RCLike.star_def]

/-- Matrix-entry formula for `ContRepresentation.matrixCoeff` on `ofUnitaryMatrixHom φ`:
`matrixCoeff (ofUnitaryMatrixHom φ) _ e_j e_i g = star (φ(g)_{i, j})`. -/
@[grind =] theorem matrixCoeff_ofUnitaryMatrixHom_basisFun (φ : G →ₜ* Matrix.unitaryGroup d ℂ)
    (i j : d) (g : G) :
    matrixCoeff (ofUnitaryMatrixHom φ) (continuous_ofUnitaryMatrixHom φ)
      (EuclideanSpace.basisFun d ℂ j) (EuclideanSpace.basisFun d ℂ i) g =
        star ((φ g : Matrix d d ℂ) i j) := by
  rw [matrixCoeff_apply, inner_ofUnitaryMatrixHom_basisFun]

/-- Matrix entries of `toUnitaryMatrixHom π hcont hunit g` equal the right-slot inner products
`⟪e_i, π g e_j⟫_ℂ`. -/
theorem toUnitaryMatrixHom_apply_entry (π : ContRepresentation ℂ G (EuclideanSpace ℂ d))
    (hcont : Continuous π) (hunit : π.IsUnitary) (g : G) (i j : d) :
    (toUnitaryMatrixHom π hcont hunit g : Matrix d d ℂ) i j =
      ⟪EuclideanSpace.basisFun d ℂ i, π g (EuclideanSpace.basisFun d ℂ j)⟫_ℂ := by
  let πb : {ρ : ContRepresentation ℂ G (EuclideanSpace ℂ d) // Continuous ρ ∧ ρ.IsUnitary} :=
    ⟨π, hcont, hunit⟩
  have hsymm : ofUnitaryMatrixHom (toUnitaryMatrixHom π hcont hunit) = π :=
    congrArg Subtype.val (unitaryMatrixHomEquiv.left_inv πb)
  rw [← inner_basisFun_ofUnitaryMatrixHom (toUnitaryMatrixHom π hcont hunit) g i j, hsymm]

end UnitaryMatrixBridge

section Witnesses

/-- Standard 1-dimensional norm-continuous unitary representation of `Circle` on `ℂ` by scalar
multiplication `z ↦ (w ↦ z * w)`. -/
noncomputable def circleStdRep : ContRepresentation ℂ Circle ℂ :=
  .ofMonoidHom
    { toFun z := (z : ℂ) • ContinuousLinearMap.id ℂ ℂ
      map_one' := by ext; simp
      map_mul' _ _ := by
        ext
        simp only [Circle.coe_mul, mul_apply_eq_comp, smul_apply, ContinuousLinearMap.id_apply,
          smul_eq_mul]
        ring }

/-- Definitional unfolding of `ContRepresentation.circleStdRep`. -/
theorem circleStdRep_def (z : Circle) :
    circleStdRep z = (z : ℂ) • ContinuousLinearMap.id ℂ ℂ := (rfl)

/-- Pointwise evaluation of `circleStdRep` on `w : ℂ`. -/
@[simp, grind =] theorem circleStdRep_apply (z : Circle) (w : ℂ) :
    circleStdRep z w = (z : ℂ) * w := (rfl)

/-- `circleStdRep` is norm-continuous. -/
theorem continuous_circleStdRep : Continuous circleStdRep := by
  have heq : ⇑circleStdRep = fun z : Circle ↦ (z : ℂ) • ContinuousLinearMap.id ℂ ℂ := (rfl)
  rw [heq]; exact continuous_subtypeVal.smul continuous_const

/-- `circleStdRep` is unitary. -/
theorem isUnitary_circleStdRep : circleStdRep.IsUnitary :=
  (isUnitary_iff_norm_map _).mpr fun _ _ ↦ by simp

/-- The character of `circleStdRep` evaluates at `z : Circle` to `(z : ℂ)`. -/
@[grind =] theorem character_circleStdRep_apply (z : Circle) :
    circleStdRep.character continuous_circleStdRep z = (z : ℂ) := by
  rw [character_apply]
  have hlin : (circleStdRep z : ℂ →ₗ[ℂ] ℂ) = (z : ℂ) • LinearMap.id :=
    LinearMap.ext fun _ ↦ by simp
  rw [hlin, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- Positive witness: `circleStdRep` has a faithful character on `Circle`. -/
theorem isFaithfulCharacter_circleStdRep :
    IsFaithfulCharacter (circleStdRep.character continuous_circleStdRep) := by
  rw [isFaithfulCharacter_iff]
  intro z hz
  rw [character_circleStdRep_apply, character_circleStdRep_apply, Circle.coe_one] at hz
  exact Subtype.ext hz

/-- Negative witness: the constant trivial character `z ↦ (1 : ℂ)` on the nontrivial group
`Circle` is not faithful (`-1 ≠ 1`). -/
theorem not_isFaithfulCharacter_const_circle :
    ¬ IsFaithfulCharacter (fun _ : Circle ↦ (1 : ℂ)) := by
  rw [isFaithfulCharacter_iff]
  intro h
  have h1 : ((-1 : Circle) : ℂ) = 1 := congrArg Subtype.val (h (-1) rfl)
  norm_num at h1

/-- Real exponential scaling representation `t ↦ exp(t) • id_ℂ` of `Multiplicative ℝ` on `ℂ`. -/
noncomputable def realExpScaleRep : ContRepresentation ℂ (Multiplicative ℝ) ℂ :=
  .ofMonoidHom
    { toFun t := (Real.exp (Multiplicative.toAdd t) : ℂ) • ContinuousLinearMap.id ℂ ℂ
      map_one' := by ext; simp
      map_mul' _ _ := by ext; simp [toAdd_mul, Real.exp_add, mul_comm] }

/-- Definitional unfolding of `ContRepresentation.realExpScaleRep`. -/
theorem realExpScaleRep_def (t : Multiplicative ℝ) :
    realExpScaleRep t = (Real.exp (Multiplicative.toAdd t) : ℂ) • ContinuousLinearMap.id ℂ ℂ :=
  (rfl)

/-- Pointwise evaluation of `realExpScaleRep` on `w : ℂ`. -/
@[simp, grind =] theorem realExpScaleRep_apply (t : Multiplicative ℝ) (w : ℂ) :
    realExpScaleRep t w = (Real.exp (Multiplicative.toAdd t) : ℂ) * w := (rfl)

/-- `realExpScaleRep` is norm-continuous. -/
theorem continuous_realExpScaleRep : Continuous realExpScaleRep := by
  have heq : ⇑realExpScaleRep =
      fun t : Multiplicative ℝ ↦
        (Real.exp (Multiplicative.toAdd t) : ℂ) • ContinuousLinearMap.id ℂ ℂ := (rfl)
  rw [heq]
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_toAdd)).smul
    continuous_const

/-- Negative witness: `realExpScaleRep` is norm-continuous on `ℂ` yet not unitary. -/
theorem not_isUnitary_realExpScaleRep : ¬ realExpScaleRep.IsUnitary := by
  intro h
  have hnorm := h.norm_map (Multiplicative.ofAdd 1) (1 : ℂ)
  rw [realExpScaleRep_apply, toAdd_ofAdd, mul_one, Complex.norm_real, norm_one,
    Real.norm_of_nonneg (Real.exp_pos 1).le] at hnorm
  linarith [Real.one_lt_exp_iff.mpr zero_lt_one]


end Witnesses

end ContRepresentation


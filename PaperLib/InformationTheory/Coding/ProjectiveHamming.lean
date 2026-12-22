module

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.InformationTheory.Coding.Binary.Golay.Basic

import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.InformationTheory.Coding.Binary.Golay.Punctured

/-!
# Projective Hamming Codes, Constant-Weight Simplex Codes, and Perfect-Code Realizations

This module formalizes the intrinsic coordinate-free construction of projective Simplex codes and
projective Hamming codes indexed by the projective space `Projectivization F V`, proves their
constant-weight, Griesmer-optimality, Plotkin-optimality, and `1`-perfection properties over
finite fields, and establishes the sporadic `3`-perfection of the `[23, 12, 7]_2` punctured binary
Golay code:

1. **Projective evaluation maps, Simplex codes, and projective Hamming codes**: general and
   canonical-representative linear evaluation maps `TauCeti.projectiveEvalLinearMapWith` and
   `TauCeti.projectiveEvalLinearMap` on `Module.Dual F V`, the projective Simplex code
   `TauCeti.simplexCode` (and `TauCeti.simplexCodeWith`, proved monomially equivalent across all
   valid representative choices), and its Euclidean dual `TauCeti.projectiveHammingCode`
   characterized directly by `∑ p, x p • p.rep = 0`.
2. **Simplex code parameters, constant weight, and Griesmer/Plotkin optimality**: injectivity of
   projective evaluation over any field, the encoding isomorphism `TauCeti.simplexEncodingEquiv`,
   exact dimension `Module.finrank F V` and cardinality `q ^ r`, constant Hamming weight
   `q ^ (r - 1)` of every nonzero codeword (`r = Module.finrank F V ≥ 1`), minimum distance
   `q ^ (r - 1)`, and exact attainment of both the Griesmer bound and the `q`-ary Plotkin bound.
3. **Projective Hamming code parameters and `1`-perfection**: dimension `n_r - r`, cardinality
   `q ^ (n_r - r)`, `1`-perfection `IsPerfectCode (projectiveHammingCode F V : Set _) 1` and
   sphere-packing equality for every nontrivial finite-dimensional `V` (`r ≥ 1`), exact minimum
   distance `3` and covering radius `1` when `2 ≤ Module.finrank F V`, and the `[7, 4, 3]_2`
   binary Hamming parameters on `Projectivization (ZMod 2) (Fin 3 → ZMod 2)`.
4. **Sporadic `3`-perfection of the `[23, 12, 7]_2` punctured binary Golay code**: `3`-perfection,
   sphere-packing equality `4096 * V_2(23, 3) = 2 ^ 23`, and exact covering radius `3` for
   `punctureAt BinaryGolay.code i` (`i : Fin 24`).

## Main declarations

* `TauCeti.projectiveEvalLinearMapWith`, `TauCeti.projectiveEvalLinearMap`,
  `TauCeti.simplexCodeWith`, `TauCeti.simplexCode`, `TauCeti.isMonomialEquivalent_simplexCodeWith`,
  `TauCeti.isMonomialEquivalent_simplexCode_smul`, `TauCeti.projectiveHammingCode`,
  `TauCeti.euclideanDual_simplexCode`, `TauCeti.euclideanDual_projectiveHammingCode`,
  `TauCeti.mem_projectiveHammingCode_iff`.
* `TauCeti.projectiveEvalLinearMap_injective`, `TauCeti.simplexEncodingEquiv`,
  `TauCeti.finrank_simplexCode`, `TauCeti.natCard_simplexCode`,
  `TauCeti.hammingNorm_projectiveEvalLinearMap`, `TauCeti.hammingNorm_eq_of_mem_simplexCode`,
  `TauCeti.hammingMinDist_simplexCode`, `TauCeti.griesmerBound_simplexCode`,
  `TauCeti.plotkin_simplexCode_eq`.
* `TauCeti.finrank_projectiveHammingCode`, `TauCeti.natCard_projectiveHammingCode`,
  `TauCeti.three_le_hammingNorm_of_mem_projectiveHammingCode`,
  `TauCeti.isPerfectCode_projectiveHammingCode`,
  `TauCeti.natCard_projectiveHammingCode_mul_hammingBallVolume_one`,
  `TauCeti.projectiveHammingCode_ne_bot`, `TauCeti.hammingMinDist_projectiveHammingCode`,
  `TauCeti.coveringRadius_projectiveHammingCode`,
  `TauCeti.parameters_projectiveHammingCode_fin_three_zmod_two`,
  `TauCeti.parameters_projectiveHammingCode_fin`.
* `TauCeti.isPerfectCode_punctureAt_binaryGolay`,
  `TauCeti.natCard_punctureAt_binaryGolay_mul_hammingBallVolume_three`,
  `TauCeti.coveringRadius_punctureAt_binaryGolay`.

## References

* Gyanendra K. Verma, Nupur Patanker, Abhay Kumar Singh, *Code size constraints in b-symbol read
  channels: A bound analysis*, arXiv:2504.10088 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace TauCeti

/-! ### Projective evaluation maps, Simplex codes, and projective Hamming codes -/

section Definitions

variable (F V : Type*) [Field F] [AddCommGroup V] [Module F V]

/-- The projective evaluation linear map associated to an arbitrary family of representatives
`rep : Projectivization F V → V`, sending `φ : Module.Dual F V` to `fun p ↦ φ (rep p)`. -/
def projectiveEvalLinearMapWith (rep : Projectivization F V → V) :
    Module.Dual F V →ₗ[F] (Projectivization F V → F) where
  toFun φ p := φ (rep p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `TauCeti.projectiveEvalLinearMapWith`. -/
theorem projectiveEvalLinearMapWith_def (rep : Projectivization F V → V) :
    projectiveEvalLinearMapWith F V rep =
      { toFun := fun φ p ↦ φ (rep p), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := by
  rfl

/-- Pointwise evaluation of `projectiveEvalLinearMapWith F V rep` on a functional `φ` and
projective point `p`. -/
@[simp, grind =]
theorem projectiveEvalLinearMapWith_apply (rep : Projectivization F V → V)
    (φ : Module.Dual F V) (p : Projectivization F V) :
    projectiveEvalLinearMapWith F V rep φ p = φ (rep p) := by rfl

/-- The projective Simplex code associated to a representative family
`rep : Projectivization F V → V`. -/
def simplexCodeWith (rep : Projectivization F V → V) :
    LinearCode F (Projectivization F V) :=
  LinearMap.range (projectiveEvalLinearMapWith F V rep)

/-- Definitional expansion of `TauCeti.simplexCodeWith`. -/
theorem simplexCodeWith_def (rep : Projectivization F V → V) :
    simplexCodeWith F V rep = LinearMap.range (projectiveEvalLinearMapWith F V rep) := by rfl

/-- A word belongs to `simplexCodeWith F V rep` if and only if it is the evaluation of some linear
functional `φ : Module.Dual F V` on `rep`. -/
@[simp, grind =]
theorem mem_simplexCodeWith {rep : Projectivization F V → V} {w : Projectivization F V → F} :
    w ∈ simplexCodeWith F V rep ↔
      ∃ φ : Module.Dual F V, projectiveEvalLinearMapWith F V rep φ = w :=
  LinearMap.mem_range

/-- The canonical projective evaluation linear map sending each linear functional
`φ : Module.Dual F V` to `fun p ↦ φ p.rep`. -/
noncomputable def projectiveEvalLinearMap :
    Module.Dual F V →ₗ[F] (Projectivization F V → F) :=
  projectiveEvalLinearMapWith F V Projectivization.rep

/-- Definitional expansion of `TauCeti.projectiveEvalLinearMap`. -/
theorem projectiveEvalLinearMap_def :
    projectiveEvalLinearMap F V = projectiveEvalLinearMapWith F V Projectivization.rep := by rfl

/-- Pointwise evaluation of `projectiveEvalLinearMap F V` on a functional `φ` and projective point
`p`. -/
@[simp, grind =]
theorem projectiveEvalLinearMap_apply (φ : Module.Dual F V) (p : Projectivization F V) :
    projectiveEvalLinearMap F V φ p = φ p.rep := by rfl

/-- The projective Simplex code
$\mathcal{S}(F, V) = \mathrm{im}(\mathrm{ev}_V) \le F^{\mathbb{P}(V)}$ associated to `(F, V)`. -/
noncomputable def simplexCode : LinearCode F (Projectivization F V) :=
  LinearMap.range (projectiveEvalLinearMap F V)

/-- Definitional expansion of `TauCeti.simplexCode`. -/
theorem simplexCode_def : simplexCode F V = LinearMap.range (projectiveEvalLinearMap F V) := by rfl

/-- A word belongs to `simplexCode F V` if and only if it is the canonical projective evaluation of
some linear functional `φ : Module.Dual F V`. -/
@[simp, grind =]
theorem mem_simplexCode {w : Projectivization F V → F} :
    w ∈ simplexCode F V ↔ ∃ φ : Module.Dual F V, projectiveEvalLinearMap F V φ = w :=
  LinearMap.mem_range

/-- Rescaling line representatives by unit scalars `u : Projectivization F V → Fˣ` yields a
monomially equivalent Simplex code. -/
theorem isMonomialEquivalent_simplexCode_smul (u : Projectivization F V → Fˣ) :
    IsMonomialEquivalent (simplexCode F V)
      (simplexCodeWith F V fun p ↦ (u p : F) • p.rep) := by
  rw [isMonomialEquivalent_iff]
  refine ⟨u, Equiv.refl _, ?_⟩
  ext w
  rw [Submodule.mem_map_equiv, mem_simplexCodeWith, mem_simplexCode]
  refine exists_congr fun φ ↦ ?_
  have heq : monomialEquiv u (Equiv.refl (Projectivization F V))
      (projectiveEvalLinearMap F V φ) =
      projectiveEvalLinearMapWith F V (fun p ↦ (u p : F) • p.rep) φ := by
    ext p
    simp [monomialEquiv_apply]
  rw [LinearEquiv.eq_symm_apply, heq]

/-- Any valid choice of nonzero line representatives `rep : Projectivization F V → V` satisfying
`Projectivization.mk F (rep p) (hrep p) = p` yields a Simplex code monomially equivalent to
`simplexCode F V`. -/
theorem isMonomialEquivalent_simplexCodeWith {rep : Projectivization F V → V}
    (hrep : ∀ p : Projectivization F V, ∃ hr : rep p ≠ 0, Projectivization.mk F (rep p) hr = p) :
    IsMonomialEquivalent (simplexCode F V) (simplexCodeWith F V rep) := by
  have hu : ∀ p : Projectivization F V, ∃ a : Fˣ, (a : F) • p.rep = rep p := fun p ↦ by
    obtain ⟨hr, hmk⟩ := hrep p
    have hmk_eq : Projectivization.mk F (rep p) hr = Projectivization.mk F p.rep p.rep_ne_zero :=
      hmk.trans p.mk_rep.symm
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F (rep p) p.rep hr p.rep_ne_zero).mp hmk_eq
    exact ⟨a, by simpa [Units.smul_def] using ha⟩
  choose u hu_eq using hu
  have hfun : (fun p ↦ (u p : F) • p.rep) = rep := funext hu_eq
  rw [← hfun]
  exact isMonomialEquivalent_simplexCode_smul F V u

/-- The projective Hamming code $\mathcal{H}(F, V) = \mathcal{S}(F, V)^\perp \le F^{\mathbb{P}(V)}$,
defined as the Euclidean dual of `simplexCode F V`. -/
noncomputable def projectiveHammingCode [Fintype (Projectivization F V)] :
    LinearCode F (Projectivization F V) :=
  Submodule.euclideanDual (simplexCode F V)

/-- Definitional expansion of `TauCeti.projectiveHammingCode`. -/
theorem projectiveHammingCode_def [Fintype (Projectivization F V)] :
    projectiveHammingCode F V = Submodule.euclideanDual (simplexCode F V) := by rfl

/-- The Euclidean dual of `simplexCode F V` is `projectiveHammingCode F V`. -/
@[simp]
theorem euclideanDual_simplexCode [Fintype (Projectivization F V)] :
    Submodule.euclideanDual (simplexCode F V) = projectiveHammingCode F V := by rfl

/-- The Euclidean dual of `projectiveHammingCode F V` is `simplexCode F V`. -/
@[simp]
theorem euclideanDual_projectiveHammingCode [Fintype (Projectivization F V)] :
    Submodule.euclideanDual (projectiveHammingCode F V) = simplexCode F V := by
  rw [projectiveHammingCode_def, Submodule.euclideanDual_euclideanDual]

/-- **Vector-sum characterization of the projective Hamming code**: over any field `F` and module
`V` with finite projective space, a word `x : Projectivization F V → F` belongs to
`projectiveHammingCode F V` if and only if $\sum_{p \in \mathbb{P}(V)} x_p v_p = 0$ in `V`. -/
@[simp, grind =]
theorem mem_projectiveHammingCode_iff [Fintype (Projectivization F V)]
    {x : Projectivization F V → F} :
    x ∈ projectiveHammingCode F V ↔ ∑ p : Projectivization F V, x p • p.rep = 0 := by
  rw [projectiveHammingCode_def, Submodule.mem_euclideanDual]
  constructor
  · intro h
    refine (Module.forall_dual_apply_eq_zero_iff F _).mp fun φ ↦ ?_
    have hdot := h (projectiveEvalLinearMap F V φ) ((mem_simplexCode F V).mpr ⟨φ, rfl⟩)
    rw [map_sum]
    simpa [dotProduct, mul_comm] using hdot
  · rintro hsum _ ⟨φ, rfl⟩
    have hmap : φ (∑ p : Projectivization F V, x p • p.rep) = 0 := by rw [hsum, map_zero]
    rw [map_sum] at hmap
    simpa [dotProduct, mul_comm] using hmap

end Definitions

/-! ### Simplex code injectivity, constant weight, and Griesmer / Plotkin optimality -/

section SimplexParameters

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Over any field `F`, the projective evaluation map `projectiveEvalLinearMap F V` is injective. -/
theorem projectiveEvalLinearMap_injective :
    Function.Injective (projectiveEvalLinearMap F V) := by
  intro φ ψ h
  ext v
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
    have hp := congrFun h (Projectivization.mk F v hv)
    have hrep : (Projectivization.mk F v hv).rep = (a : F) • v := by
      simpa [Units.smul_def] using ha.symm
    simp only [projectiveEvalLinearMap_apply, hrep, map_smul, smul_eq_mul] at hp
    exact mul_left_cancel₀ a.ne_zero hp

variable (F V) in
/-- Linear isomorphism `Module.Dual F V ≃ₗ[F] simplexCode F V` from `projectiveEvalLinearMap`. -/
noncomputable def simplexEncodingEquiv :
    Module.Dual F V ≃ₗ[F] simplexCode F V :=
  LinearEquiv.ofInjective (projectiveEvalLinearMap F V) projectiveEvalLinearMap_injective

/-- Coercing `simplexEncodingEquiv F V φ` to a word yields `projectiveEvalLinearMap F V φ`. -/
@[simp]
theorem coe_simplexEncodingEquiv_apply (φ : Module.Dual F V) :
    (simplexEncodingEquiv F V φ : Projectivization F V → F) = projectiveEvalLinearMap F V φ := by
  rfl

/-- Coordinatewise evaluation of `simplexEncodingEquiv F V φ` at a projective point `p`. -/
theorem simplexEncodingEquiv_apply_coe (φ : Module.Dual F V) (p : Projectivization F V) :
    (simplexEncodingEquiv F V φ : Projectivization F V → F) p = φ p.rep := by rfl

/-- Over any field `F` and `F`-vector space `V`, `simplexCode F V` has `finrank` equal to
`Module.finrank F V`. -/
@[simp]
theorem finrank_simplexCode :
    Module.finrank F (simplexCode F V) = Module.finrank F V := by
  rw [← (simplexEncodingEquiv F V).finrank_eq, Subspace.dual_finrank_eq]

/-- `simplexCode F V` is the zero code if and only if `V` is subsingleton. -/
@[simp]
theorem simplexCode_eq_bot_iff : simplexCode F V = ⊥ ↔ Subsingleton V := by
  rw [← Submodule.subsingleton_iff_eq_bot, ← (simplexEncodingEquiv F V).subsingleton_congr]
  refine ⟨fun h ↦ ⟨fun x y ↦ sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff F _).mp
    fun φ ↦ by rw [Subsingleton.elim φ 0, LinearMap.zero_apply])⟩,
    fun _ ↦ inferInstance⟩

/-- For any nontrivial `F`-vector space `V`, `simplexCode F V` is nonzero (`≠ ⊥`). -/
theorem simplexCode_ne_bot [Nontrivial V] : simplexCode F V ≠ ⊥ := by
  rw [ne_eq, simplexCode_eq_bot_iff, not_subsingleton_iff_nontrivial]
  infer_instance

section FiniteField

variable [Fintype F] [FiniteDimensional F V]

omit [FiniteDimensional F V] in
private lemma card_projectivization_eq_geom_sum [Fintype (Projectivization F V)] :
    Fintype.card (Projectivization F V) =
      ∑ i ∈ Finset.range (Module.finrank F V), Fintype.card F ^ i := by
  rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank F V rfl, Nat.card_eq_fintype_card]

private lemma card_projectivization_mul_sub_one_add_one [Fintype (Projectivization F V)] :
    Fintype.card (Projectivization F V) * (Fintype.card F - 1) + 1 =
      Fintype.card F ^ Module.finrank F V := by
  have : Finite V := Module.finite_of_finite F
  have h := Projectivization.card' F V
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card (α := Projectivization F V)] at h
  exact h.symm

/-- Over a finite field `F`, `simplexCode F V` has cardinality `|F| ^ finrank F V`. -/
@[simp↓]
theorem natCard_simplexCode :
    Nat.card (simplexCode F V) = Fintype.card F ^ Module.finrank F V := by
  rw [Nat.card_congr (simplexEncodingEquiv F V).symm.toEquiv,
    Module.natCard_eq_pow_finrank (K := F), Subspace.dual_finrank_eq, Nat.card_eq_fintype_card]

section Decidable

variable [DecidableEq F] [Fintype (Projectivization F V)]

/-- **Constant-weight property of projective evaluation**: for `[Nontrivial V]` and every nonzero
functional `φ : Module.Dual F V`, `projectiveEvalLinearMap F V φ` has exact Hamming weight
`|F| ^ (finrank F V - 1)`. -/
theorem hammingNorm_projectiveEvalLinearMap [Nontrivial V] {φ : Module.Dual F V} (hφ : φ ≠ 0) :
    hammingNorm (projectiveEvalLinearMap F V φ) = Fintype.card F ^ (Module.finrank F V - 1) := by
  classical
  let W := LinearMap.ker φ
  let ιW := Projectivization.map W.subtype W.subtype_injective
  have hιW_inj : Function.Injective ιW :=
    Projectivization.map_injective W.subtype W.subtype_injective
  have : Finite (Projectivization F W) := Finite.of_injective ιW hιW_inj
  let _ : Fintype (Projectivization F W) := Fintype.ofFinite _
  have himg : Finset.univ.image ιW =
      Finset.univ.filter (fun p : Projectivization F V ↦ φ p.rep = 0) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨q, rfl⟩
      induction q using Projectivization.ind with | h w hw =>
      dsimp only [ιW]
      rw [Projectivization.map_mk]
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (W.subtype w) (by simpa using hw)
      have hrep :
          (Projectivization.mk F (W.subtype w) (by simpa using hw)).rep = (a : F) • w.val := by
        simpa [Units.smul_def] using ha.symm
      rw [hrep, map_smul, smul_eq_mul, w.property, mul_zero]
    · intro hp
      exact ⟨Projectivization.mk F ⟨p.rep, hp⟩ (by simpa [Subtype.ext_iff] using p.rep_ne_zero),
        by simp [ιW, Projectivization.map_mk]⟩
  have hcard_zero : (Finset.univ.filter fun p : Projectivization F V ↦ φ p.rep = 0).card =
      Nat.card (Projectivization F W) := by
    rw [← himg, Finset.card_image_of_injective _ hιW_inj, Finset.card_univ,
      Fintype.card_eq_nat_card]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Projectivization F V))) (fun p ↦ φ p.rep = 0)
  rw [Finset.card_univ, hcard_zero] at hpart
  have hnorm : hammingNorm (projectiveEvalLinearMap F V φ) =
      (Finset.univ.filter fun p : Projectivization F V ↦ ¬ φ p.rep = 0).card := rfl
  have hsurj : Function.Surjective φ := fun a ↦ by
    obtain ⟨v, hv⟩ := not_forall.mp (LinearMap.ext_iff.not.mp hφ)
    simp only [LinearMap.zero_apply] at hv
    exact ⟨(a * (φ v)⁻¹) • v, by simp [mul_assoc, inv_mul_cancel₀ hv]⟩
  have hrk : Module.finrank F W + 1 = Module.finrank F V := by
    have h1 := φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, add_comm] at h1
    exact h1
  have hW_dim : Module.finrank F W = Module.finrank F V - 1 := by omega
  have hcard_PV := card_projectivization_eq_geom_sum (F := F) (V := V)
  have hcard_PW : Nat.card (Projectivization F W) =
      ∑ i ∈ Finset.range (Module.finrank F V - 1), Fintype.card F ^ i := by
    rw [Projectivization.card_of_finrank F W hW_dim, Nat.card_eq_fintype_card]
  have hr_pos : 1 ≤ Module.finrank F V := Module.finrank_pos
  have hsum_succ : ∑ i ∈ Finset.range (Module.finrank F V), Fintype.card F ^ i =
      (∑ i ∈ Finset.range (Module.finrank F V - 1), Fintype.card F ^ i) +
        Fintype.card F ^ (Module.finrank F V - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr_pos, Finset.sum_range_succ]
  omega

/-- **Constant-weight theorem for the Simplex code**: every nonzero codeword `w ∈ simplexCode F V`
(`1 ≤ finrank F V`) has exact Hamming weight `|F| ^ (finrank F V - 1)`. -/
theorem hammingNorm_eq_of_mem_simplexCode [Nontrivial V]
    {w : Projectivization F V → F} (hw : w ∈ simplexCode F V) (hw0 : w ≠ 0) :
    hammingNorm w = Fintype.card F ^ (Module.finrank F V - 1) := by
  obtain ⟨φ, rfl⟩ := (mem_simplexCode F V).mp hw
  have hφ : φ ≠ 0 := fun h0 ↦ hw0 (by simp [h0])
  exact hammingNorm_projectiveEvalLinearMap hφ

/-- Over a finite field `F` and nontrivial `V`, the Simplex code has exact minimum distance
`|F| ^ (finrank F V - 1)`. -/
@[simp]
theorem hammingMinDist_simplexCode [Nontrivial V] :
    (simplexCode F V : Set (Projectivization F V → F)).hammingMinDist =
      Fintype.card F ^ (Module.finrank F V - 1) := by
  have hne : (simplexCode F V).toAddSubgroup ≠ ⊥ :=
    fun h ↦ simplexCode_ne_bot (F := F) (V := V) (Submodule.toAddSubgroup_injective h)
  obtain ⟨w, hw, hw0, hmin⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne
  rw [Submodule.coe_toAddSubgroup] at hmin
  rw [← hmin]
  exact hammingNorm_eq_of_mem_simplexCode hw hw0

/-- **Griesmer optimality of the Simplex code**: `simplexCode F V` attains the Griesmer bound with
exact equality `griesmerBound q r (q ^ (r - 1)) = |ℙ(V)|`. -/
theorem griesmerBound_simplexCode [Nontrivial V] :
    griesmerBound (Fintype.card F) (Module.finrank F (simplexCode F V))
      (simplexCode F V : Set (Projectivization F V → F)).hammingMinDist =
      Fintype.card (Projectivization F V) := by
  rw [finrank_simplexCode, hammingMinDist_simplexCode, card_projectivization_eq_geom_sum,
    griesmerBound_def]
  set r := Module.finrank F V
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have hterm : ∀ j ∈ Finset.range r,
      (Fintype.card F ^ (r - 1) + Fintype.card F ^ j - 1) / Fintype.card F ^ j =
        Fintype.card F ^ (r - 1 - j) := by
    intro j hj
    have hj_lt : j < r := Finset.mem_range.mp hj
    have hpow_eq :
        Fintype.card F ^ (r - 1) = Fintype.card F ^ j * Fintype.card F ^ (r - 1 - j) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hpos_j : 0 < Fintype.card F ^ j := pow_pos hq j
    rw [hpow_eq, Nat.add_sub_assoc hpos_j, Nat.mul_add_div hpos_j,
      Nat.div_eq_of_lt (by omega : Fintype.card F ^ j - 1 < Fintype.card F ^ j), add_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_range_reflect (fun i ↦ Fintype.card F ^ i) r]

/-- **Plotkin optimality of the Simplex code**: `simplexCode F V` satisfies the active `q`-ary
Plotkin regime `(q - 1) * n < q * d` and attains the division-free Plotkin bound with equality. -/
theorem plotkin_simplexCode_eq [Nontrivial V] :
    (Fintype.card F - 1) * Fintype.card (Projectivization F V) <
        Fintype.card F * (simplexCode F V : Set (Projectivization F V → F)).hammingMinDist ∧
      Nat.card (simplexCode F V : Set (Projectivization F V → F)) *
        (Fintype.card F * (simplexCode F V : Set (Projectivization F V → F)).hammingMinDist -
          (Fintype.card F - 1) * Fintype.card (Projectivization F V)) =
        Fintype.card F * (simplexCode F V : Set (Projectivization F V → F)).hammingMinDist := by
  have hqd : Fintype.card F * (simplexCode F V : Set (Projectivization F V → F)).hammingMinDist =
      Fintype.card F ^ Module.finrank F V := by
    rw [hammingMinDist_simplexCode, ← pow_succ', Nat.sub_add_cancel Module.finrank_pos]
  have hqn : (Fintype.card F - 1) * Fintype.card (Projectivization F V) + 1 =
      Fintype.card F ^ Module.finrank F V := by
    rw [mul_comm, card_projectivization_mul_sub_one_add_one]
  have hcard : Nat.card (simplexCode F V : Set (Projectivization F V → F)) =
      Fintype.card F ^ Module.finrank F V := by
    rw [SetLike.coe_sort_coe, natCard_simplexCode]
  rw [hqd, hcard]
  refine ⟨by omega, ?_⟩
  have hdiff : Fintype.card F ^ Module.finrank F V -
      (Fintype.card F - 1) * Fintype.card (Projectivization F V) = 1 := by omega
  rw [hdiff, mul_one]

end Decidable

end FiniteField

end SimplexParameters

/-! ### Projective Hamming code parameters, `1`-perfection, and `[7, 4, 3]_2` realization -/

section ProjectiveHammingParameters

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype (Projectivization F V)]

/-- Every nonzero codeword in `projectiveHammingCode F V` has Hamming weight at least `3`. -/
theorem three_le_hammingNorm_of_mem_projectiveHammingCode [DecidableEq F]
    {z : Projectivization F V → F} (hz : z ∈ projectiveHammingCode F V) (hz0 : z ≠ 0) :
    3 ≤ hammingNorm z := by
  by_contra hlt
  push Not at hlt
  have hsum : ∑ p : Projectivization F V, z p • p.rep = 0 :=
    (mem_projectiveHammingCode_iff F V).mp hz
  classical
  let S := Finset.univ.filter fun p : Projectivization F V ↦ z p ≠ 0
  have hS_card : S.card = hammingNorm z := rfl
  have hS_sum : ∑ p ∈ S, z p • p.rep = 0 := by
    rw [← hsum]
    exact Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ by
      have hzp : z p = 0 := by simpa [S] using hp
      simp [hzp]
  have hS_pos : 0 < S.card := by rwa [hS_card, hammingNorm_pos_iff]
  by_cases h1 : S.card = 1
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    rw [hp, Finset.sum_singleton] at hS_sum
    have hpS : p ∈ S := by rw [hp]; exact Finset.mem_singleton_self p
    have hzp : z p ≠ 0 := (Finset.mem_filter.mp hpS).2
    exact p.rep_ne_zero ((smul_eq_zero.mp hS_sum).resolve_left hzp)
  · have h2 : S.card = 2 := by omega
    obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp h2
    have hpS : p ∈ S := by rw [hpq_eq]; exact Finset.mem_insert_self p {q}
    have hzp : z p ≠ 0 := (Finset.mem_filter.mp hpS).2
    rw [hpq_eq, Finset.sum_pair hpq] at hS_sum
    have h1' : z p • p.rep = -(z q • q.rep) := eq_neg_of_add_eq_zero_left hS_sum
    have hsmul : (-(z p)⁻¹ * z q) • q.rep = p.rep := by
      have h2' := congrArg ((z p)⁻¹ • ·) h1'
      rw [inv_smul_smul₀ hzp, smul_neg, ← neg_smul, smul_smul] at h2'
      exact h2'.symm
    have heq_mk : Projectivization.mk F p.rep p.rep_ne_zero =
        Projectivization.mk F q.rep q.rep_ne_zero :=
      (Projectivization.mk_eq_mk_iff' F p.rep q.rep p.rep_ne_zero q.rep_ne_zero).mpr
        ⟨-(z p)⁻¹ * z q, hsmul⟩
    rw [Projectivization.mk_rep, Projectivization.mk_rep] at heq_mk
    exact hpq heq_mk

/-- Closed radius-`1` Hamming balls centered at codewords of `projectiveHammingCode F V` are
pairwise disjoint. -/
theorem pairwiseDisjoint_hammingBall_one_projectiveHammingCode [Fintype F] [DecidableEq F] :
    (projectiveHammingCode F V : Set (Projectivization F V → F)).PairwiseDisjoint
      (fun c ↦ hammingBall c 1) := by
  intro c₁ hc₁ c₂ hc₂ hne
  refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
  have hd₁ := mem_hammingBall.mp hy₁
  have hd₂ := mem_hammingBall.mp hy₂
  have h3 : 3 ≤ hammingDist c₁ c₂ := by
    rw [hammingDist_eq_hammingNorm_sub]
    exact three_le_hammingNorm_of_mem_projectiveHammingCode
      ((projectiveHammingCode F V).sub_mem hc₁ hc₂) (sub_ne_zero.mpr hne)
  have htri : hammingDist c₁ c₂ ≤ hammingDist c₁ y + hammingDist c₂ y := by
    simpa [hammingDist_comm y c₂] using hammingDist_triangle c₁ y c₂
  omega

private lemma rank_lt_geom_sum_of_two_le {q r : ℕ} (hq2 : 2 ≤ q) (hr2 : 2 ≤ r) :
    r < ∑ i ∈ Finset.range r, q ^ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr2
  induction m with
  | zero =>
    simp [Finset.sum_range_succ]
    omega
  | succ m ih =>
    have ih' := ih (Nat.le_add_right 2 m)
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, Finset.sum_range_succ]
    have hpow : 1 ≤ q ^ (2 + m) := Nat.one_le_pow _ _ (by omega)
    omega

private lemma rank_lt_card_projectivization_of_two_le [Finite F]
    (hr2 : 2 ≤ Module.finrank F V) :
    Module.finrank F V < Fintype.card (Projectivization F V) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [card_projectivization_eq_geom_sum]
  exact rank_lt_geom_sum_of_two_le Fintype.one_lt_card hr2

/-- The projective Hamming code has dimension `|ℙ(V)| - finrank F V`. -/
@[simp]
theorem finrank_projectiveHammingCode :
    Module.finrank F (projectiveHammingCode F V) =
      Fintype.card (Projectivization F V) - Module.finrank F V := by
  have h := Submodule.finrank_add_finrank_euclideanDual (simplexCode F V)
  rw [euclideanDual_simplexCode, finrank_simplexCode] at h
  omega

/-- Over a finite field `F`, `projectiveHammingCode F V` has `|F| ^ (|ℙ(V)| - finrank F V)`
codewords. -/
@[simp↓]
theorem natCard_projectiveHammingCode [Fintype F] :
    Nat.card (projectiveHammingCode F V) =
      Fintype.card F ^ (Fintype.card (Projectivization F V) - Module.finrank F V) := by
  rw [Module.natCard_eq_pow_finrank (K := F), finrank_projectiveHammingCode,
    Nat.card_eq_fintype_card]

/-- **Sphere-packing equality for the projective Hamming code**:
`|H(F, V)| * V_q(n_r, 1) = q ^ n_r`. -/
theorem natCard_projectiveHammingCode_mul_hammingBallVolume_one [Fintype F] :
    Nat.card (projectiveHammingCode F V) *
        hammingBallVolume (Fintype.card F) (Fintype.card (Projectivization F V)) 1 =
      Fintype.card F ^ Fintype.card (Projectivization F V) := by
  have : Finite V := (Projectivization.finite_iff_of_finite F V).mp inferInstance
  have : FiniteDimensional F V := Module.Finite.of_finite
  have hr_le_n : Module.finrank F V ≤ Fintype.card (Projectivization F V) := by
    rw [card_projectivization_eq_geom_sum]
    calc
      Module.finrank F V = ∑ _i ∈ Finset.range (Module.finrank F V), 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (Module.finrank F V), Fintype.card F ^ i :=
        Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i _ Fintype.card_pos
  have hvol : hammingBallVolume (Fintype.card F) (Fintype.card (Projectivization F V)) 1 =
      Fintype.card F ^ Module.finrank F V := by
    rw [hammingBallVolume_succ, hammingBallVolume_zero_right, hammingSphereVolume_def,
      Nat.choose_one_right, pow_one, add_comm]
    exact card_projectivization_mul_sub_one_add_one (F := F) (V := V)
  rw [natCard_projectiveHammingCode, hvol, ← pow_add, Nat.sub_add_cancel hr_le_n]

/-- **`1`-Perfection of the projective Hamming code**: for every finite field `F` and `F`-vector
space `V` with finite projective space, `projectiveHammingCode F V` is `1`-perfect. -/
theorem isPerfectCode_projectiveHammingCode [Fintype F] [DecidableEq F] :
    IsPerfectCode (projectiveHammingCode F V : Set (Projectivization F V → F)) 1 := by
  rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
  refine ⟨pairwiseDisjoint_hammingBall_one_projectiveHammingCode, ?_⟩
  rw [SetLike.coe_sort_coe]
  exact natCard_projectiveHammingCode_mul_hammingBallVolume_one

/-- When `2 ≤ finrank F V` over a finite field `F`, `projectiveHammingCode F V` is nonzero. -/
theorem projectiveHammingCode_ne_bot [Finite F] (hr2 : 2 ≤ Module.finrank F V) :
    projectiveHammingCode F V ≠ ⊥ := by
  have hlt := rank_lt_card_projectivization_of_two_le (F := F) (V := V) hr2
  have hdim := finrank_projectiveHammingCode (F := F) (V := V)
  intro hbot
  rw [hbot, finrank_bot] at hdim
  omega

private lemma nontrivial_projectiveHammingCode [Finite F] (hr2 : 2 ≤ Module.finrank F V) :
    (projectiveHammingCode F V : Set (Projectivization F V → F)).Nontrivial := by
  have hne : (projectiveHammingCode F V).toAddSubgroup ≠ ⊥ :=
    fun h ↦ projectiveHammingCode_ne_bot hr2 (Submodule.toAddSubgroup_injective h)
  obtain ⟨x, hx, hx0⟩ :=
    (projectiveHammingCode F V).toAddSubgroup.bot_or_exists_ne_zero.resolve_left hne
  exact ⟨0, (projectiveHammingCode F V).zero_mem, x, hx, hx0.symm⟩

/-- When `2 ≤ finrank F V`, `projectiveHammingCode F V` has exact minimum distance `3`. -/
@[simp]
theorem hammingMinDist_projectiveHammingCode [Finite F] [DecidableEq F]
    (hr2 : 2 ≤ Module.finrank F V) :
    (projectiveHammingCode F V : Set (Projectivization F V → F)).hammingMinDist = 3 := by
  let _ : Fintype F := Fintype.ofFinite F
  have hlt1 : 1 < Fintype.card (Projectivization F V) :=
    lt_of_lt_of_le (by omega : 1 < Module.finrank F V)
      (rank_lt_card_projectivization_of_two_le hr2).le
  exact (isPerfectCode_projectiveHammingCode (F := F) (V := V)).hammingMinDist_eq
    (nontrivial_projectiveHammingCode hr2) hlt1

/-- When `2 ≤ finrank F V`, `projectiveHammingCode F V` has exact covering radius `1`. -/
@[simp]
theorem coveringRadius_projectiveHammingCode [Fintype F] [DecidableEq F]
    (hr2 : 2 ≤ Module.finrank F V) :
    coveringRadius (projectiveHammingCode F V : Set (Projectivization F V → F)) = 1 := by
  have hlt1 : 1 < Fintype.card (Projectivization F V) :=
    lt_of_lt_of_le (by omega : 1 < Module.finrank F V)
      (rank_lt_card_projectivization_of_two_le hr2).le
  exact (isPerfectCode_projectiveHammingCode (F := F) (V := V)).coveringRadius_eq
    (nontrivial_projectiveHammingCode hr2) hlt1

end ProjectiveHammingParameters

/-! ### Concrete `[7, 4, 3]_2` binary Hamming realization and `[23, 12, 7]_2` punctured Golay -/

section ConcretePerfectRealizations

/-- Coordinate-space specialization of `projectiveHammingCode` on `Fin r → F` (`2 ≤ r`): dimension
`n_r - r`, minimum distance `3`, covering radius `1`, and `1`-perfection. -/
theorem parameters_projectiveHammingCode_fin {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : ℕ} (hr2 : 2 ≤ r) [Fintype (Projectivization F (Fin r → F))] :
    Module.finrank F (projectiveHammingCode F (Fin r → F)) =
        (∑ i ∈ Finset.range r, Fintype.card F ^ i) - r ∧
      (projectiveHammingCode F (Fin r → F) :
        Set (Projectivization F (Fin r → F) → F)).hammingMinDist = 3 ∧
      coveringRadius (projectiveHammingCode F (Fin r → F) :
        Set (Projectivization F (Fin r → F) → F)) = 1 ∧
      IsPerfectCode (projectiveHammingCode F (Fin r → F) :
        Set (Projectivization F (Fin r → F) → F)) 1 := by
  have hfinrank : Module.finrank F (Fin r → F) = r := by simp
  have hr2' : 2 ≤ Module.finrank F (Fin r → F) := by omega
  refine ⟨?_, hammingMinDist_projectiveHammingCode hr2',
    coveringRadius_projectiveHammingCode hr2', isPerfectCode_projectiveHammingCode⟩
  rw [finrank_projectiveHammingCode, card_projectivization_eq_geom_sum, hfinrank]

/-- Concrete `[7, 4, 3]_2` binary projective Hamming realization on
`Projectivization (ZMod 2) (Fin 3 → ZMod 2)`: length `7`, dimension `4`, minimum distance `3`,
covering radius `1`, and `1`-perfection. -/
theorem parameters_projectiveHammingCode_fin_three_zmod_two :
    ∃ inst : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)),
      @Fintype.card (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) inst = 7 ∧
        Module.finrank (ZMod 2)
          (@projectiveHammingCode (ZMod 2) (Fin 3 → ZMod 2) _ _ _ inst) = 4 ∧
        Set.hammingMinDist (@projectiveHammingCode (ZMod 2) (Fin 3 → ZMod 2) _ _ _ inst :
          Set (Projectivization (ZMod 2) (Fin 3 → ZMod 2) → ZMod 2)) = 3 ∧
        @coveringRadius _ (ZMod 2) inst _ _
          (@projectiveHammingCode (ZMod 2) (Fin 3 → ZMod 2) _ _ _ inst :
            Set (Projectivization (ZMod 2) (Fin 3 → ZMod 2) → ZMod 2)) = 1 ∧
        @IsPerfectCode _ (ZMod 2) inst _ _
          (@projectiveHammingCode (ZMod 2) (Fin 3 → ZMod 2) _ _ _ inst :
            Set (Projectivization (ZMod 2) (Fin 3 → ZMod 2) → ZMod 2)) 1 := by
  let _ : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, isPerfectCode_projectiveHammingCode⟩
  · have hfinrank : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := by simp
    rw [card_projectivization_eq_geom_sum, hfinrank, ZMod.card]
    decide
  · obtain ⟨hdim, -, -, -⟩ :=
      parameters_projectiveHammingCode_fin (F := ZMod 2) (r := 3) (by omega)
    rw [hdim, ZMod.card]
    decide
  · exact (parameters_projectiveHammingCode_fin (F := ZMod 2) (r := 3) (by omega)).2.1
  · exact (parameters_projectiveHammingCode_fin (F := ZMod 2) (r := 3) (by omega)).2.2.1

/-- Sphere-packing equality `2 ^ 12 * V_2(23, 3) = 2 ^ 23` for the `[23, 12, 7]_2` punctured binary
Golay code at any deleted coordinate `i : Fin 24`. -/
theorem natCard_punctureAt_binaryGolay_mul_hammingBallVolume_three (i : Fin 24) :
    Nat.card (punctureAt BinaryGolay.code i) *
        hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card ({i}ᶜ : Set (Fin 24))) 3 =
      Fintype.card (ZMod 2) ^ Fintype.card ({i}ᶜ : Set (Fin 24)) := by
  have hn : Fintype.card ({i}ᶜ : Set (Fin 24)) = 23 := by
    rw [Fintype.card_compl_set]; simp
  rw [BinaryGolay.natCard_punctureAt_code, hn, ZMod.card, hammingBallVolume_def]
  decide

/-- **Sporadic `3`-perfection of the `[23, 12, 7]_2` punctured binary Golay code**: deleting any
coordinate `i : Fin 24` from the extended binary Golay code yields a `3`-perfect code. -/
theorem isPerfectCode_punctureAt_binaryGolay (i : Fin 24) :
    IsPerfectCode (punctureAt BinaryGolay.code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) 3 := by
  rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
  have hd : 2 * 3 + 1 ≤ Set.hammingMinDist
      (punctureAt BinaryGolay.code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) := by
    rw [BinaryGolay.hammingMinDist_punctureAt_code]
  refine ⟨pairwiseDisjoint_hammingBall_of_two_mul_add_one_le_hammingMinDist hd, ?_⟩
  rw [SetLike.coe_sort_coe]
  exact natCard_punctureAt_binaryGolay_mul_hammingBallVolume_three i

/-- The `[23, 12, 7]_2` punctured binary Golay code has exact covering radius `3`. -/
@[simp]
theorem coveringRadius_punctureAt_binaryGolay (i : Fin 24) :
    coveringRadius (punctureAt BinaryGolay.code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) = 3 := by
  have hC : (punctureAt BinaryGolay.code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)).Nontrivial := by
    rw [← Set.hammingMinDist_pos_iff, BinaryGolay.hammingMinDist_punctureAt_code]
    omega
  have ht : 3 < Fintype.card ({i}ᶜ : Set (Fin 24)) := by
    rw [Fintype.card_compl_set]; simp
  exact (isPerfectCode_punctureAt_binaryGolay i).coveringRadius_eq hC ht

end ConcretePerfectRealizations

end TauCeti

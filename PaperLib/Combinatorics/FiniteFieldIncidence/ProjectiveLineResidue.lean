module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Projectivization.Subspace

import Mathlib.Algebra.Field.ULift
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Modular Line-Intersection Point Sets in Finite Projective Planes

This module develops the theory of point sets in the finite projective plane `ℙ F (Fin 3 → F)`
whose intersections with all projective lines lie in a prescribed set of residue classes modulo `p`,
together with projective orthogonality counts over field extensions, the associated `0`–`1`
incidence Gram matrix, a general field-extension blowup construction, finite field extension
existence, and an affine permutation orbit lemma in `ZMod p`.

## Main declarations

- `FiniteFieldIncidence.HasLineInterMod`: predicate asserting that every projective line in
  `ℙ F (Fin 3 → F)` meets `S` in a cardinality whose reduction modulo `p` lies in `I`.
- `FiniteFieldIncidence.hasLineInterMod_iff`, `FiniteFieldIncidence.hasLineInterMod_empty`,
  `FiniteFieldIncidence.HasLineInterMod.mono`,
  `FiniteFieldIncidence.hasLineInterMod_image_projectivizationMap_iff`,
  `FiniteFieldIncidence.ncard_projectivization_of_finrank_two`,
  `FiniteFieldIncidence.natCard_projectivization_fin_three`,
  `FiniteFieldIncidence.ncard_inter_projectivization_le_one_of_finrank_le_one`,
  `FiniteFieldIncidence.HasLineInterMod.inter_subspace_ncard_mem`: core API and subspace
  intersection counts.
- `FiniteFieldIncidence.extOrthoSubmodule`,
  `FiniteFieldIncidence.ncard_extOrtho_eq_of_eq_zero`,
  `FiniteFieldIncidence.ncard_extOrtho_mem_of_ne_zero`,
  `FiniteFieldIncidence.projIncidenceMatrix`,
  `FiniteFieldIncidence.projIncidenceMatrix_mul_transpose_apply`,
  `FiniteFieldIncidence.projIncidenceMatrix_mul_transpose_diag`,
  `FiniteFieldIncidence.projIncidenceMatrix_mul_transpose_offDiag_mem`: orthogonality counts over
  field extensions and the `0`–`1` projective incidence Gram matrix.
- `FiniteFieldIncidence.exists_blowup_hasLineInterMod`: field-extension blowup replacing each
  point of `S ⊆ ℙ F (Fin 3 → F)` by `|F|^k` points on a line through a generic point `V` over an
  extension `K / F` of degree at least `k + 3`, optionally adjoining `V`.
- `FiniteFieldIncidence.exists_finite_extension_card`: existence of a degree-`m` finite field
  extension of any finite field `F` in the same universe.
- `FiniteFieldIncidence.affineOrbitStep`, `FiniteFieldIncidence.affineOrbitEval`,
  `FiniteFieldIncidence.eq_univ_of_closed_mul_and_affine`,
  `FiniteFieldIncidence.exists_affineOrbitSteps_length_le`: affine permutation orbit transitivity
  and minimal-length path bound in `ZMod p`.
- `FiniteFieldIncidence.hasLineInterMod_univ_zmod_two`,
  `FiniteFieldIncidence.not_hasLineInterMod_univ_zmod_two`,
  `FiniteFieldIncidence.exists_blowup_zmod_two_galoisField`: nontrivial positive, negative, and
  blowup witnesses on `ZMod 2` and `GaloisField 2 4`.
-/

@[expose] public section

namespace FiniteFieldIncidence

open scoped LinearAlgebra.Projectivization Matrix

/-! ### 1. Modular line-intersection predicate and subspace counts -/

section HasLineInterMod

/-- A point set `S` in the projective plane `ℙ F (Fin 3 → F)` satisfies `HasLineInterMod p I S`
if every projective line `L` (a `2`-dimensional `F`-submodule of `Fin 3 → F`) meets `S` in a
number of points whose reduction modulo `p` belongs to `I`. -/
def HasLineInterMod {F : Type*} [Field F] (p : ℕ) (I : Set (ZMod p))
    (S : Set (ℙ F (Fin 3 → F))) : Prop :=
  ∀ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 →
    ((S ∩ (L.projectivization : Set (ℙ F (Fin 3 → F)))).ncard : ZMod p) ∈ I

@[simp, grind =]
theorem hasLineInterMod_iff {F : Type*} [Field F] (p : ℕ) (I : Set (ZMod p))
    (S : Set (ℙ F (Fin 3 → F))) :
    HasLineInterMod p I S ↔
      ∀ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 →
        ((S ∩ (L.projectivization : Set (ℙ F (Fin 3 → F)))).ncard : ZMod p) ∈ I :=
  Iff.rfl

/-- The empty point set satisfies `HasLineInterMod p I ∅` whenever `0 ∈ I`. -/
theorem hasLineInterMod_empty {F : Type*} [Field F] {p : ℕ} {I : Set (ZMod p)}
    (h0 : (0 : ZMod p) ∈ I) :
    HasLineInterMod (F := F) p I ∅ := by
  intro L _
  simpa using h0

/-- `HasLineInterMod` is monotone in the allowed residue set `I`. -/
theorem HasLineInterMod.mono {F : Type*} [Field F] {p : ℕ} {I₁ I₂ : Set (ZMod p)}
    {S : Set (ℙ F (Fin 3 → F))} (hS : HasLineInterMod p I₁ S) (hI : I₁ ⊆ I₂) :
    HasLineInterMod p I₂ S :=
  fun L hL ↦ hI (hS L hL)

/-- Every projective line (a `2`-dimensional subspace) in a projective space over a finite field
`F` contains `Nat.card F + 1` points. -/
theorem ncard_projectivization_of_finrank_two {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] {L : Submodule F V}
    (hL : Module.finrank F L = 2) :
    (L.projectivization : Set (ℙ F V)).ncard = Nat.card F + 1 := by
  let f : ℙ F L → ℙ F V := Projectivization.map L.subtype L.subtype_injective
  have hf_inj : Function.Injective f := Projectivization.map_injective _ L.subtype_injective
  have hf_range : Set.range f = (L.projectivization : Set (ℙ F V)) := by
    ext P
    constructor
    · rintro ⟨Q, rfl⟩
      induction Q using Projectivization.ind with | h v hv =>
      simp only [f, Projectivization.map_mk, SetLike.mem_coe, Submodule.mk_mem_projectivization_iff]
      exact v.property
    · intro hP
      induction P using Projectivization.ind with | h v hv =>
      rw [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff] at hP
      have hvL : (⟨v, hP⟩ : L) ≠ 0 := fun h ↦ hv (congrArg Subtype.val h)
      refine ⟨Projectivization.mk F ⟨v, hP⟩ hvL, ?_⟩
      simp [f, Projectivization.map_mk]
  rw [← hf_range, Set.ncard_range_of_injective hf_inj, Projectivization.card_of_finrank_two F L hL]

/-- The projective plane `ℙ F (Fin 3 → F)` over a finite field `F` has cardinality
`Nat.card F ^ 2 + Nat.card F + 1`. -/
theorem natCard_projectivization_fin_three (F : Type*) [Field F] [Finite F] :
    Nat.card (ℙ F (Fin 3 → F)) = Nat.card F ^ 2 + Nat.card F + 1 := by
  have hfr : Module.finrank F (Fin 3 → F) = 3 := by simp
  rw [Projectivization.card_of_finrank F (Fin 3 → F) hfr]
  simp [Finset.sum_range_succ]
  ring

/-- A submodule of dimension at most `1` in a finite-dimensional vector space contributes at most
one point to any subset of `ℙ F V`. -/
theorem ncard_inter_projectivization_le_one_of_finrank_le_one {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V] {W : Submodule F V}
    (hW : Module.finrank F W ≤ 1) (S : Set (ℙ F V)) :
    (S ∩ (W.projectivization : Set (ℙ F V))).ncard ≤ 1 := by
  have hsub : (S ∩ (W.projectivization : Set (ℙ F V))).Subsingleton := by
    intro P hP Q hQ
    have hP' : P.rep ∈ W := by
      have := hP.2
      rw [SetLike.mem_coe, ← P.mk_rep, Submodule.mk_mem_projectivization_iff] at this
      exact this
    have hQ' : Q.rep ∈ W := by
      have := hQ.2
      rw [SetLike.mem_coe, ← Q.mk_rep, Submodule.mk_mem_projectivization_iff] at this
      exact this
    have hrank : Module.rank F W ≤ 1 := by
      rw [← Module.finrank_eq_rank]
      exact_mod_cast hW
    obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.mp hrank
    obtain ⟨a, ha⟩ := hv₀ ⟨P.rep, hP'⟩
    obtain ⟨b, hb⟩ := hv₀ ⟨Q.rep, hQ'⟩
    have hb0 : b ≠ 0 := by
      intro hb0
      have : Q.rep = 0 := by
        have := congrArg Subtype.val hb
        simpa [hb0] using this.symm
      exact Q.rep_ne_zero this
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨a * b⁻¹, ?_⟩
    have ha' : a • (v₀ : V) = P.rep := congrArg Subtype.val ha
    have hb' : b • (v₀ : V) = Q.rep := congrArg Subtype.val hb
    calc
      (a * b⁻¹) • Q.rep = (a * b⁻¹) • (b • (v₀ : V)) := by rw [hb']
      _ = ((a * b⁻¹) * b) • (v₀ : V) := by rw [smul_smul]
      _ = a • (v₀ : V) := by rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one]
      _ = P.rep := ha'
  exact (Set.ncard_le_one hsub.finite).mpr hsub

/-- If `S` satisfies `HasLineInterMod p I S` with `0 ∈ I` and `1 ∈ I`, then the intersection of
`S` with the projectivization of any proper `F`-submodule `W < ⊤` has cardinality in `I`
modulo `p`. -/
theorem HasLineInterMod.inter_subspace_ncard_mem {F : Type*} [Field F] {p : ℕ}
    {I : Set (ZMod p)} {S : Set (ℙ F (Fin 3 → F))} (hS : HasLineInterMod p I S)
    (h0 : (0 : ZMod p) ∈ I) (h1 : (1 : ZMod p) ∈ I)
    {W : Submodule F (Fin 3 → F)} (hW : W < ⊤) :
    ((S ∩ (W.projectivization : Set (ℙ F (Fin 3 → F)))).ncard : ZMod p) ∈ I := by
  have hlt : Module.finrank F W < 3 := by
    have hlt' := Submodule.finrank_lt_finrank_of_lt hW
    simpa using hlt'
  have hcases : Module.finrank F W ≤ 1 ∨ Module.finrank F W = 2 := by omega
  rcases hcases with hle | h2
  · have hle1 := ncard_inter_projectivization_le_one_of_finrank_le_one hle S
    have h01 : (S ∩ (W.projectivization : Set (ℙ F (Fin 3 → F)))).ncard = 0 ∨
        (S ∩ (W.projectivization : Set (ℙ F (Fin 3 → F)))).ncard = 1 := by omega
    rcases h01 with hc | hc
    · simpa [hc] using h0
    · simpa [hc] using h1
  · exact hS W h2

/-- Projective automorphisms induced by linear equivalences of `Fin 3 → F` preserve
`HasLineInterMod`. -/
theorem hasLineInterMod_image_projectivizationMap_iff {F : Type*} [Field F]
    (p : ℕ) (I : Set (ZMod p)) (S : Set (ℙ F (Fin 3 → F)))
    (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    HasLineInterMod p I (Projectivization.map e.toLinearMap e.injective '' S) ↔
      HasLineInterMod p I S := by
  let f : ℙ F (Fin 3 → F) → ℙ F (Fin 3 → F) := Projectivization.map e.toLinearMap e.injective
  have hf_inj : Function.Injective f := Projectivization.map_injective _ e.injective
  have himage_inter : ∀ L : Submodule F (Fin 3 → F),
      (f '' S) ∩ (L.projectivization : Set (ℙ F (Fin 3 → F))) =
        f '' (S ∩ ((L.comap e.toLinearMap).projectivization : Set (ℙ F (Fin 3 → F)))) := by
    intro L
    ext P
    constructor
    · rintro ⟨⟨Q, hQS, rfl⟩, hPL⟩
      refine ⟨Q, ⟨hQS, ?_⟩, rfl⟩
      induction Q using Projectivization.ind with | h v hv =>
      change Projectivization.mk F (e v) _ ∈ L.projectivization at hPL
      rw [Submodule.mk_mem_projectivization_iff] at hPL
      exact hPL
    · rintro ⟨Q, ⟨hQS, hQL⟩, rfl⟩
      refine ⟨⟨Q, hQS, rfl⟩, ?_⟩
      induction Q using Projectivization.ind with | h v hv =>
      rw [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff] at hQL
      change Projectivization.mk F (e v) _ ∈ L.projectivization
      rw [Submodule.mk_mem_projectivization_iff]
      exact hQL
  constructor
  · intro h L hL
    have hL' : Module.finrank F (L.map e.toLinearMap) = 2 := by
      rw [← (e.submoduleMap L).finrank_eq, hL]
    have hspec := h (L.map e.toLinearMap) hL'
    have hcomap : (L.map e.toLinearMap).comap e.toLinearMap = L :=
      Submodule.comap_map_eq_of_injective e.injective L
    rw [himage_inter, hcomap, Set.ncard_image_of_injective _ hf_inj] at hspec
    exact hspec
  · intro h L hL
    have hcomap_eq : L.comap e.toLinearMap = L.map e.symm.toLinearMap := by
      ext v
      constructor
      · intro hv
        exact ⟨e v, hv, e.symm_apply_apply v⟩
      · rintro ⟨w, hw, rfl⟩
        simpa using hw
    have hL' : Module.finrank F (L.comap e.toLinearMap) = 2 := by
      rw [hcomap_eq, ← (e.symm.submoduleMap L).finrank_eq, hL]
    rw [himage_inter, Set.ncard_image_of_injective _ hf_inj]
    exact h (L.comap e.toLinearMap) hL'

end HasLineInterMod

/-! ### 2. Projective orthogonality counts over field extensions and incidence Gram matrix -/

section OrthogonalityAndGram

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The `F`-submodule of `Fin 3 → F` orthogonal to `w : Fin 3 → K` under the base-change map
`algebraMap F K`. -/
def extOrthoSubmodule (w : Fin 3 → K) : Submodule F (Fin 3 → F) :=
  LinearMap.ker
    ({ toFun := fun v : Fin 3 → F ↦ ∑ i : Fin 3, algebraMap F K (v i) * w i
       map_add' := fun u v ↦ by simp [add_mul, Finset.sum_add_distrib]
       map_smul' := fun c v ↦ by
         simp [Algebra.smul_def, mul_assoc, Finset.mul_sum] } : (Fin 3 → F) →ₗ[F] K)

theorem extOrthoSubmodule_def (w : Fin 3 → K) :
    extOrthoSubmodule (F := F) w =
      LinearMap.ker
        ({ toFun := fun v : Fin 3 → F ↦ ∑ i : Fin 3, algebraMap F K (v i) * w i
           map_add' := fun u v ↦ by simp [add_mul, Finset.sum_add_distrib]
           map_smul' := fun c v ↦ by
             simp [Algebra.smul_def, mul_assoc, Finset.mul_sum] } : (Fin 3 → F) →ₗ[F] K) :=
  rfl

@[simp, grind =]
theorem mem_extOrthoSubmodule_iff (w : Fin 3 → K) (v : Fin 3 → F) :
    v ∈ extOrthoSubmodule (F := F) w ↔ ∑ i : Fin 3, algebraMap F K (v i) * w i = 0 :=
  Iff.rfl

@[simp]
theorem extOrthoSubmodule_zero : extOrthoSubmodule (F := F) (0 : Fin 3 → K) = ⊤ := by
  ext v
  simp

/-- A nonzero vector `w : Fin 3 → K` cuts out a proper `F`-submodule `extOrthoSubmodule w < ⊤`. -/
theorem extOrthoSubmodule_lt_top_of_ne_zero {w : Fin 3 → K} (hw : w ≠ 0) :
    extOrthoSubmodule (F := F) w < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  classical
  have hmem : (Pi.single i (1 : F) : Fin 3 → F) ∈ extOrthoSubmodule (F := F) w := by
    rw [htop]
    trivial
  rw [mem_extOrthoSubmodule_iff] at hmem
  have hsum : ∑ j : Fin 3, algebraMap F K ((Pi.single i (1 : F) : Fin 3 → F) j) * w j = w i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi'
      exact (hi' (Finset.mem_univ i)).elim
  exact hi (hsum.symm.trans hmem)

/-- For `w = 0`, every point of `S` is orthogonal to `w`, so the orthogonal count equals
`S.ncard`. -/
theorem ncard_extOrtho_eq_of_eq_zero (S : Set (ℙ F (Fin 3 → F))) :
    {P ∈ S | ∑ i : Fin 3, algebraMap F K (P.rep i) * (0 : Fin 3 → K) i = 0}.ncard = S.ncard := by
  have hset : {P ∈ S | ∑ i : Fin 3, algebraMap F K (P.rep i) * (0 : Fin 3 → K) i = 0} = S := by
    ext P
    simp
  rw [hset]

/-- For a nonzero `w : Fin 3 → K`, if `S` satisfies `HasLineInterMod p I S` with `0 ∈ I` and
`1 ∈ I`, then the number of points in `S` orthogonal to `w` lies in `I` modulo `p`. -/
theorem ncard_extOrtho_mem_of_ne_zero {p : ℕ} {I : Set (ZMod p)}
    {S : Set (ℙ F (Fin 3 → F))} (hS : HasLineInterMod p I S)
    (h0 : (0 : ZMod p) ∈ I) (h1 : (1 : ZMod p) ∈ I) {w : Fin 3 → K} (hw : w ≠ 0) :
    ({P ∈ S | ∑ i : Fin 3, algebraMap F K (P.rep i) * w i = 0}.ncard : ZMod p) ∈ I := by
  have hset : {P ∈ S | ∑ i : Fin 3, algebraMap F K (P.rep i) * w i = 0} =
      S ∩ ((extOrthoSubmodule (F := F) w).projectivization : Set (ℙ F (Fin 3 → F))) := by
    ext P
    constructor
    · rintro ⟨hPS, hsum⟩
      refine ⟨hPS, ?_⟩
      rw [SetLike.mem_coe, ← P.mk_rep, Submodule.mk_mem_projectivization_iff,
        mem_extOrthoSubmodule_iff]
      exact hsum
    · rintro ⟨hPS, hPW⟩
      refine ⟨hPS, ?_⟩
      rw [SetLike.mem_coe, ← P.mk_rep, Submodule.mk_mem_projectivization_iff,
        mem_extOrthoSubmodule_iff] at hPW
      exact hPW
  rw [hset]
  exact hS.inter_subspace_ncard_mem h0 h1 (extOrthoSubmodule_lt_top_of_ne_zero hw)

/-- The `0`–`1` projective point–hyperplane incidence matrix over a semiring `R`, with rows indexed
by `Fin 3 → K` and columns indexed by `S × K`, where `S ⊆ ℙ F (Fin 3 → F)`. -/
noncomputable def projIncidenceMatrix {R : Type*} [Semiring R] [DecidableEq K]
    (S : Set (ℙ F (Fin 3 → F))) : Matrix (Fin 3 → K) (S × K) R :=
  Matrix.of fun x pu ↦
    if ∑ i : Fin 3, algebraMap F K (pu.1.val.rep i) * x i = pu.2 then 1 else 0

theorem projIncidenceMatrix_def {R : Type*} [Semiring R] [DecidableEq K]
    (S : Set (ℙ F (Fin 3 → F))) :
    projIncidenceMatrix (K := K) (R := R) S =
      Matrix.of fun x pu ↦
        if ∑ i : Fin 3, algebraMap F K (pu.1.val.rep i) * x i = pu.2 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem projIncidenceMatrix_apply {R : Type*} [Semiring R] [DecidableEq K]
    (S : Set (ℙ F (Fin 3 → F))) (x : Fin 3 → K) (pu : S × K) :
    projIncidenceMatrix (K := K) (R := R) S x pu =
      if ∑ i : Fin 3, algebraMap F K (pu.1.val.rep i) * x i = pu.2 then 1 else 0 :=
  rfl

/-- Gram matrix entry formula for the projective incidence matrix over an arbitrary semiring `R`:
`(B * Bᵀ) x y` counts the points `P ∈ S` orthogonal to `x - y`. -/
theorem projIncidenceMatrix_mul_transpose_apply {R : Type*} [Fintype K] [DecidableEq K]
    [Semiring R] (S : Set (ℙ F (Fin 3 → F))) [Fintype S] (x y : Fin 3 → K) :
    (projIncidenceMatrix (K := K) (R := R) S *
        (projIncidenceMatrix (K := K) (R := R) S)ᵀ) x y =
      ({P ∈ S | ∑ i : Fin 3, algebraMap F K (P.rep i) * (x i - y i) = 0}.ncard : R) := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ P : S,
      ∑ u : K,
        projIncidenceMatrix (K := K) (R := R) S x (P, u) *
          (projIncidenceMatrix (K := K) (R := R) S)ᵀ (P, u) y =
        if ∑ i : Fin 3, algebraMap F K (P.val.rep i) * (x i - y i) = 0 then (1 : R) else 0 := by
    intro P
    simp only [Matrix.transpose_apply, projIncidenceMatrix_apply]
    set sx : K := ∑ i : Fin 3, algebraMap F K (P.val.rep i) * x i
    set sy : K := ∑ i : Fin 3, algebraMap F K (P.val.rep i) * y i
    have hdiff : ∑ i : Fin 3, algebraMap F K (P.val.rep i) * (x i - y i) = sx - sy := by
      simp [sx, sy, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single sx]
    · simp only [↓reduceIte, one_mul, hdiff, sub_eq_zero]
      by_cases h : sx = sy <;> simp [h, eq_comm]
    · intro u _ hne
      simp [hne.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ sx)).elim
  simp_rw [hinner, Finset.sum_boole]
  congr 1
  let f : S → ℙ F (Fin 3 → F) := Subtype.val
  have hcard :
      (Finset.univ.filter fun P : S ↦
          ∑ i : Fin 3, algebraMap F K (P.val.rep i) * (x i - y i) = 0).card =
        (f '' ((Finset.univ.filter fun P : S ↦
            ∑ i : Fin 3, algebraMap F K (P.val.rep i) * (x i - y i) = 0) : Set S)).ncard := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  rw [hcard]
  congr 1
  ext P
  simp [f, and_comm]

/-- Every diagonal entry of `B * Bᵀ` equals `S.ncard` in `R`. -/
theorem projIncidenceMatrix_mul_transpose_diag {R : Type*} [Fintype K] [DecidableEq K]
    [Semiring R] (S : Set (ℙ F (Fin 3 → F))) [Fintype S] (x : Fin 3 → K) :
    (projIncidenceMatrix (K := K) (R := R) S *
        (projIncidenceMatrix (K := K) (R := R) S)ᵀ) x x = (S.ncard : R) := by
  rw [projIncidenceMatrix_mul_transpose_apply]
  have hset : {P ∈ S | ∑ i : Fin 3, algebraMap F K (P.rep i) * (x i - x i) = 0} = S := by
    ext P
    simp
  rw [hset]

/-- If `S` satisfies `HasLineInterMod p I S` with `0 ∈ I` and `1 ∈ I`, then every off-diagonal
entry of `B * Bᵀ` over `ZMod p` belongs to `I`. -/
theorem projIncidenceMatrix_mul_transpose_offDiag_mem [Fintype K] [DecidableEq K]
    {p : ℕ} {I : Set (ZMod p)} {S : Set (ℙ F (Fin 3 → F))} [Fintype S]
    (hS : HasLineInterMod p I S) (h0 : (0 : ZMod p) ∈ I) (h1 : (1 : ZMod p) ∈ I)
    {x y : Fin 3 → K} (hxy : x ≠ y) :
    (projIncidenceMatrix (K := K) (R := ZMod p) S *
        (projIncidenceMatrix (K := K) (R := ZMod p) S)ᵀ) x y ∈ I := by
  rw [projIncidenceMatrix_mul_transpose_apply]
  exact ncard_extOrtho_mem_of_ne_zero hS h0 h1 (sub_ne_zero.mpr hxy)

end OrthogonalityAndGram

/-! ### 3. Field-extension blowup lemma -/

section Blowup

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Coordinatewise base change from `Fin 3 → F` to `Fin 3 → K`. -/
private def embedVec : (Fin 3 → F) →ₗ[F] (Fin 3 → K) where
  toFun a i := algebraMap F K (a i)
  map_add' a b := by ext i; simp
  map_smul' c a := by ext i; simp [Algebra.smul_def]

private lemma embedVec_injective : Function.Injective (embedVec (F := F) (K := K)) := by
  intro a b hab
  ext i
  exact (algebraMap F K).injective (congrFun hab i)

private lemma blowup_gen_ne_zero (pb : PowerBasis F K) (hdim : 3 ≤ pb.dim) : pb.gen ≠ 0 := by
  intro h0
  have h1 : pb.basis ⟨1, by omega⟩ = 0 := by
    simp [PowerBasis.coe_basis, h0]
  exact pb.basis.ne_zero ⟨1, by omega⟩ h1

private lemma blowup_linIndep_pows (pb : PowerBasis F K) (hdim : 3 ≤ pb.dim) (d : Fin 3 → F)
    (h : algebraMap F K (d 0) * pb.gen + algebraMap F K (d 1) * pb.gen ^ 2 +
      algebraMap F K (d 2) * pb.gen ^ 3 = 0) : d = 0 := by
  have hα : pb.gen ≠ 0 := blowup_gen_ne_zero pb hdim
  have hfac : (algebraMap F K (d 0) * pb.gen ^ 0 + algebraMap F K (d 1) * pb.gen ^ 1 +
      algebraMap F K (d 2) * pb.gen ^ 2) * pb.gen = 0 := by
    simpa [pow_succ, pow_zero, mul_add, add_mul, mul_assoc] using h
  have hsum0 : algebraMap F K (d 0) * pb.gen ^ 0 + algebraMap F K (d 1) * pb.gen ^ 1 +
      algebraMap F K (d 2) * pb.gen ^ 2 = 0 :=
    (mul_eq_zero.mp hfac).resolve_right hα
  have hcomb : d 0 • pb.basis ⟨0, by omega⟩ + d 1 • pb.basis ⟨1, by omega⟩ +
      d 2 • pb.basis ⟨2, by omega⟩ = 0 := by
    simpa [Algebra.smul_def, PowerBasis.coe_basis] using hsum0
  ext j
  have hrepr := congrArg (fun x ↦ pb.basis.repr x ⟨j.val, by omega⟩) hcomb
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, map_zero, FunLike.coe_zero,
    Pi.zero_apply] at hrepr
  fin_cases j <;> simpa using hrepr

private lemma blowup_not_smul_v0 (pb : PowerBasis F K) (hdim : 3 ≤ pb.dim) {a : Fin 3 → F}
    (ha : a ≠ 0) (u : K) :
    embedVec (F := F) (K := K) a - u • ![pb.gen, pb.gen ^ 2, pb.gen ^ 3] ≠ 0 := by
  intro heq
  have hα : pb.gen ≠ 0 := blowup_gen_ne_zero pb hdim
  have h0 : algebraMap F K (a 0) = u * pb.gen := by
    simpa [embedVec, sub_eq_zero] using congrFun heq 0
  have h1 : algebraMap F K (a 1) = u * pb.gen ^ 2 := by
    simpa [embedVec, sub_eq_zero] using congrFun heq 1
  have h2 : algebraMap F K (a 2) = u * pb.gen ^ 3 := by
    simpa [embedVec, sub_eq_zero] using congrFun heq 2
  have hrel : algebraMap F K (-a 1) * pb.gen + algebraMap F K (a 0) * pb.gen ^ 2 +
      algebraMap F K (0 : F) * pb.gen ^ 3 = 0 := by
    rw [map_neg, map_zero, zero_mul, add_zero, h0, h1]
    ring
  have hd0 := blowup_linIndep_pows pb hdim ![-a 1, a 0, 0] hrel
  have ha0 : a 0 = 0 := by simpa using congrFun hd0 1
  have hu : u = 0 := by
    have : u * pb.gen = 0 := by rw [← h0, ha0, map_zero]
    exact (mul_eq_zero.mp this).resolve_right hα
  have ha1 : a 1 = 0 := (algebraMap F K).injective (by rw [h1, hu, zero_mul, map_zero])
  have ha2 : a 2 = 0 := (algebraMap F K).injective (by rw [h2, hu, zero_mul, map_zero])
  apply ha
  ext i
  fin_cases i <;> assumption

private lemma blowup_repr_zero_mul_pow_eq_zero (pb : PowerBasis F K) {k : ℕ} (hk : k + 3 ≤ pb.dim)
    {u : K} (hu : u ∈ Submodule.span F (Set.range fun j : Fin k ↦ pb.gen ^ (j : ℕ)))
    {r : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    pb.basis.repr (u * pb.gen ^ r) ⟨0, by omega⟩ = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩
    have hjr : (j : ℕ) + r < pb.dim := by omega
    have hpow : pb.gen ^ (j : ℕ) * pb.gen ^ r = pb.basis ⟨(j : ℕ) + r, hjr⟩ := by
      simp [PowerBasis.coe_basis, pow_add]
    rw [hpow, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    intro hne
    have : (j : ℕ) + r = 0 := congrArg Fin.val hne.symm
    omega
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [add_mul, map_add, add_apply, ihx, ihy, add_zero]
  | smul c x _ ihx =>
    rw [smul_mul_assoc, map_smul, smul_apply, ihx, smul_zero]

private lemma blowup_one_not_mem_span (pb : PowerBasis F K) {k : ℕ} (hk : k + 3 ≤ pb.dim)
    (z : Fin 3 → K)
    (hz : ∀ i : Fin 3, z i ∈ Submodule.span F (Set.range fun j : Fin k ↦ pb.gen ^ (j : ℕ))) :
    z 0 * pb.gen + z 1 * pb.gen ^ 2 + z 2 * pb.gen ^ 3 ≠ 1 := by
  intro heq
  have h0 : pb.basis.repr (z 0 * pb.gen ^ 1) ⟨0, by omega⟩ = 0 :=
    blowup_repr_zero_mul_pow_eq_zero pb hk (hz 0) (by omega) (by omega)
  have h1 : pb.basis.repr (z 1 * pb.gen ^ 2) ⟨0, by omega⟩ = 0 :=
    blowup_repr_zero_mul_pow_eq_zero pb hk (hz 1) (by omega) (by omega)
  have h2 : pb.basis.repr (z 2 * pb.gen ^ 3) ⟨0, by omega⟩ = 0 :=
    blowup_repr_zero_mul_pow_eq_zero pb hk (hz 2) (by omega) (by omega)
  have hrepr := congrArg (fun x ↦ pb.basis.repr x ⟨0, by omega⟩) heq
  have hone : (1 : K) = pb.basis ⟨0, by omega⟩ := by
    simp [PowerBasis.coe_basis]
  rw [map_add, map_add, add_apply, add_apply, show z 0 * pb.gen = z 0 * pb.gen ^ 1
    by simp, h0, h1, h2, zero_add, zero_add, hone, Module.Basis.repr_self,
    Finsupp.single_eq_same] at hrepr
  exact zero_ne_one hrepr

private lemma blowup_eq_projectivization_of_cross_zero {a b : Fin 3 → F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : a 1 * b 2 - a 2 * b 1 = 0)
    (h1 : a 2 * b 0 - a 0 * b 2 = 0)
    (h2 : a 0 * b 1 - a 1 * b 0 = 0) :
    Projectivization.mk F a ha = Projectivization.mk F b hb := by
  rw [Projectivization.mk_eq_mk_iff']
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
  refine ⟨a i * (b i)⁻¹, ?_⟩
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  have hmul : a i * b j = a j * b i := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination h2
    · linear_combination -h1
    · linear_combination -h2
    · linear_combination h0
    · linear_combination h1
    · linear_combination -h0
  calc
    a i * (b i)⁻¹ * b j = (a i * b j) * (b i)⁻¹ := by ring
    _ = (a j * b i) * (b i)⁻¹ := by rw [hmul]
    _ = a j := by rw [mul_assoc, mul_inv_cancel₀ hi, mul_one]

private lemma blowup_eq_of_embed_smul {P Q : ℙ F (Fin 3 → F)} {c : K}
    (h : embedVec (F := F) (K := K) P.rep = c • embedVec (F := F) (K := K) Q.rep) :
    P = Q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp Q.rep_ne_zero
  have hci : algebraMap F K (P.rep i) = c * algebraMap F K (Q.rep i) := by
    simpa [embedVec] using congrFun h i
  have hqi : algebraMap F K (Q.rep i) ≠ 0 :=
    fun h0 ↦ hi ((algebraMap F K).injective (by simpa using h0))
  have hc : c = algebraMap F K (P.rep i * (Q.rep i)⁻¹) := by
    rw [map_mul, map_inv₀, hci, mul_assoc, mul_inv_cancel₀ hqi, mul_one]
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨P.rep i * (Q.rep i)⁻¹, ?_⟩
  ext j
  apply (algebraMap F K).injective
  have hj := congrFun h j
  simp only [embedVec, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul] at hj ⊢
  rw [map_mul, ← hc, hj]

private lemma blowup_pt_injective (pb : PowerBasis F K) (hdim : 3 ≤ pb.dim)
    {P Q : ℙ F (Fin 3 → F)} {u₁ u₂ : K}
    (h : Projectivization.mk K
        (embedVec (F := F) (K := K) P.rep - u₁ • ![pb.gen, pb.gen ^ 2, pb.gen ^ 3])
        (blowup_not_smul_v0 pb hdim P.rep_ne_zero u₁) =
      Projectivization.mk K
        (embedVec (F := F) (K := K) Q.rep - u₂ • ![pb.gen, pb.gen ^ 2, pb.gen ^ 3])
        (blowup_not_smul_v0 pb hdim Q.rep_ne_zero u₂)) :
    P = Q ∧ u₁ = u₂ := by
  set v₀ : Fin 3 → K := ![pb.gen, pb.gen ^ 2, pb.gen ^ 3]
  rw [Projectivization.mk_eq_mk_iff] at h
  obtain ⟨c, hc⟩ := h
  set a : Fin 3 → F := P.rep
  set b : Fin 3 → F := Q.rep
  set t : K := u₁ - (c : K) * u₂
  have hdiff : embedVec (F := F) (K := K) a - (c : K) • embedVec (F := F) (K := K) b = t • v₀ := by
    ext i
    have hi := congrFun hc i
    simp only [Units.smul_def, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, t] at hi ⊢
    linear_combination -hi
  have ht0 : t = 0 := by
    by_contra ht
    let d : Fin 3 → F := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
    have hdot : t * (algebraMap F K (d 0) * pb.gen + algebraMap F K (d 1) * pb.gen ^ 2 +
        algebraMap F K (d 2) * pb.gen ^ 3) = 0 := by
      have h0 := congrFun hdiff 0
      have h1 := congrFun hdiff 1
      have h2 := congrFun hdiff 2
      simp only [embedVec, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, v₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      have hd0 : algebraMap F K (d 0) = algebraMap F K (a 1) * algebraMap F K (b 2) -
          algebraMap F K (a 2) * algebraMap F K (b 1) := by simp [d]
      have hd1 : algebraMap F K (d 1) = algebraMap F K (a 2) * algebraMap F K (b 0) -
          algebraMap F K (a 0) * algebraMap F K (b 2) := by simp [d]
      have hd2 : algebraMap F K (d 2) = algebraMap F K (a 0) * algebraMap F K (b 1) -
          algebraMap F K (a 1) * algebraMap F K (b 0) := by simp [d]
      rw [hd0, hd1, hd2]
      linear_combination -(algebraMap F K (a 1) * algebraMap F K (b 2) -
          algebraMap F K (a 2) * algebraMap F K (b 1)) * h0 -
        (algebraMap F K (a 2) * algebraMap F K (b 0) -
          algebraMap F K (a 0) * algebraMap F K (b 2)) * h1 -
        (algebraMap F K (a 0) * algebraMap F K (b 1) -
          algebraMap F K (a 1) * algebraMap F K (b 0)) * h2
    have hlin : algebraMap F K (d 0) * pb.gen + algebraMap F K (d 1) * pb.gen ^ 2 +
        algebraMap F K (d 2) * pb.gen ^ 3 = 0 :=
      (mul_eq_zero.mp hdot).resolve_left ht
    have hdzero : d = 0 := blowup_linIndep_pows pb hdim d hlin
    have hPQ : P = Q := by
      rw [← P.mk_rep, ← Q.mk_rep]
      exact blowup_eq_projectivization_of_cross_zero P.rep_ne_zero Q.rep_ne_zero
        (congrFun hdzero 0) (congrFun hdzero 1) (congrFun hdzero 2)
    have hab : a = b := congrArg Projectivization.rep hPQ
    rw [hab] at hdiff
    have h1c : (1 - (c : K)) • embedVec (F := F) (K := K) b = t • v₀ := by
      simpa [sub_smul, one_smul] using hdiff
    have hv0_ne : v₀ ≠ 0 := by
      intro hv0
      exact blowup_gen_ne_zero pb hdim (by simpa [v₀] using congrFun hv0 0)
    have h1c_ne : (1 : K) - (c : K) ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at h1c
      exact smul_ne_zero ht hv0_ne h1c.symm
    have hbad : embedVec (F := F) (K := K) b - ((1 - (c : K))⁻¹ * t) • v₀ = 0 := by
      rw [mul_smul, ← h1c, smul_smul, inv_mul_cancel₀ h1c_ne, one_smul, sub_self]
    exact blowup_not_smul_v0 pb hdim Q.rep_ne_zero ((1 - (c : K))⁻¹ * t) hbad
  have hembed : embedVec (F := F) (K := K) a = (c : K) • embedVec (F := F) (K := K) b :=
    sub_eq_zero.mp (by rw [hdiff, ht0, zero_smul])
  have hPQ : P = Q := blowup_eq_of_embed_smul hembed
  have hab : a = b := congrArg Projectivization.rep hPQ
  rw [hab] at hembed
  have hc1 : (c : K) = 1 := by
    have hne : embedVec (F := F) (K := K) b ≠ 0 := by
      intro h0
      rw [← map_zero (embedVec (F := F) (K := K))] at h0
      exact Q.rep_ne_zero (embedVec_injective h0)
    have hsub : ((1 : K) - (c : K)) • embedVec (F := F) (K := K) b = 0 := by
      rw [sub_smul, one_smul, ← hembed, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)).symm
  have hu : u₁ = u₂ := by
    have : u₁ - (1 : K) * u₂ = 0 := by simpa [t, hc1] using ht0
    simpa [sub_eq_zero] using this
  exact ⟨hPQ, hu⟩

private lemma blowup_line_through_V_unique (pb : PowerBasis F K) (hdim : 3 ≤ pb.dim)
    {L : Submodule K (Fin 3 → K)} (hL : Module.finrank K L = 2)
    (hv0L : ![pb.gen, pb.gen ^ 2, pb.gen ^ 3] ∈ L)
    {P Q : ℙ F (Fin 3 → F)}
    (hPL : embedVec (F := F) (K := K) P.rep ∈ L)
    (hQL : embedVec (F := F) (K := K) Q.rep ∈ L) : P = Q := by
  by_contra hPQ
  set a : Fin 3 → F := P.rep
  set b : Fin 3 → F := Q.rep
  set ea : Fin 3 → K := embedVec (F := F) (K := K) a
  set eb : Fin 3 → K := embedVec (F := F) (K := K) b
  have hli : LinearIndependent K ![ea, eb] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • ea + g 1 • eb = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg0 : g 0 = 0 := by
      by_contra h0
      have heq : ea = (-(g 0)⁻¹ * g 1) • eb := by
        have : g 0 • ea = -(g 1 • eb) := eq_neg_of_add_eq_zero_left hsum
        calc
          ea = (g 0)⁻¹ • (g 0 • ea) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          _ = (g 0)⁻¹ • (-(g 1 • eb)) := by rw [this]
          _ = (-(g 0)⁻¹ * g 1) • eb := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
      exact hPQ (blowup_eq_of_embed_smul heq)
    have hg1 : g 1 = 0 := by
      rw [hg0, zero_smul, zero_add] at hsum
      have heb : eb ≠ 0 := by
        intro h0
        rw [← map_zero (embedVec (F := F) (K := K))] at h0
        exact Q.rep_ne_zero (embedVec_injective h0)
      exact (smul_eq_zero.mp hsum).resolve_right heb
    intro i
    fin_cases i <;> assumption
  let S2 : Submodule K (Fin 3 → K) := Submodule.span K {ea, eb}
  have hS2_le : S2 ≤ L := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact hPL
    · exact hQL
  have hS2_finrank : Module.finrank K S2 = 2 := by
    have hrange : Set.range ![ea, eb] = {ea, eb} := by
      ext x
      simp [or_comm]
    rw [show S2 = Submodule.span K (Set.range ![ea, eb]) by simp [S2, hrange],
      finrank_span_eq_card hli, Fintype.card_fin]
  have hS2_eq : S2 = L := Submodule.eq_of_le_of_finrank_eq hS2_le (by rw [hS2_finrank, hL])
  have hv0S2 : ![pb.gen, pb.gen ^ 2, pb.gen ^ 3] ∈ S2 := hS2_eq.symm ▸ hv0L
  rw [show S2 = (K ∙ ea) ⊔ (K ∙ eb) by simp [S2, Submodule.span_insert],
    Submodule.mem_sup] at hv0S2
  rcases hv0S2 with ⟨_, hxa, _, hxb, hcomb⟩
  rw [Submodule.mem_span_singleton] at hxa hxb
  rcases hxa with ⟨c₁, rfl⟩
  rcases hxb with ⟨c₂, rfl⟩
  let d : Fin 3 → F := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
  have hlin : algebraMap F K (d 0) * pb.gen + algebraMap F K (d 1) * pb.gen ^ 2 +
      algebraMap F K (d 2) * pb.gen ^ 3 = 0 := by
    have h0 := congrFun hcomb 0
    have h1 := congrFun hcomb 1
    have h2 := congrFun hcomb 2
    simp only [ea, eb, embedVec, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hd0 : algebraMap F K (d 0) = algebraMap F K (a 1) * algebraMap F K (b 2) -
        algebraMap F K (a 2) * algebraMap F K (b 1) := by simp [d]
    have hd1 : algebraMap F K (d 1) = algebraMap F K (a 2) * algebraMap F K (b 0) -
        algebraMap F K (a 0) * algebraMap F K (b 2) := by simp [d]
    have hd2 : algebraMap F K (d 2) = algebraMap F K (a 0) * algebraMap F K (b 1) -
        algebraMap F K (a 1) * algebraMap F K (b 0) := by simp [d]
    rw [hd0, hd1, hd2, ← h2, ← h1, ← h0]
    ring
  have hdzero : d = 0 := blowup_linIndep_pows pb hdim d hlin
  apply hPQ
  rw [← P.mk_rep, ← Q.mk_rep]
  exact blowup_eq_projectivization_of_cross_zero P.rep_ne_zero Q.rep_ne_zero
    (congrFun hdzero 0) (congrFun hdzero 1) (congrFun hdzero 2)

private lemma blowup_line_avoid_V_functional {L : Submodule K (Fin 3 → K)}
    (hL : Module.finrank K L = 2) {v₀ : Fin 3 → K} (hv0 : v₀ ∉ L) :
    ∃ ψ : (Fin 3 → K) →ₗ[K] K, (∀ x, x ∈ L ↔ ψ x = 0) ∧ ψ v₀ = 1 := by
  have hq : Module.finrank K ((Fin 3 → K) ⧸ L) = 1 := by
    have hadd := Submodule.finrank_quotient_add_finrank L
    have h3 : Module.finrank K (Fin 3 → K) = 3 := by simp
    omega
  let e : ((Fin 3 → K) ⧸ L) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hq, Module.finrank_self])
  let φ : (Fin 3 → K) →ₗ[K] K := e.toLinearMap.comp L.mkQ
  have hker : ∀ x, x ∈ L ↔ φ x = 0 := by
    intro x
    simp [φ, Submodule.Quotient.mk_eq_zero]
  have hφv0 : φ v₀ ≠ 0 := fun h ↦ hv0 ((hker v₀).mpr h)
  refine ⟨(φ v₀)⁻¹ • φ, ?_, ?_⟩
  · intro x
    rw [hker x, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero]
    simp [inv_ne_zero hφv0]
  · simp [inv_mul_cancel₀ hφv0]

private lemma blowup_avoid_V_inter_mem (pb : PowerBasis F K)
    {p k : ℕ} (hk : k + 3 ≤ pb.dim) {I : Set (ZMod p)} (h0 : (0 : ZMod p) ∈ I)
    (h1 : (1 : ZMod p) ∈ I) {S : Set (ℙ F (Fin 3 → F))} (hS : HasLineInterMod p I S)
    {L : Submodule K (Fin 3 → K)} (hL : Module.finrank K L = 2)
    (hv0L : ![pb.gen, pb.gen ^ 2, pb.gen ^ 3] ∉ L) :
    let U : Submodule F K := Submodule.span F (Set.range fun j : Fin k ↦ pb.gen ^ (j : ℕ))
    let pt : ℙ F (Fin 3 → F) × U → ℙ K (Fin 3 → K) := fun Pu ↦
      Projectivization.mk K
        (embedVec (F := F) (K := K) Pu.1.rep - (Pu.2 : K) • ![pb.gen, pb.gen ^ 2, pb.gen ^ 3])
        (blowup_not_smul_v0 pb (by omega) Pu.1.rep_ne_zero (Pu.2 : K))
    (((pt '' (S ×ˢ (Set.univ : Set U))) ∩
        (L.projectivization : Set (ℙ K (Fin 3 → K)))).ncard : ZMod p) ∈ I := by
  classical
  intro U pt
  have hdim3 : 3 ≤ pb.dim := by omega
  have hpt_inj : Function.Injective pt := by
    rintro ⟨P, u₁⟩ ⟨Q, u₂⟩ h
    obtain ⟨hPQ, hu⟩ := blowup_pt_injective pb hdim3 h
    exact Prod.ext hPQ (Subtype.ext hu)
  obtain ⟨ψ, hψ_ker, hψ_v0⟩ := blowup_line_avoid_V_functional hL hv0L
  let W : Submodule F (Fin 3 → F) :=
    U.comap ((ψ.restrictScalars F).comp (embedVec (F := F) (K := K)))
  have hW_lt : W < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    let z : Fin 3 → K := fun i ↦ ψ (Pi.single i 1)
    have hz : ∀ i : Fin 3, z i ∈ U := by
      intro i
      have hmem : (Pi.single i (1 : F) : Fin 3 → F) ∈ W := by rw [htop]; trivial
      have hemb : embedVec (F := F) (K := K) (Pi.single i (1 : F)) = Pi.single i (1 : K) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [embedVec]
        · simp [embedVec, Pi.single_eq_of_ne hji]
      simpa [W, z, hemb] using hmem
    have hv0_decomp : ![pb.gen, pb.gen ^ 2, pb.gen ^ 3] = pb.gen • Pi.single 0 (1 : K) +
        pb.gen ^ 2 • Pi.single 1 (1 : K) + pb.gen ^ 3 • Pi.single 2 (1 : K) := by
      ext i
      fin_cases i <;> simp
    have hsum1 : z 0 * pb.gen + z 1 * pb.gen ^ 2 + z 2 * pb.gen ^ 3 = 1 := by
      have := congrArg ψ hv0_decomp
      rw [hψ_v0, map_add, map_add, map_smul, map_smul, map_smul] at this
      simpa [z, smul_eq_mul, mul_comm] using this.symm
    exact blowup_one_not_mem_span pb hk z hz hsum1
  let g : {P : ℙ F (Fin 3 → F) // P ∈ S ∩ (W.projectivization : Set (ℙ F (Fin 3 → F)))} →
      ℙ K (Fin 3 → K) := fun P ↦
    pt (P.val, ⟨ψ (embedVec (F := F) (K := K) P.val.rep), by
      have hPW := P.property.2
      rw [SetLike.mem_coe, ← P.val.mk_rep, Submodule.mk_mem_projectivization_iff] at hPW
      exact hPW⟩)
  have hg_inj : Function.Injective g := fun P Q h ↦ Subtype.ext (Prod.mk.inj (hpt_inj h)).1
  have hg_range : Set.range g =
      (pt '' (S ×ˢ (Set.univ : Set U))) ∩ (L.projectivization : Set (ℙ K (Fin 3 → K))) := by
    ext X
    constructor
    · rintro ⟨P, rfl⟩
      refine ⟨⟨(P.val, _), ⟨P.property.1, Set.mem_univ _⟩, rfl⟩, ?_⟩
      change Projectivization.mk K _ _ ∈ L.projectivization
      rw [Submodule.mk_mem_projectivization_iff, hψ_ker, map_sub, map_smul, hψ_v0,
        smul_eq_mul, mul_one, sub_self]
    · rintro ⟨⟨⟨P, u⟩, ⟨hPS, _⟩, rfl⟩, hXL⟩
      change Projectivization.mk K _ _ ∈ L.projectivization at hXL
      rw [Submodule.mk_mem_projectivization_iff, hψ_ker, map_sub, map_smul, hψ_v0,
        smul_eq_mul, mul_one, sub_eq_zero] at hXL
      have hPW : P ∈ (W.projectivization : Set (ℙ F (Fin 3 → F))) := by
        rw [SetLike.mem_coe, ← P.mk_rep, Submodule.mk_mem_projectivization_iff]
        change ψ (embedVec (F := F) (K := K) P.rep) ∈ U
        rw [hXL]
        exact u.property
      refine ⟨⟨P, ⟨hPS, hPW⟩⟩, ?_⟩
      dsimp only [g]
      congr 1
      exact Prod.ext rfl (Subtype.ext hXL)
  have hcard_eq :
      ((pt '' (S ×ˢ (Set.univ : Set U))) ∩ (L.projectivization : Set (ℙ K (Fin 3 → K)))).ncard =
        (S ∩ (W.projectivization : Set (ℙ F (Fin 3 → F)))).ncard := by
    rw [← hg_range, Set.ncard_range_of_injective hg_inj, Nat.card_coe_set_eq]
  rw [hcard_eq]
  exact hS.inter_subspace_ncard_mem h0 h1 hW_lt

/-- General field-extension blowup lemma: given a finite field extension `K / F` with
`k + 3 ≤ Module.finrank F K`, a residue set `I : Set (ZMod p)` containing `0` and `1`, a point set
`S ⊆ ℙ F (Fin 3 → F)` satisfying `HasLineInterMod p I S`, and `ε ≤ 1` such that
`(Nat.card F ^ k + ε : ZMod p) ∈ I`, there exists a point set `S' ⊆ ℙ K (Fin 3 → K)` of
cardinality `Nat.card F ^ k * S.ncard + ε` satisfying `HasLineInterMod p I S'`. -/
theorem exists_blowup_hasLineInterMod [Finite F] [Finite K] {p : ℕ} {I : Set (ZMod p)}
    (h0 : (0 : ZMod p) ∈ I) (h1 : (1 : ZMod p) ∈ I)
    {S : Set (ℙ F (Fin 3 → F))} (hS : HasLineInterMod p I S) {k : ℕ}
    (hk : k + 3 ≤ Module.finrank F K) {ε : ℕ} (hε : ε ≤ 1)
    (hres : ((Nat.card F ^ k + ε : ℕ) : ZMod p) ∈ I) :
    ∃ S' : Set (ℙ K (Fin 3 → K)),
      S'.ncard = Nat.card F ^ k * S.ncard + ε ∧ HasLineInterMod p I S' := by
  classical
  have : FiniteDimensional F K := Module.Finite.of_finite
  let pb : PowerBasis F K := Field.powerBasisOfFiniteOfSeparable F K
  have hpb_dim : pb.dim = Module.finrank F K := pb.finrank.symm
  have hk_pb : k + 3 ≤ pb.dim := hpb_dim ▸ hk
  have hdim3 : 3 ≤ pb.dim := by omega
  let U : Submodule F K := Submodule.span F (Set.range fun j : Fin k ↦ pb.gen ^ (j : ℕ))
  have hU_card : Nat.card U = Nat.card F ^ k := by
    have hli : LinearIndependent F (fun j : Fin k ↦ pb.gen ^ (j : ℕ)) := by
      have hcomp := pb.basis.linearIndependent.comp (Fin.castLE (by omega : k ≤ pb.dim))
        (Fin.castLE_injective _)
      convert hcomp using 1
      ext j
      simp [PowerBasis.coe_basis]
    have hfr : Module.finrank F U = k := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    rw [Module.natCard_eq_pow_finrank (K := F), hfr]
  let v₀ : Fin 3 → K := ![pb.gen, pb.gen ^ 2, pb.gen ^ 3]
  have hv₀_ne : v₀ ≠ 0 := by
    intro h
    exact blowup_gen_ne_zero pb hdim3 (by simpa [v₀] using congrFun h 0)
  let V : ℙ K (Fin 3 → K) := Projectivization.mk K v₀ hv₀_ne
  let pt : ℙ F (Fin 3 → F) × U → ℙ K (Fin 3 → K) := fun Pu ↦
    Projectivization.mk K (embedVec (F := F) (K := K) Pu.1.rep - (Pu.2 : K) • v₀)
      (blowup_not_smul_v0 pb hdim3 Pu.1.rep_ne_zero (Pu.2 : K))
  have hpt_inj : Function.Injective pt := by
    rintro ⟨P, u₁⟩ ⟨Q, u₂⟩ h
    obtain ⟨hPQ, hu⟩ := blowup_pt_injective pb hdim3 h
    exact Prod.ext hPQ (Subtype.ext hu)
  have hpt_ne_V : ∀ Pu : ℙ F (Fin 3 → F) × U, pt Pu ≠ V := by
    rintro ⟨P, u⟩ heq
    rw [Projectivization.mk_eq_mk_iff] at heq
    obtain ⟨c, hc⟩ := heq
    have hbad : embedVec (F := F) (K := K) P.rep - ((u : K) + (c : K)) • v₀ = 0 := by
      rw [add_smul, ← sub_sub, sub_eq_zero]
      simpa [Units.smul_def] using hc.symm
    exact blowup_not_smul_v0 pb hdim3 P.rep_ne_zero ((u : K) + (c : K)) hbad
  let base : Set (ℙ K (Fin 3 → K)) := pt '' (S ×ˢ (Set.univ : Set U))
  let S' : Set (ℙ K (Fin 3 → K)) := if ε = 1 then insert V base else base
  have hV_notMem_base : V ∉ base := by
    rintro ⟨Pu, _, hPu⟩
    exact hpt_ne_V Pu hPu
  refine ⟨S', ?_, ?_⟩
  · have hbase_card : base.ncard = Nat.card F ^ k * S.ncard := by
      rw [Set.ncard_image_of_injective _ hpt_inj, Set.ncard_prod, Set.ncard_univ, hU_card,
        mul_comm]
    have hε01 : ε = 0 ∨ ε = 1 := by omega
    rcases hε01 with rfl | rfl
    · simp [S', hbase_card]
    · simp only [S', ↓reduceIte]
      rw [Set.ncard_insert_of_notMem hV_notMem_base, hbase_card]
  · intro L hL
    by_cases hv0L : v₀ ∈ L
    · have hVL : V ∈ (L.projectivization : Set (ℙ K (Fin 3 → K))) := by
        change Projectivization.mk K v₀ hv₀_ne ∈ L.projectivization
        rw [Submodule.mk_mem_projectivization_iff]
        exact hv0L
      have hpt_mem_L : ∀ (P : ℙ F (Fin 3 → F)) (u : U),
          pt (P, u) ∈ (L.projectivization : Set (ℙ K (Fin 3 → K))) ↔
            embedVec (F := F) (K := K) P.rep ∈ L := by
        intro P u
        change Projectivization.mk K _ _ ∈ L.projectivization ↔ _
        rw [Submodule.mk_mem_projectivization_iff]
        exact ⟨fun hsub ↦ by simpa using L.add_mem hsub (L.smul_mem (u : K) hv0L),
          fun hP ↦ L.sub_mem hP (L.smul_mem (u : K) hv0L)⟩
      by_cases hex : ∃ P ∈ S, embedVec (F := F) (K := K) P.rep ∈ L
      · obtain ⟨P₀, hP₀S, hP₀L⟩ := hex
        have hbase_inter : base ∩ (L.projectivization : Set (ℙ K (Fin 3 → K))) =
            Set.range (fun u : U ↦ pt (P₀, u)) := by
          ext X
          constructor
          · rintro ⟨⟨⟨P, u⟩, ⟨hPS, _⟩, rfl⟩, hXL⟩
            have hPL : embedVec (F := F) (K := K) P.rep ∈ L := (hpt_mem_L P u).mp hXL
            have hPP₀ : P = P₀ := blowup_line_through_V_unique pb hdim3 hL hv0L hPL hP₀L
            exact ⟨u, by rw [hPP₀]⟩
          · rintro ⟨u, rfl⟩
            exact ⟨⟨(P₀, u), ⟨hP₀S, Set.mem_univ u⟩, rfl⟩, (hpt_mem_L P₀ u).mpr hP₀L⟩
        have hfiber_card : (base ∩ (L.projectivization : Set (ℙ K (Fin 3 → K)))).ncard =
            Nat.card F ^ k := by
          rw [hbase_inter, Set.ncard_range_of_injective
            (fun u₁ u₂ h ↦ (Prod.mk.inj (hpt_inj h)).2), hU_card]
        have hε01 : ε = 0 ∨ ε = 1 := by omega
        rcases hε01 with rfl | rfl
        · simp only [S', zero_ne_one, ↓reduceIte, hfiber_card]
          simpa using hres
        · simp only [S', ↓reduceIte]
          have hnotMem : V ∉ base ∩ (L.projectivization : Set (ℙ K (Fin 3 → K))) :=
            fun h ↦ hV_notMem_base h.1
          rw [Set.insert_inter_of_mem hVL, Set.ncard_insert_of_notMem hnotMem, hfiber_card]
          exact hres
      · have hbase_inter : base ∩ (L.projectivization : Set (ℙ K (Fin 3 → K))) = ∅ := by
          ext X
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨⟨P, u⟩, ⟨hPS, _⟩, rfl⟩, hXL⟩
          exact hex ⟨P, hPS, (hpt_mem_L P u).mp hXL⟩
        have hε01 : ε = 0 ∨ ε = 1 := by omega
        rcases hε01 with rfl | rfl
        · simp only [S', zero_ne_one, ↓reduceIte, hbase_inter, Set.ncard_empty, Nat.cast_zero]
          exact h0
        · simp only [S', ↓reduceIte, Set.insert_inter_of_mem hVL, hbase_inter]
          simpa using h1
    · have hVL : V ∉ (L.projectivization : Set (ℙ K (Fin 3 → K))) := by
        intro hmem
        change Projectivization.mk K v₀ hv₀_ne ∈ L.projectivization at hmem
        rw [Submodule.mk_mem_projectivization_iff] at hmem
        exact hv0L hmem
      have hS'_inter : S' ∩ (L.projectivization : Set (ℙ K (Fin 3 → K))) =
          base ∩ (L.projectivization : Set (ℙ K (Fin 3 → K))) := by
        have hε01 : ε = 0 ∨ ε = 1 := by omega
        rcases hε01 with rfl | rfl
        · simp [S']
        · simp [S', Set.insert_inter_of_notMem hVL]
      rw [hS'_inter]
      exact blowup_avoid_V_inter_mem pb hk_pb h0 h1 hS hL hv0L

end Blowup

/-! ### 4. Existence of degree-`m` finite field extensions -/

section FiniteExtension

/-- For any finite field `F` in universe `u` and any positive integer `m`, there exists a finite
field extension `K` of `F` in the same universe `u` of degree `m` and cardinality
`Nat.card F ^ m`. -/
theorem exists_finite_extension_card.{u} (F : Type u) [Field F] [Finite F] {m : ℕ} (hm : 0 < m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra F K),
      Module.finrank F K = m ∧ Nat.card K = Nat.card F ^ m := by
  classical
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨p₀, hp₀_char⟩ := CharP.exists F
  have : CharP F p₀ := hp₀_char
  obtain ⟨e, hp₀_prime, hcardF⟩ := FiniteField.card F p₀
  have : Fact p₀.Prime := ⟨hp₀_prime⟩
  have : Algebra (ZMod p₀) F := ZMod.algebra F p₀
  have he_pos : 0 < (e : ℕ) := e.pos
  have he_finrank : Module.finrank (ZMod p₀) F = e := by
    have hpow : p₀ ^ Module.finrank (ZMod p₀) F = p₀ ^ (e : ℕ) := by
      rw [FiniteField.pow_finrank_eq_card p₀ F, hcardF]
    exact Nat.pow_right_injective hp₀_prime.one_lt hpow
  have hem : (e : ℕ) * m ≠ 0 := Nat.mul_ne_zero he_pos.ne' hm.ne'
  let L := GaloisField p₀ ((e : ℕ) * m)
  have hL_finrank : Module.finrank (ZMod p₀) L = (e : ℕ) * m := GaloisField.finrank p₀ hem
  have hdvd : Module.finrank (ZMod p₀) F ∣ Module.finrank (ZMod p₀) L := by
    rw [he_finrank, hL_finrank]
    exact dvd_mul_right _ _
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p₀) (K := F) (L := L) hdvd
  let K : Type u := ULift.{u} L
  let eUL : K ≃+* L :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let algFK : Algebra F K := (eUL.symm.toRingHom.comp φ.toRingHom).toAlgebra
  let _ : Algebra F K := algFK
  have hcardK : Nat.card K = Nat.card F ^ m := by
    rw [Nat.card_congr eUL.toEquiv, GaloisField.card p₀ ((e : ℕ) * m) hem,
      Nat.card_eq_fintype_card, hcardF, pow_mul]
  have hfinrank : Module.finrank F K = m := by
    have hcard_pow : Nat.card K = Nat.card F ^ Module.finrank F K :=
      Module.natCard_eq_pow_finrank (K := F)
    have h1lt : 1 < Nat.card F := Finite.one_lt_card
    exact Nat.pow_right_injective h1lt (hcard_pow.symm.trans hcardK)
  exact ⟨K, inferInstance, inferInstance, algFK, hfinrank, hcardK⟩

end FiniteExtension

/-! ### 5. Affine permutation orbit lemma in `ZMod p` -/

section AffineOrbit

variable {R : Type*} [Ring R]

/-- Single affine step on a ring `R` parameterized by `η : R`: `false` applies `x ↦ η * x`, and
`true` applies `x ↦ (η - 1) * x + 1`. -/
def affineOrbitStep (η : R) (b : Bool) (x : R) : R :=
  if b then (η - 1) * x + 1 else η * x

theorem affineOrbitStep_def (η : R) (b : Bool) (x : R) :
    affineOrbitStep η b x = if b then (η - 1) * x + 1 else η * x :=
  rfl

@[simp, grind =]
theorem affineOrbitStep_false (η x : R) : affineOrbitStep η false x = η * x :=
  rfl

@[simp, grind =]
theorem affineOrbitStep_true (η x : R) : affineOrbitStep η true x = (η - 1) * x + 1 :=
  rfl

/-- Iterated application of a finite sequence of affine orbit steps starting from `x`. -/
def affineOrbitEval (η : R) (steps : List Bool) (x : R) : R :=
  steps.foldl (fun y b ↦ affineOrbitStep η b y) x

theorem affineOrbitEval_def (η : R) (steps : List Bool) (x : R) :
    affineOrbitEval η steps x = steps.foldl (fun y b ↦ affineOrbitStep η b y) x :=
  rfl

@[simp, grind =]
theorem affineOrbitEval_nil (η x : R) : affineOrbitEval η [] x = x :=
  rfl

@[simp, grind =]
theorem affineOrbitEval_cons (η : R) (b : Bool) (steps : List Bool) (x : R) :
    affineOrbitEval η (b :: steps) x = affineOrbitEval η steps (affineOrbitStep η b x) :=
  rfl

@[simp]
theorem affineOrbitEval_append (η : R) (l₁ l₂ : List Bool) (x : R) :
    affineOrbitEval η (l₁ ++ l₂) x = affineOrbitEval η l₂ (affineOrbitEval η l₁ x) := by
  simp [affineOrbitEval]

/-- Any nonempty subset `R ⊆ ZMod p` (`p` prime) closed under both `x ↦ η * x` and
`x ↦ (η - 1) * x + 1` with `η ≠ 0, 1` must equal all of `ZMod p`. -/
theorem eq_univ_of_closed_mul_and_affine {p : ℕ} [Fact p.Prime] {η : ZMod p}
    (hη0 : η ≠ 0) (hη1 : η ≠ 1) {S₀ : Set (ZMod p)} (hne : S₀.Nonempty)
    (hf : ∀ x ∈ S₀, η * x ∈ S₀) (hg : ∀ x ∈ S₀, (η - 1) * x + 1 ∈ S₀) :
    S₀ = Set.univ := by
  classical
  let S : Finset (ZMod p) := S₀.toFinset
  have hη_sub : η - 1 ≠ 0 := sub_ne_zero.mpr hη1
  have hf_inj : Function.Injective (fun x : ZMod p ↦ η * x) := mul_right_injective₀ hη0
  have hg_inj : Function.Injective (fun x : ZMod p ↦ (η - 1) * x + 1) :=
    (add_left_injective 1).comp (mul_right_injective₀ hη_sub)
  have hf_img : S.image (fun x ↦ η * x) = S := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective _ hf_inj])
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Set.mem_toFinset.mpr (hf x (Set.mem_toFinset.mp hx))
  have hg_img : S.image (fun x ↦ (η - 1) * x + 1) = S := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective _ hg_inj])
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Set.mem_toFinset.mpr (hg x (Set.mem_toFinset.mp hx))
  set σ : ZMod p := ∑ x ∈ S, x
  have hσ1 : σ = η * σ := by
    calc
      σ = ∑ y ∈ S.image (fun x ↦ η * x), y := by rw [hf_img]
      _ = ∑ x ∈ S, η * x := Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)
      _ = η * σ := by rw [← Finset.mul_sum]
  have hσ0 : σ = 0 := by
    have hmul : (η - 1) * σ = 0 := by linear_combination -hσ1
    exact (mul_eq_zero.mp hmul).resolve_left hη_sub
  have hcard_zero : (S.card : ZMod p) = 0 := by
    have hσ2 : σ = (η - 1) * σ + (S.card : ZMod p) := by
      calc
        σ = ∑ y ∈ S.image (fun x ↦ (η - 1) * x + 1), y := by rw [hg_img]
        _ = ∑ x ∈ S, ((η - 1) * x + 1) := Finset.sum_image (fun _ _ _ _ h ↦ hg_inj h)
        _ = (η - 1) * σ + (S.card : ZMod p) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    simpa [hσ0] using hσ2.symm
  have hdvd : p ∣ S.card := (ZMod.natCast_eq_zero_iff S.card p).mp hcard_zero
  have hpos : 0 < S.card := Finset.card_pos.mpr (by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, Set.mem_toFinset.mpr hx⟩)
  have hle : S.card ≤ p := by
    simpa [ZMod.card p] using Finset.card_le_univ S
  have hcard_eq : S.card = p := le_antisymm hle (Nat.le_of_dvd hpos hdvd)
  have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by rw [hcard_eq, ZMod.card p])
  ext x
  simp only [Set.mem_univ, iff_true]
  exact Set.mem_toFinset.mp (show x ∈ S by rw [hSuniv]; exact Finset.mem_univ x)

/-- For prime `p` and `η ∈ ZMod p \ {0, 1}`, any residue `d₀ : ZMod p` is reachable from any
starting residue `x₀ : ZMod p` by a sequence of at most `p - 1` steps of `x ↦ η * x` and
`x ↦ (η - 1) * x + 1`. -/
theorem exists_affineOrbitSteps_length_le {p : ℕ} [Fact p.Prime] {η : ZMod p}
    (hη0 : η ≠ 0) (hη1 : η ≠ 1) (x₀ d₀ : ZMod p) :
    ∃ steps : List Bool, steps.length ≤ p - 1 ∧ affineOrbitEval η steps x₀ = d₀ := by
  classical
  let T : Set (ZMod p) := {y | ∃ steps : List Bool, affineOrbitEval η steps x₀ = y}
  have hT_ne : T.Nonempty := ⟨x₀, ⟨[], rfl⟩⟩
  have hT_f : ∀ y ∈ T, η * y ∈ T := by
    rintro y ⟨steps, rfl⟩
    exact ⟨steps ++ [false], by simp⟩
  have hT_g : ∀ y ∈ T, (η - 1) * y + 1 ∈ T := by
    rintro y ⟨steps, rfl⟩
    exact ⟨steps ++ [true], by simp⟩
  have hT_univ : T = Set.univ := eq_univ_of_closed_mul_and_affine hη0 hη1 hT_ne hT_f hT_g
  have hex : ∃ n : ℕ, ∃ steps : List Bool, steps.length = n ∧ affineOrbitEval η steps x₀ = d₀ := by
    have hd : d₀ ∈ T := hT_univ ▸ Set.mem_univ d₀
    rcases hd with ⟨steps, hsteps⟩
    exact ⟨steps.length, steps, rfl, hsteps⟩
  let n := Nat.find hex
  obtain ⟨steps, hlen, heval⟩ := Nat.find_spec hex
  refine ⟨steps, ?_, heval⟩
  let v : Fin (n + 1) → ZMod p := fun i ↦ affineOrbitEval η (steps.take i.val) x₀
  have hv_inj : Function.Injective v := by
    intro i j hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    let steps' : List Bool := steps.take i.val ++ steps.drop j.val
    have hlen' : steps'.length < n := by
      simp only [steps', List.length_append, List.length_take, List.length_drop, hlen]
      have hi : i.val < j.val := hlt
      have hj : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
      omega
    have heval' : affineOrbitEval η steps' x₀ = d₀ := by
      simp only [steps', affineOrbitEval_append]
      change affineOrbitEval η (steps.drop j.val) (v i) = d₀
      rw [hij]
      change affineOrbitEval η (steps.drop j.val) (affineOrbitEval η (steps.take j.val) x₀) = d₀
      rw [← affineOrbitEval_append, List.take_append_drop, heval]
    exact Nat.find_min hex hlen' ⟨steps', rfl, heval'⟩
  have hcard := Fintype.card_le_of_injective v hv_inj
  simp only [Fintype.card_fin, ZMod.card] at hcard
  omega

end AffineOrbit

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness on the Fano plane `ℙ (ZMod 2) (Fin 3 → ZMod 2)`: every projective line meets
`Set.univ` in `3` points, so `HasLineInterMod 5 {3} Set.univ` holds. -/
theorem hasLineInterMod_univ_zmod_two :
    HasLineInterMod (F := ZMod 2) 5 {(3 : ZMod 5)} Set.univ := by
  intro L hL
  rw [Set.univ_inter, ncard_projectivization_of_finrank_two hL, Nat.card_zmod]
  simp

/-- Negative witness on the Fano plane `ℙ (ZMod 2) (Fin 3 → ZMod 2)`: `Set.univ` does not satisfy
`HasLineInterMod 5 {0, 1}` because the coordinate hyperplane `{v | v 2 = 0}` is a projective line
meeting `Set.univ` in `3` points. -/
theorem not_hasLineInterMod_univ_zmod_two :
    ¬ HasLineInterMod (F := ZMod 2) 5 {(0 : ZMod 5), 1} Set.univ := by
  intro h
  let proj2 : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) 2
  let L : Submodule (ZMod 2) (Fin 3 → ZMod 2) := LinearMap.ker proj2
  have hL : Module.finrank (ZMod 2) L = 2 := by
    have hsurj : Function.Surjective proj2 := fun c ↦ ⟨fun _ ↦ c, rfl⟩
    have hrange : LinearMap.range proj2 = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hadd := LinearMap.finrank_range_add_finrank_ker proj2
    rw [hrange, finrank_top] at hadd
    have h3 : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := by simp
    have h1 : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self _
    change Module.finrank (ZMod 2) (LinearMap.ker proj2) = 2
    omega
  have hmem := h L hL
  rw [Set.univ_inter, ncard_projectivization_of_finrank_two hL, Nat.card_zmod] at hmem
  norm_num at hmem
  rcases hmem with h30 | h31
  · exact absurd h30 (by decide)
  · exact absurd h31 (by decide)

/-- Concrete nontrivial blowup witness: blowing up the `7`-point Fano plane
`ℙ (ZMod 2) (Fin 3 → ZMod 2)` over `GaloisField 2 4` with `k = 1` and `ε = 1` produces a
`15`-point set in `ℙ (GaloisField 2 4) (Fin 3 → GaloisField 2 4)` satisfying
`HasLineInterMod 5 {0, 1, 3}`. -/
theorem exists_blowup_zmod_two_galoisField :
    ∃ S' : Set (ℙ (GaloisField 2 4) (Fin 3 → GaloisField 2 4)),
      S'.ncard = 15 ∧ HasLineInterMod 5 {(0 : ZMod 5), 1, 3} S' := by
  have hS : HasLineInterMod (F := ZMod 2) 5 {(0 : ZMod 5), 1, 3} Set.univ :=
    hasLineInterMod_univ_zmod_two.mono (by intro x hx; simp_all)
  have hk : 1 + 3 ≤ Module.finrank (ZMod 2) (GaloisField 2 4) := by
    rw [GaloisField.finrank 2 (by norm_num)]
  have hres : ((Nat.card (ZMod 2) ^ 1 + 1 : ℕ) : ZMod 5) ∈
      ({(0 : ZMod 5), 1, 3} : Set (ZMod 5)) := by
    rw [Nat.card_zmod]
    norm_num
  obtain ⟨S', hcard, hmod⟩ := exists_blowup_hasLineInterMod (F := ZMod 2) (K := GaloisField 2 4)
    (I := {(0 : ZMod 5), 1, 3}) (by simp) (by simp) hS hk (le_refl 1) hres
  refine ⟨S', ?_, hmod⟩
  rw [hcard, Set.ncard_univ, natCard_projectivization_fin_three, Nat.card_zmod]
  norm_num

end Witnesses

end FiniteFieldIncidence

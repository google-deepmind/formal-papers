module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Denniston Maximal Arcs and Affine Lifts in Characteristic Two

This module develops Denniston's characteristic-two maximal-arc construction and its affine lift
into `Fin 3 → F` over an arbitrary finite field `F` of characteristic `2` (together with algebraic
identities over arbitrary commutative rings of characteristic `2` where finiteness is unused):

1. **Anisotropic binary quadratic form in characteristic `2`**:
   for `θ : F`, `dennistonQuadForm θ (x, y) := x ^ 2 + x * y + θ * y ^ 2` satisfies quadratic
   homogeneity and affine-line expansion over any commutative ring of characteristic `2`. Over a
   finite field `F` with `[Algebra (ZMod 2) F]`, the absolute trace `Algebra.trace (ZMod 2) F` is
   invariant under squaring (`trace_sq_zmod_two`) and surjective (`exists_trace_eq_one_zmod_two`).
   Whenever `Algebra.trace (ZMod 2) F θ = 1`, `dennistonQuadForm θ` is anisotropic
   (`dennistonQuadForm_eq_zero_iff`) and every nonzero level set `{p | dennistonQuadForm θ p = lam}`
   has cardinality `Nat.card F + 1` (`natCard_dennistonQuadForm_fiber`).
2. **Denniston affine sets and line intersections**:
   for any `ZMod 2`-submodule `A : Submodule (ZMod 2) F`, the preimage
   `dennistonAffineSet θ A := {p : F × F | dennistonQuadForm θ p ∈ A}` has cardinality
   `(Nat.card A - 1) * Nat.card F + Nat.card A` (`natCard_dennistonAffineSet`). Every affine line
   `ℓ = {u + t • v | t : F}` (`v ≠ 0`) — equivalently, every linear zero locus
   `{(x, y) | α * x + β * y + γ = 0}` with `(α, β) ≠ (0, 0)` — meets `dennistonAffineSet θ A` in
   either `0` or `Nat.card A` points (`natCard_affineLine_inter_dennistonAffineSet`,
   `natCard_linearZeroSet_inter_dennistonAffineSet`). Moreover, for every
   `s ≤ Module.finrank (ZMod 2) F`, there exists a `ZMod 2`-submodule of dimension `s` and
   cardinality `2 ^ s` (`exists_zmod_two_submodule_finrank`).
3. **Affine lift into `Fin 3 → F`, subspace sections, and extension-field orthogonality counts**:
   lifting `dennistonAffineSet θ A` to the hyperplane `v 2 = 1` produces
   `dennistonLift θ A := {v : Fin 3 → F | v 2 = 1 ∧ dennistonQuadForm θ (v 0, v 1) ∈ A}` of
   cardinality `(Nat.card A - 1) * Nat.card F + Nat.card A` (`natCard_dennistonLift`). Every
   `F`-subspace `W : Submodule F (Fin 3 → F)` meets `dennistonLift θ A` in `0` points when
   `finrank F W = 0`, at most `1` point when `finrank F W = 1`, and `0` or `Nat.card A` points when
   `finrank F W = 2`, hence in `{0, 1, Nat.card A}` for every proper subspace `W < ⊤`
   (`natCard_dennistonLift_inter_subspace_of_lt_top`). Consequently, for any field extension `K / F`
   (not assumed finite) and any nonzero `w : Fin 3 → K`, the orthogonal subset
   `{v ∈ dennistonLift θ A | ∑ i, algebraMap F K (v i) * w i = 0}` has cardinality in
   `{0, 1, Nat.card A}` (`natCard_dennistonLift_orth_of_ne_zero`).
4. **Non-vacuity and sharpness witnesses**:
   explicit evaluations on `ZMod 2` witness positive and negative membership, cardinality `4` for
   `dennistonLift (1 : ZMod 2) ⊤`, and failure of anisotropy when `Algebra.trace (ZMod 2) F θ = 0`.

## Main declarations

- `FiniteFieldIncidence.dennistonQuadForm`, `FiniteFieldIncidence.dennistonQuadForm_smul`,
  `FiniteFieldIncidence.dennistonQuadForm_add_smul`: the binary quadratic form
  `x ^ 2 + x * y + θ * y ^ 2` and its scaling / affine-line expansion identities.
- `FiniteFieldIncidence.trace_sq_zmod_two`, `FiniteFieldIncidence.exists_trace_eq_one_zmod_two`:
  Frobenius invariance and existence of a trace-`1` element for `Algebra.trace (ZMod 2) F`.
- `FiniteFieldIncidence.dennistonQuadForm_eq_zero_iff`,
  `FiniteFieldIncidence.natCard_dennistonQuadForm_fiber`: anisotropy and uniform `(q + 1)`-sized
  nonzero level sets when `Algebra.trace (ZMod 2) F θ = 1`.
- `FiniteFieldIncidence.exists_zmod_two_submodule_finrank`: existence of `ZMod 2`-subspaces of `F`
  of any prescribed dimension `s ≤ Module.finrank (ZMod 2) F`.
- `FiniteFieldIncidence.dennistonAffineSet`, `FiniteFieldIncidence.natCard_dennistonAffineSet`,
  `FiniteFieldIncidence.natCard_affineLine_inter_dennistonAffineSet`,
  `FiniteFieldIncidence.natCard_linearZeroSet_inter_dennistonAffineSet`: Denniston's affine
  maximal-arc set, its cardinality, and its `{0, |A|}`-intersection property with affine lines.
- `FiniteFieldIncidence.dennistonLift`, `FiniteFieldIncidence.natCard_dennistonLift`,
  `FiniteFieldIncidence.natCard_dennistonLift_inter_subspace_of_finrank_eq_zero`,
  `FiniteFieldIncidence.natCard_dennistonLift_inter_subspace_of_finrank_eq_one`,
  `FiniteFieldIncidence.natCard_dennistonLift_inter_subspace_of_finrank_eq_two`,
  `FiniteFieldIncidence.natCard_dennistonLift_inter_subspace_of_lt_top`: the affine lift in
  `Fin 3 → F` and its exact intersection bounds with linear subspaces of dimensions `0`, `1`, `2`.
- `FiniteFieldIncidence.natCard_dennistonLift_orth_zero`,
  `FiniteFieldIncidence.natCard_dennistonLift_orth_of_ne_zero`: orthogonality counts of
  `dennistonLift` against vectors over arbitrary field extensions `K / F`.
-/

@[expose] public section

namespace FiniteFieldIncidence

open scoped LinearAlgebra.Projectivization

/-! ### 1. Anisotropic binary quadratic form in characteristic `2` -/

section QuadFormAlgebra

variable {R : Type*}

/-- The Denniston binary quadratic form `R_θ(x, y) = x ^ 2 + x * y + θ * y ^ 2` on `R × R`. -/
def dennistonQuadForm [Semiring R] (θ : R) (p : R × R) : R :=
  p.1 ^ 2 + p.1 * p.2 + θ * p.2 ^ 2

theorem dennistonQuadForm_def [Semiring R] (θ : R) (p : R × R) :
    dennistonQuadForm θ p = p.1 ^ 2 + p.1 * p.2 + θ * p.2 ^ 2 := rfl

@[simp, grind =]
theorem dennistonQuadForm_apply [Semiring R] (θ x y : R) :
    dennistonQuadForm θ (x, y) = x ^ 2 + x * y + θ * y ^ 2 := rfl

/-- Evaluation of `dennistonQuadForm θ` at the origin `(0, 0)` is `0`. -/
@[simp, grind =]
theorem dennistonQuadForm_zero [Semiring R] (θ : R) :
    dennistonQuadForm θ (0 : R × R) = 0 := by
  simp [dennistonQuadForm_def]

/-- Quadratic homogeneity of `dennistonQuadForm`: `R_θ(t • p) = t ^ 2 * R_θ(p)`. -/
theorem dennistonQuadForm_smul [CommSemiring R] (θ t : R) (p : R × R) :
    dennistonQuadForm θ (t • p) = t ^ 2 * dennistonQuadForm θ p := by
  simp only [dennistonQuadForm_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Expansion of `dennistonQuadForm θ` along an affine line `t ↦ u + t • v` in characteristic `2`:
`R_θ(u + t • v) = R_θ(v) * t ^ 2 + (u.1 * v.2 + u.2 * v.1) * t + R_θ(u)`. -/
theorem dennistonQuadForm_add_smul [CommRing R] [CharP R 2] (θ t : R) (u v : R × R) :
    dennistonQuadForm θ (u + t • v) =
      dennistonQuadForm θ v * t ^ 2 + (u.1 * v.2 + u.2 * v.1) * t + dennistonQuadForm θ u := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  simp only [dennistonQuadForm_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  linear_combination (u.1 * v.1 * t + θ * u.2 * v.2 * t) * h2

end QuadFormAlgebra

section TraceAndAnisotropy

variable {F : Type*} [Field F] [Finite F]

/-- Over a finite field `F` of characteristic `2`, the absolute trace `Algebra.trace (ZMod 2) F`
is invariant under squaring: `Tr(z ^ 2) = Tr(z)`. -/
theorem trace_sq_zmod_two [Algebra (ZMod 2) F] (z : F) :
    Algebra.trace (ZMod 2) F (z ^ 2) = Algebra.trace (ZMod 2) F z := by
  have hchar : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hfrob := Algebra.trace_eq_of_algEquiv
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F) z
  simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hcard] using hfrob

variable (F) in
/-- Every finite field `F` of characteristic `2` contains an element `θ` of absolute trace `1`. -/
theorem exists_trace_eq_one_zmod_two [Algebra (ZMod 2) F] :
    ∃ θ : F, Algebra.trace (ZMod 2) F θ = 1 :=
  Algebra.trace_surjective (ZMod 2) F 1

/-- Over a finite field `F` of characteristic `2`, if `Algebra.trace (ZMod 2) F θ = 1`, then the
binary quadratic form `dennistonQuadForm θ` is anisotropic: `R_θ(p) = 0 ↔ p = 0`. -/
theorem dennistonQuadForm_eq_zero_iff [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (p : F × F) :
    dennistonQuadForm θ p = 0 ↔ p = 0 := by
  constructor
  · intro hp
    have hchar : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
    rcases p with ⟨x, y⟩
    by_cases hy : y = 0
    · subst hy
      simp only [dennistonQuadForm_apply, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sq_eq_zero_iff] at hp
      simp [hp]
    · exfalso
      have hdiv : (x / y) ^ 2 + x / y = θ := by
        have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
        have hsum : (x / y) ^ 2 + x / y + θ = 0 := by
          have hmul : ((x / y) ^ 2 + x / y + θ) * y ^ 2 = x ^ 2 + x * y + θ * y ^ 2 := by
            field_simp [hy]
          exact (mul_eq_zero.mp (hmul.trans hp)).resolve_right hy2
        have htwo : θ + θ = 0 := CharTwo.add_self_eq_zero θ
        calc
          (x / y) ^ 2 + x / y = (x / y) ^ 2 + x / y + θ + θ := by rw [add_assoc, htwo, add_zero]
          _ = 0 + θ := by rw [hsum]
          _ = θ := zero_add θ
      have htr : Algebra.trace (ZMod 2) F θ = 0 := by
        rw [← hdiv, map_add, trace_sq_zmod_two, CharTwo.add_self_eq_zero]
      rw [hθ] at htr
      exact one_ne_zero htr
  · rintro rfl
    exact dennistonQuadForm_zero θ

/-- On a finite field `F` of characteristic `2`, the squaring map `t ↦ t ^ 2` is bijective. -/
private theorem sq_bijective_zmod_two [Algebra (ZMod 2) F] :
    Function.Bijective (fun t : F ↦ t ^ 2) := by
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hcard] using
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F).bijective

/-- Over a finite field `F` of characteristic `2`, if `Algebra.trace (ZMod 2) F θ = 1` and
`lam ≠ 0`, then `{p : F × F | dennistonQuadForm θ p = lam}` has cardinality `Nat.card F + 1`. -/
theorem natCard_dennistonQuadForm_fiber [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) {lam : F} (hlam : lam ≠ 0) :
    Nat.card {p : F × F | dennistonQuadForm θ p = lam} = Nat.card F + 1 := by
  let f : {p : F × F | dennistonQuadForm θ p = lam} → ℙ F (F × F) :=
    fun p ↦ Projectivization.mk F p.val (fun hp0 ↦ hlam (by
      have hp : dennistonQuadForm θ p.val = lam := p.property
      rw [hp0, dennistonQuadForm_zero] at hp
      exact hp.symm))
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨p, hp⟩ ⟨q, hq⟩ hEq
      have hp0 : p ≠ 0 := fun h0 ↦ hlam (by rw [← hp, h0, dennistonQuadForm_zero])
      have hq0 : q ≠ 0 := fun h0 ↦ hlam (by rw [← hq, h0, dennistonQuadForm_zero])
      rw [Projectivization.mk_eq_mk_iff] at hEq
      obtain ⟨c, hc⟩ := hEq
      have hsq : (c : F) ^ 2 = 1 := by
        have h1 : dennistonQuadForm θ ((c : F) • q) = dennistonQuadForm θ p := by
          exact congrArg (dennistonQuadForm θ) hc
        rw [dennistonQuadForm_smul, hp, hq] at h1
        exact mul_right_cancel₀ hlam (h1.trans (one_mul lam).symm)
      have hc1 : (c : F) = 1 :=
        (sq_bijective_zmod_two (F := F)).1 (hsq.trans (one_pow 2).symm)
      apply Subtype.ext
      have hc' : (c : F) • q = p := hc
      rw [hc1, one_smul] at hc'
      exact hc'.symm
    · intro x
      induction x using Projectivization.ind with
      | h v hv =>
        have hRv : dennistonQuadForm θ v ≠ 0 :=
          mt (dennistonQuadForm_eq_zero_iff hθ v).mp hv
        obtain ⟨t, ht⟩ := (sq_bijective_zmod_two (F := F)).2 (lam * (dennistonQuadForm θ v)⁻¹)
        dsimp only at ht
        have ht0 : t ≠ 0 := by
          intro h0
          rw [h0, zero_pow two_ne_zero] at ht
          exact mul_ne_zero hlam (inv_ne_zero hRv) ht.symm
        have hmem : dennistonQuadForm θ (t • v) = lam := by
          rw [dennistonQuadForm_smul, ht, mul_assoc, inv_mul_cancel₀ hRv, mul_one]
        refine ⟨⟨t • v, hmem⟩, ?_⟩
        change Projectivization.mk F (t • v) _ = Projectivization.mk F v hv
        exact (Projectivization.mk_eq_mk_iff F (t • v) v _ hv).mpr ⟨Units.mk0 t ht0, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf_bij)]
  exact Projectivization.card_of_finrank_two F (F × F) (by simp [Module.finrank_prod])

end TraceAndAnisotropy

/-! ### 2. Denniston affine sets and line intersections -/

section DennistonAffineSet

variable {F : Type*} [Field F]

/-- Over a finite field `F` of characteristic `2`, for every `s ≤ Module.finrank (ZMod 2) F`
there exists a `ZMod 2`-submodule `A` of `F` of dimension `s` and cardinality `2 ^ s`. -/
theorem exists_zmod_two_submodule_finrank [Finite F] [Algebra (ZMod 2) F] {s : ℕ}
    (hs : s ≤ Module.finrank (ZMod 2) F) :
    ∃ A : Submodule (ZMod 2) F, Module.finrank (ZMod 2) A = s ∧ Nat.card A = 2 ^ s := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ZMod 2) (M := F) hs
  refine ⟨Submodule.span (ZMod 2) (Set.range v), ?_, ?_⟩
  · rw [finrank_span_eq_card hv, Fintype.card_fin]
  · rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_span_eq_card hv, Fintype.card_fin,
      Nat.card_zmod]

/-- The Denniston affine point set `{p : F × F | dennistonQuadForm θ p ∈ A}` associated with
`θ : F` and a `ZMod 2`-submodule `A : Submodule (ZMod 2) F`. -/
def dennistonAffineSet [Algebra (ZMod 2) F] (θ : F) (A : Submodule (ZMod 2) F) : Set (F × F) :=
  {p : F × F | dennistonQuadForm θ p ∈ A}

theorem dennistonAffineSet_def [Algebra (ZMod 2) F] (θ : F) (A : Submodule (ZMod 2) F) :
    dennistonAffineSet θ A = {p : F × F | dennistonQuadForm θ p ∈ A} := rfl

@[simp, grind =]
theorem mem_dennistonAffineSet_iff [Algebra (ZMod 2) F] (θ : F) (A : Submodule (ZMod 2) F)
    (p : F × F) :
    p ∈ dennistonAffineSet θ A ↔ dennistonQuadForm θ p ∈ A := Iff.rfl

/-- Cardinality of the Denniston affine set:
`Nat.card (dennistonAffineSet θ A) = (Nat.card A - 1) * Nat.card F + Nat.card A`. -/
theorem natCard_dennistonAffineSet [Finite F] [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (A : Submodule (ZMod 2) F) :
    Nat.card (dennistonAffineSet θ A) = (Nat.card A - 1) * Nat.card F + Nat.card A := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype A := Fintype.ofFinite A
  have heq : (dennistonAffineSet θ A : Type _) ≃
      Σ a : A, {p : F × F | dennistonQuadForm θ p = (a : F)} :=
    { toFun := fun p ↦ ⟨⟨dennistonQuadForm θ p.val, p.property⟩, ⟨p.val, rfl⟩⟩
      invFun := fun ⟨a, p⟩ ↦
        ⟨p.val, by
          change dennistonQuadForm θ p.val ∈ A
          rw [p.property]
          exact a.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨a, ha⟩, ⟨p, hp⟩⟩ ↦ by
        refine Sigma.ext (Subtype.ext hp) ?_
        have h : (⟨dennistonQuadForm θ p, by rw [hp]; exact ha⟩ : A) = ⟨a, ha⟩ := Subtype.ext hp
        cases h
        rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card]
  have hsum :
      ∑ a : A, Nat.card {p : F × F | dennistonQuadForm θ p = (a : F)} =
        Nat.card {p : F × F | dennistonQuadForm θ p = 0} +
          ∑ a ∈ Finset.univ.erase (0 : A),
            Nat.card {p : F × F | dennistonQuadForm θ p = (a : F)} := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : A))]
    rfl
  rw [hsum]
  have hzero : Nat.card {p : F × F | dennistonQuadForm θ p = 0} = 1 := by
    have hset : {p : F × F | dennistonQuadForm θ p = 0} = {(0 : F × F)} := by
      ext p
      exact dennistonQuadForm_eq_zero_iff hθ p
    rw [hset]
    simp
  have hnonzero :
      ∑ a ∈ Finset.univ.erase (0 : A),
        Nat.card {p : F × F | dennistonQuadForm θ p = (a : F)} =
        (Nat.card A - 1) * (Nat.card F + 1) := by
    have hconst : ∀ a ∈ Finset.univ.erase (0 : A),
        Nat.card {p : F × F | dennistonQuadForm θ p = (a : F)} = Nat.card F + 1 := by
      intro a ha
      have ha0 : (a : F) ≠ 0 := by
        intro h
        exact (Finset.mem_erase.mp ha).1 (Subtype.ext h)
      exact natCard_dennistonQuadForm_fiber hθ ha0
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [hzero, hnonzero, mul_add, mul_one]
  have hApos : 1 ≤ Nat.card A := Nat.card_pos
  omega

/-- Auxiliary `ZMod 2`-linear map `T(t) = α * t ^ 2 + β * t` used in the affine-line intersection
analysis of `dennistonAffineSet`. -/
private def dennistonLineLinearMap [Algebra (ZMod 2) F] (α β : F) : F →ₗ[ZMod 2] F where
  toFun t := α * t ^ 2 + β * t
  map_add' t₁ t₂ := by
    have hchar : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    linear_combination α * t₁ * t₂ * h2
  map_smul' c t := by
    change α * (c • t) ^ 2 + β * (c • t) = c • (α * t ^ 2 + β * t)
    have hc : c = 0 ∨ c = 1 := by
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hc with rfl | rfl <;> simp

/-- For `α, β ≠ 0` in a finite field `F` of characteristic `2`, the kernel of
`t ↦ α * t ^ 2 + β * t` has cardinality `2` and its range has `ZMod 2`-codimension `1`. -/
private lemma natCard_ker_dennistonLineLinearMap [Finite F] [Algebra (ZMod 2) F]
    {α β : F} (hα : α ≠ 0) (hβ : β ≠ 0) :
    Nat.card (LinearMap.ker (dennistonLineLinearMap α β)) = 2 ∧
      Module.finrank (ZMod 2) (F ⧸ LinearMap.range (dennistonLineLinearMap α β)) = 1 := by
  have hchar : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have hker_set : (LinearMap.ker (dennistonLineLinearMap α β) : Set F) = {0, β / α} := by
    ext t
    simp only [SetLike.mem_coe, LinearMap.mem_ker, dennistonLineLinearMap, LinearMap.coe_mk,
      AddHom.coe_mk, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hfac : α * t ^ 2 + β * t = t * (α * t + β) := by ring
    rw [hfac, mul_eq_zero]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · right
        have h1 : α * t = β := by
          have h2 : β + β = 0 := CharTwo.add_self_eq_zero β
          calc
            α * t = α * t + β + β := by rw [add_assoc, h2, add_zero]
            _ = 0 + β := by rw [h]
            _ = β := zero_add β
        exact eq_div_of_mul_eq hα (by rwa [mul_comm])
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right
        rw [mul_div_cancel₀ _ hα, CharTwo.add_self_eq_zero]
  have hne : (0 : F) ≠ β / α := (div_ne_zero hβ hα).symm
  have hcard_ker : Nat.card (LinearMap.ker (dennistonLineLinearMap α β)) = 2 := by
    change Nat.card (LinearMap.ker (dennistonLineLinearMap α β) : Set F) = 2
    rw [hker_set, Nat.card_coe_set_eq, Set.ncard_pair hne]
  have hfinrank_ker : Module.finrank (ZMod 2) (LinearMap.ker (dennistonLineLinearMap α β)) = 1 := by
    have hcard := Module.natCard_eq_pow_finrank (K := ZMod 2)
      (V := LinearMap.ker (dennistonLineLinearMap α β))
    rw [hcard_ker, Nat.card_zmod] at hcard
    exact Nat.pow_right_injective le_rfl (hcard.symm.trans (pow_one 2).symm)
  have hquot :
      Module.finrank (ZMod 2) (F ⧸ LinearMap.range (dennistonLineLinearMap α β)) = 1 := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range (dennistonLineLinearMap α β))
    have h2 := LinearMap.finrank_range_add_finrank_ker (dennistonLineLinearMap α β)
    omega
  exact ⟨hcard_ker, hquot⟩

/-- **Denniston affine line intersection theorem**: over a finite field `F` of characteristic `2`
with `Algebra.trace (ZMod 2) F θ = 1`, every affine line `{u + t • v | t : F}` (`v ≠ 0`) meets
`dennistonAffineSet θ A` in either `0` or `Nat.card A` points. -/
theorem natCard_affineLine_inter_dennistonAffineSet [Finite F] [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (A : Submodule (ZMod 2) F)
    (u : F × F) {v : F × F} (hv : v ≠ 0) :
    Nat.card (({u + t • v | t : F} ∩ dennistonAffineSet θ A : Set (F × F))) ∈
      ({0, Nat.card A} : Set ℕ) := by
  classical
  have hchar : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have hparam_inj : Function.Injective (fun t : F ↦ u + t • v) := by
    intro t₁ t₂ h
    have hsub : (t₁ - t₂) • v = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
  have heq_param :
      ({u + t • v | t : F} ∩ dennistonAffineSet θ A : Set (F × F)) ≃
        {t : F | dennistonQuadForm θ (u + t • v) ∈ A} :=
    { toFun := fun p ↦
        ⟨Classical.choose p.property.1, by
          have ht := Classical.choose_spec p.property.1
          change dennistonQuadForm θ (u + Classical.choose p.property.1 • v) ∈ A
          rw [ht]
          exact p.property.2⟩
      invFun := fun ⟨t, ht⟩ ↦ ⟨u + t • v, ⟨⟨t, rfl⟩, ht⟩⟩
      left_inv := fun p ↦ Subtype.ext (Classical.choose_spec p.property.1)
      right_inv := fun ⟨t, _⟩ ↦
        Subtype.ext <| hparam_inj <|
          Classical.choose_spec (⟨t, rfl⟩ : ∃ s : F, u + s • v = u + t • v) }
  rw [Nat.card_congr heq_param]
  by_cases h0 : (0 : F × F) ∈ ({u + t • v | t : F} : Set (F × F))
  · -- Case 1: the line passes through `0`, so after reparametrizing `u + t • v = (t - t₀) • v`
    -- the map `t ↦ R_θ(u + t • v)` is bijective onto `F`.
    obtain ⟨t₀, ht₀⟩ := h0
    have hRv : dennistonQuadForm θ v ≠ 0 :=
      mt (dennistonQuadForm_eq_zero_iff hθ v).mp hv
    have hrewrite :
        ∀ t : F, dennistonQuadForm θ (u + t • v) = (t + t₀) ^ 2 * dennistonQuadForm θ v := by
      intro t
      have hu : u = t₀ • v := by
        have hsum : u + t₀ • v + t₀ • v = 0 + t₀ • v := congrArg (· + t₀ • v) ht₀
        have hadd : t₀ • v + t₀ • v = 0 := by
          rw [← add_smul, CharTwo.add_self_eq_zero, zero_smul]
        simpa [add_assoc, hadd] using hsum
      calc
        dennistonQuadForm θ (u + t • v) = dennistonQuadForm θ ((t + t₀) • v) := by
          rw [hu, add_smul, add_comm]
        _ = (t + t₀) ^ 2 * dennistonQuadForm θ v := dennistonQuadForm_smul θ (t + t₀) v
    let g : F ≃ F :=
      (Equiv.addRight t₀).trans
        ((Equiv.ofBijective _ (sq_bijective_zmod_two (F := F))).trans (Equiv.mulRight₀ _ hRv))
    have hg_apply : ∀ t : F, g t = dennistonQuadForm θ (u + t • v) := fun t ↦ (hrewrite t).symm
    have hbij : {t : F | dennistonQuadForm θ (u + t • v) ∈ A} ≃ A :=
      { toFun := fun ⟨t, ht⟩ ↦ ⟨g t, by rwa [hg_apply]⟩
        invFun := fun ⟨a, ha⟩ ↦ ⟨g.symm a, by
          change dennistonQuadForm θ (u + g.symm a • v) ∈ A
          rw [← hg_apply, Equiv.apply_symm_apply]
          exact ha⟩
        left_inv := fun ⟨t, _⟩ ↦ Subtype.ext (g.symm_apply_apply t)
        right_inv := fun ⟨a, _⟩ ↦ Subtype.ext (g.apply_symm_apply a) }
    rw [Nat.card_congr hbij]
    exact Set.mem_insert_of_mem 0 (Set.mem_singleton _)
  · -- Case 2: the line does not pass through `0`.
    set α : F := dennistonQuadForm θ v
    set β : F := u.1 * v.2 + u.2 * v.1
    set γ : F := dennistonQuadForm θ u
    have hα : α ≠ 0 := mt (dennistonQuadForm_eq_zero_iff hθ v).mp hv
    have hβ : β ≠ 0 := by
      intro hdet
      apply h0
      by_cases hv1 : v.1 = 0
      · have hv2 : v.2 ≠ 0 := fun h2 ↦ hv (Prod.ext hv1 h2)
        have hu1 : u.1 = 0 := (mul_eq_zero.mp (by simpa [β, hv1] using hdet)).resolve_right hv2
        refine ⟨u.2 / v.2, Prod.ext ?_ ?_⟩
        · simp [hu1, hv1]
        · simp [div_mul_cancel₀ _ hv2, CharTwo.add_self_eq_zero]
      · refine ⟨u.1 / v.1, Prod.ext ?_ ?_⟩
        · simp [div_mul_cancel₀ _ hv1, CharTwo.add_self_eq_zero]
        · have hmul : u.2 * v.1 = u.1 * v.2 := by
            have h2 : u.1 * v.2 + u.1 * v.2 = 0 := CharTwo.add_self_eq_zero _
            have hdet' : u.1 * v.2 + u.2 * v.1 = 0 := hdet
            calc
              u.2 * v.1 = u.1 * v.2 + u.2 * v.1 + u.1 * v.2 := by
                rw [add_comm (u.1 * v.2) (u.2 * v.1), add_assoc, h2, add_zero]
              _ = 0 + u.1 * v.2 := by rw [hdet']
              _ = u.1 * v.2 := zero_add _
          have hcomb : u.2 + u.1 / v.1 * v.2 = (u.2 * v.1 + u.1 * v.2) / v.1 := by
            field_simp [hv1]
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero, hcomb, hmul,
            CharTwo.add_self_eq_zero, zero_div]
    let T : F →ₗ[ZMod 2] F := dennistonLineLinearMap α β
    set V : Submodule (ZMod 2) F := LinearMap.range T
    have hT_eval : ∀ t : F, dennistonQuadForm θ (u + t • v) = T t + γ := by
      intro t
      simpa [T, dennistonLineLinearMap, α, β, γ] using dennistonQuadForm_add_smul θ t u v
    have hγ_not_mem : γ ∉ V := by
      rintro ⟨t₀, ht₀⟩
      apply h0
      refine ⟨t₀, (dennistonQuadForm_eq_zero_iff hθ (u + t₀ • v)).mp ?_⟩
      rw [hT_eval t₀, ht₀, CharTwo.add_self_eq_zero]
    obtain ⟨hker_card, hquot_dim⟩ := natCard_ker_dennistonLineLinearMap hα hβ
    -- Every element of `V` has exactly `|ker T| = 2` preimages under `T`, so
    -- `|{t | T t + γ ∈ A}| = 2 * |{y ∈ V | y + γ ∈ A}|`.
    let S_V : Set F := {y : F | y ∈ V ∧ y + γ ∈ A}
    have hcard_pre :
        Nat.card {t : F | dennistonQuadForm θ (u + t • v) ∈ A} = 2 * Nat.card S_V := by
      let _ : Fintype F := Fintype.ofFinite F
      have hset : {t : F | dennistonQuadForm θ (u + t • v) ∈ A} = {t : F | T t ∈ S_V} := by
        ext t
        simp only [Set.mem_ofPred_eq, hT_eval, S_V, V]
        exact ⟨fun h ↦ ⟨⟨t, rfl⟩, h⟩, fun h ↦ h.2⟩
      rw [hset]
      have hfiber : ∀ y : S_V, {t : F // T t = y.val} ≃ LinearMap.ker T := fun y ↦
        let t₀ : F := Classical.choose y.property.1
        have ht₀ : T t₀ = y.val := Classical.choose_spec y.property.1
        { toFun := fun ⟨t, ht⟩ ↦ ⟨t - t₀, by rw [LinearMap.mem_ker, map_sub, ht, ht₀, sub_self]⟩
          invFun := fun ⟨z, hz⟩ ↦ ⟨z + t₀, by rw [map_add, LinearMap.mem_ker.mp hz, zero_add, ht₀]⟩
          left_inv := fun ⟨t, _⟩ ↦ Subtype.ext (sub_add_cancel t t₀)
          right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (add_sub_cancel_right z t₀) }
      have hsigma : {t : F | T t ∈ S_V} ≃ Σ y : S_V, {t : F // T t = y.val} :=
        { toFun := fun ⟨t, ht⟩ ↦ ⟨⟨T t, ht⟩, ⟨t, rfl⟩⟩
          invFun := fun ⟨y, ⟨t, ht⟩⟩ ↦ ⟨t, by change T t ∈ S_V; rw [ht]; exact y.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨y, hy⟩, ⟨t, ht⟩⟩ ↦ by
            refine Sigma.ext (Subtype.ext ht) ?_
            have h : (⟨T t, by rw [ht]; exact hy⟩ : S_V) = ⟨y, hy⟩ := Subtype.ext ht
            cases h
            rfl }
      rw [Nat.card_congr hsigma, Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp_rw [← Nat.card_eq_fintype_card]
      have hconst : ∀ y : S_V, Nat.card {t : F // T t = y.val} = 2 := fun y ↦ by
        rw [Nat.card_congr (hfiber y), hker_card]
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]
    by_cases hAV : A ≤ V
    · -- If `A ≤ V`, then `y ∈ V` and `y + γ ∈ A ≤ V` would force `γ ∈ V`, contradiction.
      have hempty : S_V = ∅ := by
        ext y
        simp only [S_V, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hyV hyA
        have hyγV : y + γ ∈ V := hAV hyA
        have hγV : γ ∈ V := by
          have := V.add_mem hyγV hyV
          rwa [add_comm y γ, add_assoc, CharTwo.add_self_eq_zero, add_zero] at this
        exact hγ_not_mem hγV
      rw [hcard_pre, hempty, Nat.card_coe_set_eq, Set.ncard_empty, mul_zero]
      exact Set.mem_insert 0 _
    · -- If `¬ A ≤ V`, pick `a₀ ∈ A \ V`. Since `dim(F ⧸ V) = 1`, `γ` and `a₀` lie in the same
      -- nonzero coset of `V`, so `a₀ + γ ∈ V` and `S_V ≃ A ⊓ V` has cardinality `|A| / 2`.
      rw [not_le_iff_exists_mem_notMem] at hAV
      obtain ⟨a₀, ha₀A, ha₀V⟩ := hAV
      have hsame_coset : a₀ + γ ∈ V := by
        have hq_a0 : Submodule.Quotient.mk (p := V) a₀ ≠ 0 := by
          rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
        have hq_γ : Submodule.Quotient.mk (p := V) γ ≠ 0 := by
          rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
        have hspan : Submodule.span (ZMod 2) {Submodule.Quotient.mk (p := V) a₀} = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_span_singleton hq_a0, hquot_dim]
        have hmem_span : Submodule.Quotient.mk (p := V) γ ∈
            Submodule.span (ZMod 2) {Submodule.Quotient.mk (p := V) a₀} := by
          rw [hspan]
          trivial
        rw [Submodule.mem_span_singleton] at hmem_span
        obtain ⟨c, hc⟩ := hmem_span
        have hc01 : c = 0 ∨ c = 1 := by
          fin_cases c
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hc01 with rfl | rfl
        · rw [zero_smul] at hc
          exact absurd hc.symm hq_γ
        · rw [one_smul] at hc
          rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_add, hc]
          have hadd : Submodule.Quotient.mk (p := V) γ + Submodule.Quotient.mk (p := V) γ =
              Submodule.Quotient.mk (p := V) (γ + γ) := rfl
          rw [hadd, CharTwo.add_self_eq_zero, Submodule.Quotient.mk_zero]
      -- Translation by `a₀ + γ` identifies `S_V` with `(A ⊓ V : Submodule (ZMod 2) F)`.
      have hSV_equiv : S_V ≃ (A ⊓ V : Submodule (ZMod 2) F) :=
        { toFun := fun ⟨y, hyV, hyA⟩ ↦
            ⟨y + γ + a₀,
              ⟨A.add_mem hyA ha₀A, by
                have := V.add_mem hyV hsame_coset
                rwa [add_comm a₀ γ, ← add_assoc] at this⟩⟩
          invFun := fun ⟨z, hzA, hzV⟩ ↦
            ⟨z + (a₀ + γ),
              ⟨V.add_mem hzV hsame_coset, by
                have : z + (a₀ + γ) + γ = z + a₀ := by
                  rw [add_assoc, add_assoc, CharTwo.add_self_eq_zero, add_zero]
                rw [this]
                exact A.add_mem hzA ha₀A⟩⟩
          left_inv := fun ⟨y, _, _⟩ ↦ Subtype.ext (by
            calc
              y + γ + a₀ + (a₀ + γ) = y + (γ + γ) + (a₀ + a₀) := by abel
              _ = y := by simp [CharTwo.add_self_eq_zero])
          right_inv := fun ⟨z, _, _⟩ ↦ Subtype.ext (by
            calc
              z + (a₀ + γ) + γ + a₀ = z + (γ + γ) + (a₀ + a₀) := by abel
              _ = z := by simp [CharTwo.add_self_eq_zero]) }
      -- Compute `2 * Nat.card (A ⊓ V) = Nat.card A` via the quotient `A ⧸ (A ⊓ V) ≃ (A ⊔ V) ⧸ V`.
      have hA_card : 2 * Nat.card (A ⊓ V : Submodule (ZMod 2) F) = Nat.card A := by
        let fA : A →ₗ[ZMod 2] (F ⧸ V) := V.mkQ.comp A.subtype
        have hker_fA : LinearMap.ker fA = (A ⊓ V).comap A.subtype := by
          ext ⟨a, ha⟩
          simp [fA, Submodule.Quotient.mk_eq_zero]
        have hrange_fA : LinearMap.range fA = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.range fA) := by
            rw [Module.finrank_pos_iff_exists_ne_zero]
            refine ⟨⟨fA ⟨a₀, ha₀A⟩, ⟨⟨a₀, ha₀A⟩, rfl⟩⟩, ?_⟩
            intro h
            have h0' : Submodule.Quotient.mk (p := V) a₀ = 0 := congrArg Subtype.val h
            exact ha₀V ((Submodule.Quotient.mk_eq_zero V).mp h0')
          have hle : Module.finrank (ZMod 2) (LinearMap.range fA) ≤ 1 := by
            rw [← hquot_dim]
            exact Submodule.finrank_le _
          rw [hquot_dim]
          omega
        have hrank := LinearMap.finrank_range_add_finrank_ker fA
        rw [hrange_fA, finrank_top, hquot_dim] at hrank
        have hker_dim :
            Module.finrank (ZMod 2) (LinearMap.ker fA) =
              Module.finrank (ZMod 2) (A ⊓ V : Submodule (ZMod 2) F) := by
          rw [hker_fA]
          have heq_sub : ((A ⊓ V).comap A.subtype : Submodule (ZMod 2) A) ≃ₗ[ZMod 2]
              (A ⊓ V : Submodule (ZMod 2) F) :=
            { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hx⟩
              invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hx.1⟩, hx⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          exact heq_sub.finrank_eq
        rw [hker_dim] at hrank
        rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := (A ⊓ V : Submodule (ZMod 2) F)),
          Module.natCard_eq_pow_finrank (K := ZMod 2) (V := A), Nat.card_zmod, ← hrank, pow_add,
          pow_one]
      rw [hcard_pre, Nat.card_congr hSV_equiv, hA_card]
      exact Set.mem_insert_of_mem 0 (Set.mem_singleton _)

/-- Parametrization of `{p : F × F | α * p.1 + β * p.2 + γ = 0}` as an affine line when `α ≠ 0`. -/
private lemma linearZeroSet_eq_affineLine_of_ne_zero [CharP F 2] {α : F} (hα : α ≠ 0) (β γ : F) :
    {p : F × F | α * p.1 + β * p.2 + γ = 0} =
      {(γ / α, (0 : F)) + t • (β / α, (1 : F)) | t : F} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨y, Prod.ext ?_ (by simp)⟩
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have h1 : α * x = γ + y * β := by
      have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
      linear_combination h - (β * y + γ) * h2
    calc
      γ / α + y * (β / α) = (γ + y * β) / α := by field_simp [hα]
      _ = (α * x) / α := by rw [h1]
      _ = x := mul_div_cancel_left₀ x hα
  · rintro ⟨t, ht⟩
    have hx : γ / α + t * (β / α) = x := congrArg Prod.fst ht
    have hy : t = y := by simpa using congrArg Prod.snd ht
    subst hy; rw [← hx]
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    field_simp [hα]
    linear_combination (γ + β * t) * h2

/-- Linear-equation form of the Denniston affine line intersection theorem: for every nonzero
`(α, β) ∈ F × F` and every `γ : F`, the line `{(x, y) | α * x + β * y + γ = 0}` meets
`dennistonAffineSet θ A` in either `0` or `Nat.card A` points. -/
theorem natCard_linearZeroSet_inter_dennistonAffineSet [Finite F] [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (A : Submodule (ZMod 2) F)
    {α β : F} (hαβ : α ≠ 0 ∨ β ≠ 0) (γ : F) :
    Nat.card (({p : F × F | α * p.1 + β * p.2 + γ = 0} ∩ dennistonAffineSet θ A : Set (F × F))) ∈
      ({0, Nat.card A} : Set ℕ) := by
  have hchar : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  rcases hαβ with hα | hβ
  · rw [linearZeroSet_eq_affineLine_of_ne_zero hα β γ]
    exact natCard_affineLine_inter_dennistonAffineSet hθ A (γ / α, 0) (by simp)
  · have hswap : {p : F × F | α * p.1 + β * p.2 + γ = 0} =
        {((0 : F), γ / β) + t • ((1 : F), α / β) | t : F} := by
      have h := linearZeroSet_eq_affineLine_of_ne_zero hβ α γ
      ext ⟨x, y⟩
      have hiff := Set.ext_iff.mp h (y, x)
      simp only [Set.mem_ofPred_eq] at hiff ⊢
      rw [show α * x + β * y + γ = β * y + α * x + γ by ring, hiff]
      refine exists_congr fun t ↦ ?_
      simp [Prod.ext_iff, and_comm]
    rw [hswap]
    exact natCard_affineLine_inter_dennistonAffineSet hθ A (0, γ / β) (by simp)

end DennistonAffineSet

/-! ### 3. Affine lift into `Fin 3 → F`, subspace sections, and extension-field orthogonality -/

section DennistonLift

variable {F : Type*} [Field F]

/-- The affine lift of `dennistonAffineSet θ A` into the plane `v 2 = 1` of `Fin 3 → F`. -/
def dennistonLift [Algebra (ZMod 2) F] (θ : F) (A : Submodule (ZMod 2) F) : Set (Fin 3 → F) :=
  {v : Fin 3 → F | v 2 = 1 ∧ dennistonQuadForm θ (v 0, v 1) ∈ A}

theorem dennistonLift_def [Algebra (ZMod 2) F] (θ : F) (A : Submodule (ZMod 2) F) :
    dennistonLift θ A = {v : Fin 3 → F | v 2 = 1 ∧ dennistonQuadForm θ (v 0, v 1) ∈ A} := rfl

@[simp, grind =]
theorem mem_dennistonLift_iff [Algebra (ZMod 2) F] (θ : F) (A : Submodule (ZMod 2) F)
    (v : Fin 3 → F) :
    v ∈ dennistonLift θ A ↔ v 2 = 1 ∧ dennistonQuadForm θ (v 0, v 1) ∈ A := Iff.rfl

/-- Canonical bijection between `dennistonLift θ A` and `dennistonAffineSet θ A`. -/
def dennistonLiftEquivAffineSet [Algebra (ZMod 2) F] (θ : F) (A : Submodule (ZMod 2) F) :
    dennistonLift θ A ≃ dennistonAffineSet θ A where
  toFun v := ⟨(v.val 0, v.val 1), v.property.2⟩
  invFun p := ⟨![p.val.1, p.val.2, 1], ⟨rfl, p.property⟩⟩
  left_inv v := Subtype.ext <| funext fun i ↦ by
    fin_cases i <;> first | rfl | exact v.property.1.symm
  right_inv _ := Subtype.ext (Prod.ext rfl rfl)

theorem dennistonLiftEquivAffineSet_def [Algebra (ZMod 2) F] (θ : F) (A : Submodule (ZMod 2) F) :
    dennistonLiftEquivAffineSet θ A =
      { toFun := fun v ↦ ⟨(v.val 0, v.val 1), v.property.2⟩
        invFun := fun p ↦ ⟨![p.val.1, p.val.2, 1], ⟨rfl, p.property⟩⟩
        left_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by
          fin_cases i <;> first | rfl | exact v.property.1.symm
        right_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl) } := rfl

@[simp, grind =]
theorem dennistonLiftEquivAffineSet_apply [Algebra (ZMod 2) F] (θ : F) (A : Submodule (ZMod 2) F)
    (v : dennistonLift θ A) :
    (dennistonLiftEquivAffineSet θ A v : F × F) = (v.val 0, v.val 1) := rfl

@[simp, grind =]
theorem dennistonLiftEquivAffineSet_symm_apply [Algebra (ZMod 2) F] (θ : F)
    (A : Submodule (ZMod 2) F) (p : dennistonAffineSet θ A) :
    ((dennistonLiftEquivAffineSet θ A).symm p : Fin 3 → F) = ![p.val.1, p.val.2, 1] := rfl

/-- Cardinality of the affine lift `dennistonLift θ A`:
`Nat.card (dennistonLift θ A) = (Nat.card A - 1) * Nat.card F + Nat.card A`. -/
theorem natCard_dennistonLift [Finite F] [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (A : Submodule (ZMod 2) F) :
    Nat.card (dennistonLift θ A) = (Nat.card A - 1) * Nat.card F + Nat.card A := by
  rw [Nat.card_congr (dennistonLiftEquivAffineSet θ A), natCard_dennistonAffineSet hθ A]

/-- The zero subspace of `Fin 3 → F` is disjoint from `dennistonLift θ A`. -/
theorem natCard_dennistonLift_inter_subspace_of_finrank_eq_zero [Algebra (ZMod 2) F]
    (θ : F) (A : Submodule (ZMod 2) F) (W : Submodule F (Fin 3 → F))
    (hW : Module.finrank F W = 0) :
    Nat.card ((dennistonLift θ A ∩ (W : Set (Fin 3 → F)) : Set (Fin 3 → F))) = 0 := by
  have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW
  have hempty : (dennistonLift θ A ∩ (W : Set (Fin 3 → F)) : Set (Fin 3 → F)) = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, mem_dennistonLift_iff, SetLike.mem_coe, hWbot,
      Submodule.mem_bot, Set.mem_empty_iff_false, iff_false, not_and]
    intro hv hv0
    have h01 : (0 : F) = 1 := by simpa [hv0] using hv.1
    exact zero_ne_one h01
  rw [hempty, Nat.card_coe_set_eq, Set.ncard_empty]

/-- Every `1`-dimensional subspace of `Fin 3 → F` meets `dennistonLift θ A` in at most `1` point. -/
theorem natCard_dennistonLift_inter_subspace_of_finrank_eq_one [Algebra (ZMod 2) F]
    (θ : F) (A : Submodule (ZMod 2) F) (W : Submodule F (Fin 3 → F))
    (hW : Module.finrank F W = 1) :
    Nat.card ((dennistonLift θ A ∩ (W : Set (Fin 3 → F)) : Set (Fin 3 → F))) ≤ 1 := by
  have hsub : Subsingleton (dennistonLift θ A ∩ (W : Set (Fin 3 → F)) : Set (Fin 3 → F)) := by
    constructor
    rintro ⟨u, huS, huW⟩ ⟨v, hvS, hvW⟩
    obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
      have hpos : 0 < Module.finrank F W := by omega
      obtain ⟨⟨w, hwW⟩, hw0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := W)).mp hpos
      exact ⟨w, hwW, fun h ↦ hw0 (Subtype.ext h)⟩
    have hspan : Submodule.span F {w} = W := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwW)
      · rw [finrank_span_singleton hw0, hW]
    have huW' : u ∈ Submodule.span F {w} := by rwa [hspan]
    have hvW' : v ∈ Submodule.span F {w} := by rwa [hspan]
    rw [Submodule.mem_span_singleton] at huW' hvW'
    obtain ⟨a, rfl⟩ := huW'
    obtain ⟨b, rfl⟩ := hvW'
    have ha : a * w 2 = 1 := huS.1
    have hb : b * w 2 = 1 := hvS.1
    have hw2 : w 2 ≠ 0 := fun h ↦ by simp [h] at ha
    have hab : a = b := mul_right_cancel₀ hw2 (ha.trans hb.symm)
    exact Subtype.ext (congrArg (· • w) hab)
  exact Finite.card_le_one_iff_subsingleton.mpr hsub

/-- Every `2`-dimensional subspace of `Fin 3 → F` meets `dennistonLift θ A` in either `0` or
`Nat.card A` points. -/
theorem natCard_dennistonLift_inter_subspace_of_finrank_eq_two [Finite F] [Algebra (ZMod 2) F]
    {θ : F} (hθ : Algebra.trace (ZMod 2) F θ = 1) (A : Submodule (ZMod 2) F)
    (W : Submodule F (Fin 3 → F)) (hW : Module.finrank F W = 2) :
    Nat.card ((dennistonLift θ A ∩ (W : Set (Fin 3 → F)) : Set (Fin 3 → F))) ∈
      ({0, Nat.card A} : Set ℕ) := by
  -- Realize the `2`-dimensional subspace `W` as the kernel of a nonzero linear functional
  -- `φ(x, y, z) = α * x + β * y + γ * z`.
  have hquot_dim : Module.finrank F ((Fin 3 → F) ⧸ W) = 1 := by
    have h := Submodule.finrank_quotient_add_finrank W
    rw [hW, Module.finrank_fin_fun] at h
    omega
  let e : ((Fin 3 → F) ⧸ W) ≃ₗ[F] F :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hquot_dim, Module.finrank_self])
  let φ : (Fin 3 → F) →ₗ[F] F := e.toLinearMap.comp W.mkQ
  have hker_φ : LinearMap.ker φ = W := by
    ext v
    simp [φ]
  set α : F := φ (Pi.single 0 1)
  set β : F := φ (Pi.single 1 1)
  set γ : F := φ (Pi.single 2 1)
  have hφ_eval : ∀ v : Fin 3 → F, φ v = α * v 0 + β * v 1 + γ * v 2 := by
    intro v
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul, α, β, γ]
    ring
  have hφ_ne_zero : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨hα, hβ, hγ⟩
    have hWtop : W = ⊤ := by
      ext v
      simp only [Submodule.mem_top, iff_true]
      rw [← hker_φ, LinearMap.mem_ker, hφ_eval, hα, hβ, hγ]
      simp
    rw [hWtop, finrank_top, Module.finrank_fin_fun] at hW
    omega
  by_cases hαβ : α = 0 ∧ β = 0
  · -- Then `W = {v | v 2 = 0}` is disjoint from `dennistonLift θ A`.
    have hγ : γ ≠ 0 := by
      rcases hφ_ne_zero with h | h | h
      · exact absurd hαβ.1 h
      · exact absurd hαβ.2 h
      · exact h
    have hempty : (dennistonLift θ A ∩ (W : Set (Fin 3 → F)) : Set (Fin 3 → F)) = ∅ := by
      ext v
      simp only [Set.mem_inter_iff, mem_dennistonLift_iff, SetLike.mem_coe, ← hker_φ,
        LinearMap.mem_ker, hφ_eval, hαβ.1, hαβ.2, zero_mul, zero_add, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hv hγv
      rw [hv.1, mul_one] at hγv
      exact hγ hγv
    rw [hempty, Nat.card_coe_set_eq, Set.ncard_empty]
    exact Set.mem_insert 0 _
  · have hαβ' : α ≠ 0 ∨ β ≠ 0 := by
      by_contra h
      push Not at h
      exact hαβ h
    have heq :
        (dennistonLift θ A ∩ (W : Set (Fin 3 → F)) : Set (Fin 3 → F)) ≃
          ({p : F × F | α * p.1 + β * p.2 + γ = 0} ∩ dennistonAffineSet θ A : Set (F × F)) :=
      { toFun := fun ⟨v, hvS, hvW⟩ ↦
          ⟨(v 0, v 1), by
            have hker : α * v 0 + β * v 1 + γ * v 2 = 0 := by
              rw [← hφ_eval, ← LinearMap.mem_ker, hker_φ]
              exact hvW
            rw [hvS.1, mul_one] at hker
            exact ⟨hker, hvS.2⟩⟩
        invFun := fun ⟨p, hpL, hpA⟩ ↦
          ⟨![p.1, p.2, 1],
            ⟨⟨rfl, hpA⟩, by
              rw [SetLike.mem_coe, ← hker_φ, LinearMap.mem_ker, hφ_eval]
              simpa using hpL⟩⟩
        left_inv := fun ⟨v, hvS, _⟩ ↦ Subtype.ext <| funext fun i ↦ by
          fin_cases i <;> first | rfl | exact hvS.1.symm
        right_inv := fun ⟨p, _, _⟩ ↦ Subtype.ext (Prod.ext rfl rfl) }
    rw [Nat.card_congr heq]
    exact natCard_linearZeroSet_inter_dennistonAffineSet hθ A hαβ' γ

/-- Every proper linear subspace `W < ⊤` of `Fin 3 → F` meets `dennistonLift θ A` in `0`, `1`, or
`Nat.card A` points. -/
theorem natCard_dennistonLift_inter_subspace_of_lt_top [Finite F] [Algebra (ZMod 2) F]
    {θ : F} (hθ : Algebra.trace (ZMod 2) F θ = 1) (A : Submodule (ZMod 2) F)
    (W : Submodule F (Fin 3 → F)) (hW : W < ⊤) :
    Nat.card ((dennistonLift θ A ∩ (W : Set (Fin 3 → F)) : Set (Fin 3 → F))) ∈
      ({0, 1, Nat.card A} : Set ℕ) := by
  have hlt : Module.finrank F W < 3 := by
    have h := Submodule.finrank_lt (ne_of_lt hW)
    rwa [Module.finrank_fin_fun] at h
  have hcases : Module.finrank F W = 0 ∨ Module.finrank F W = 1 ∨ Module.finrank F W = 2 := by
    omega
  rcases hcases with h0 | h1 | h2
  · rw [natCard_dennistonLift_inter_subspace_of_finrank_eq_zero θ A W h0]
    simp
  · have hle := natCard_dennistonLift_inter_subspace_of_finrank_eq_one θ A W h1
    have h01 : Nat.card ((dennistonLift θ A ∩ (W : Set (Fin 3 → F)) : Set (Fin 3 → F))) = 0 ∨
        Nat.card ((dennistonLift θ A ∩ (W : Set (Fin 3 → F)) : Set (Fin 3 → F))) = 1 := by
      omega
    rcases h01 with hc | hc <;> simp [hc]
  · have hmem := natCard_dennistonLift_inter_subspace_of_finrank_eq_two hθ A W h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with hc | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inr hc)

/-- For the zero vector `0 : Fin 3 → K` over any field extension `K / F`, every vector of
`dennistonLift θ A` is orthogonal to `0`, giving `(Nat.card A - 1) * Nat.card F + Nat.card A`
solutions. -/
theorem natCard_dennistonLift_orth_zero [Finite F] [Algebra (ZMod 2) F]
    {θ : F} (hθ : Algebra.trace (ZMod 2) F θ = 1) (A : Submodule (ZMod 2) F)
    (K : Type*) [Field K] [Algebra F K] :
    Nat.card {v : Fin 3 → F | v ∈ dennistonLift θ A ∧
        ∑ i : Fin 3, algebraMap F K (v i) * (0 : Fin 3 → K) i = 0} =
      (Nat.card A - 1) * Nat.card F + Nat.card A := by
  have hset :
      {v : Fin 3 → F | v ∈ dennistonLift θ A ∧
          ∑ i : Fin 3, algebraMap F K (v i) * (0 : Fin 3 → K) i = 0} =
        dennistonLift θ A := by
    ext v
    simp
  rw [hset, natCard_dennistonLift hθ A]

/-- **Extension-field orthogonality count for `dennistonLift`**: for any field extension `K / F`
(not assumed finite) and any nonzero vector `w : Fin 3 → K`, the number of vectors
`v ∈ dennistonLift θ A` orthogonal to `w` in `Fin 3 → K` lies in `{0, 1, Nat.card A}`. -/
theorem natCard_dennistonLift_orth_of_ne_zero [Finite F] [Algebra (ZMod 2) F]
    {θ : F} (hθ : Algebra.trace (ZMod 2) F θ = 1) (A : Submodule (ZMod 2) F)
    {K : Type*} [Field K] [Algebra F K] {w : Fin 3 → K} (hw : w ≠ 0) :
    Nat.card {v : Fin 3 → F | v ∈ dennistonLift θ A ∧
        ∑ i : Fin 3, algebraMap F K (v i) * w i = 0} ∈
      ({0, 1, Nat.card A} : Set ℕ) := by
  let Tw : (Fin 3 → F) →ₗ[F] K :=
    { toFun := fun v ↦ ∑ i : Fin 3, algebraMap F K (v i) * w i
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
          Finset.mul_sum, mul_assoc] }
  have hker_lt : LinearMap.ker Tw < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    refine hw (funext fun j ↦ ?_)
    have hj : (Pi.single j (1 : F) : Fin 3 → F) ∈ LinearMap.ker Tw := htop ▸ trivial
    have hval : Tw (Pi.single j (1 : F) : Fin 3 → F) = w j := by
      change ∑ i : Fin 3, algebraMap F K ((Pi.single j (1 : F) : Fin 3 → F) i) * w i = w j
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem
    simpa [hval] using LinearMap.mem_ker.mp hj
  have hset :
      {v : Fin 3 → F | v ∈ dennistonLift θ A ∧ ∑ i : Fin 3, algebraMap F K (v i) * w i = 0} =
        (dennistonLift θ A ∩ (LinearMap.ker Tw : Set (Fin 3 → F)) : Set (Fin 3 → F)) := by
    ext v; simp [Tw]
  rw [hset]
  exact natCard_dennistonLift_inter_subspace_of_lt_top hθ A (LinearMap.ker Tw) hker_lt

end DennistonLift

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Sharpness witness for the trace-`1` hypothesis in `dennistonQuadForm_eq_zero_iff`: when
`θ = 0` (so `Algebra.trace (ZMod 2) (ZMod 2) 0 = 0 ≠ 1`), `dennistonQuadForm 0` is isotropic
since `(0, 1) ≠ 0` yet `dennistonQuadForm 0 (0, 1) = 0`. -/
theorem dennistonQuadForm_isotropic_of_theta_zero :
    dennistonQuadForm (0 : ZMod 2) (0, 1) = 0 ∧ ((0 : ZMod 2), (1 : ZMod 2)) ≠ 0 :=
  ⟨by simp, by decide⟩

/-- Positive membership witness on `ZMod 2`: `![0, 0, 1] ∈ dennistonLift 1 ⊤`. -/
theorem mem_dennistonLift_zmod_two_witness :
    (![0, 0, 1] : Fin 3 → ZMod 2) ∈
      dennistonLift (1 : ZMod 2) (⊤ : Submodule (ZMod 2) (ZMod 2)) :=
  ⟨rfl, trivial⟩

/-- Negative membership witness on `ZMod 2`: `![0, 0, 0] ∉ dennistonLift 1 ⊤`. -/
theorem not_mem_dennistonLift_zmod_two_witness :
    (![0, 0, 0] : Fin 3 → ZMod 2) ∉
      dennistonLift (1 : ZMod 2) (⊤ : Submodule (ZMod 2) (ZMod 2)) := by
  simp

/-- Cardinality witness on `ZMod 2`: `dennistonLift (1 : ZMod 2) ⊤` has cardinality `4`
(matching `(|A| - 1) * |F| + |A| = (2 - 1) * 2 + 2 = 4`). -/
theorem natCard_dennistonLift_zmod_two_top :
    Nat.card (dennistonLift (1 : ZMod 2) (⊤ : Submodule (ZMod 2) (ZMod 2))) = 4 := by
  have hθ : Algebra.trace (ZMod 2) (ZMod 2) 1 = 1 := by simp
  have htop : Nat.card (⊤ : Submodule (ZMod 2) (ZMod 2)) = 2 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_top, Module.finrank_self,
      Nat.card_zmod, pow_one]
  rw [natCard_dennistonLift hθ, htop, Nat.card_zmod]

end Witnesses

end FiniteFieldIncidence

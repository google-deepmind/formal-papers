module

public import TauCeti.RingTheory.Grassmannian.ClosedCondition

import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.Grassmannian.EvalIdeal

/-!
# Ideal-Multiplication Content Loci and Quotient Algebras on Grassmannians

Let `R` be a commutative ring, let `S` be a commutative `R`-algebra (not assumed finitely
generated, Noetherian, or flat over `R` unless explicitly stated), and let `k : ℕ`. Whereas
Grothendieck's Grassmannian `G(k, A ⊗[R] S; A)` classifies `A`-submodules `N ≤ A ⊗[R] S` whose
quotient `(A ⊗[R] S) ⧸ N` is finitely generated projective of constant stalk rank `k` over `A`,
the affine Hilbert functor of `k` points isolates those submodules that are ideals of `A ⊗[R] S`,
so that `(A ⊗[R] S) ⧸ N` inherits a commutative `A`-algebra structure.

This module develops the ring-theoretic and functorial foundations of the ideal-multiplication
locus inside `G(k, A ⊗[R] S; A)`:

1. **Ideal-multiplication content locus (`hilbIdealLocus`)**: for `N : G(k, A ⊗[R] S; A)` with
   quotient map `π_N : A ⊗[R] S →ₗ[A] (A ⊗[R] S) ⧸ N`, `N.hilbIdealLocus : Ideal A` is the
   supremum over `s : S` of the Ohm--Rush `1 × 1` minors (content) ideals of the images of `N`
   under `π_N ∘ ((1 ⊗ₜ s) * ·)`. An `R`-algebra homomorphism `f : A →ₐ[R] B` annihilates
   `N.hilbIdealLocus` if and only if `(map f N).toSubmodule` underlies an ideal of `B ⊗[R] S`,
   equivalently is stable under multiplication by `1 ⊗ₜ s` for every `s : S`.
2. **Base-change compatibility and generator reduction**: formation of `hilbIdealLocus` commutes
   with arbitrary base change `(map f N).hilbIdealLocus = Ideal.map f N.hilbIdealLocus`, reduces
   from `S` to any `R`-algebra generating set `G ⊆ S` (`Algebra.adjoin R G = ⊤`), and yields a
   finitely generated ideal whenever `S` is of finite type over `R` and `N.toSubmodule` is finitely
   generated (in particular whenever `S` is module-finite over `R`).
3. **Quotient ideals, rank-`k` quotient algebras, and base-change isomorphism**: on the locus
   `N.hilbIdealLocus = ⊥`, `N.hilbIdeal hN : Ideal (A ⊗[R] S)` endows `N` with its unique ideal
   structure while keeping `(N.hilbIdeal hN).restrictScalars A = N.toSubmodule` definitionally,
   identifying `(A ⊗[R] S) ⧸ N.hilbIdeal hN` `A`-linearly with `(A ⊗[R] S) ⧸ N.toSubmodule`
   (`quotHilbIdealLinearEquiv`), establishing `hilbIdealLocusEquiv` with rank-`k` finite projective
   quotient ideals, and constructing the canonical `B`-algebra base-change isomorphism
   `quotHilbIdealMapAlgEquiv :`
   `((B ⊗[R] S) ⧸ (map f N).hilbIdeal _) ≃ₐ[B] B ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)`.
4. **Extreme rank `k = 0` and concrete `ℤ[X]` witnesses at `k = 2`**: every point of
   `G(0, A ⊗[R] S; A)` lies on the ideal locus (`hilbIdealLocus_of_zero`), while over `R = A = ℤ`
   and `S = ℤ[X]` at rank `k = 2`, `intPolySqSubOnePoint` (corresponding to `(X ^ 2 - 1)`) has
   vanishing ideal locus `⊥` whereas `intPolyNonIdealPoint` (cut out by the `0`-th and `2`-nd
   coefficients) has unit ideal locus `⊤ ≠ ⊥`.

## Main declarations

* `Module.Grassmannian.hilbIdealLocus`: the Ohm--Rush `1 × 1` minors ideal in `A` cutting out the
  closed locus where a Grassmannian point `N : G(k, A ⊗[R] S; A)` is an ideal of `A ⊗[R] S`.
* `Module.Grassmannian.hilbIdealLocus_le_ker_iff`,
  `Module.Grassmannian.hilbIdealLocus_le_ker_iff_forall_mul_mem`,
  `Module.Grassmannian.hilbIdealLocus_eq_bot_iff`,
  `Module.Grassmannian.hilbIdealLocus_eq_bot_tfae`: universal closed-condition characterizations.
* `Module.Grassmannian.hilbIdealLocus_map`, `Module.Grassmannian.hilbIdealLocus_map_eq_bot`:
  base-change commutation and stability of the ideal locus.
* `Module.Grassmannian.hilbIdealLocus_eq_iSup_of_adjoin_eq_top`,
  `Module.Grassmannian.hilbIdealLocus_fg_of_fg`, `Module.Grassmannian.hilbIdealLocus_fg`:
  reduction to algebra generators and finite generation of `hilbIdealLocus`.
* `Module.Grassmannian.hilbIdeal`, `Module.Grassmannian.quotHilbIdealLinearEquiv`,
  `Module.Grassmannian.hilbIdealLocusEquiv`: the ideal underlying an ideal-locus point, the
  `A`-linear quotient identification, and the bijection with ideals of finite projective rank-`k`
  quotient.
* `Module.Grassmannian.map_hilbIdeal`, `Module.Grassmannian.quotHilbIdealMapAlgEquiv`:
  extension ideal formula and canonical `B`-algebra base-change isomorphism for quotient algebras.
* `Module.Grassmannian.hilbIdealLocus_of_zero`: unconditional vanishing of `hilbIdealLocus` at
  rank `k = 0`.
* `Module.Grassmannian.intPolySqSubOnePoint`, `Module.Grassmannian.intPolyNonIdealPoint`,
  `Module.Grassmannian.hilbIdealLocus_intPolySqSubOnePoint`,
  `Module.Grassmannian.hilbIdealLocus_intPolyNonIdealPoint`,
  `Module.Grassmannian.exists_hilbIdealLocus_eq_bot_int`,
  `Module.Grassmannian.exists_hilbIdealLocus_ne_bot_int`: concrete positive and negative
  witnesses in `G(2, ℤ ⊗[ℤ] ℤ[X]; ℤ)`.
-/

public section

universe u v w

open TensorProduct

namespace Module.Grassmannian

/-! ### 1. Ideal-multiplication content locus, base change, and finite generation -/

section IdealLocus

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  {k : ℕ} {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- The **ideal-multiplication content locus** of a Grassmannian point `N : G(k, A ⊗[R] S; A)`:
the supremum over `s : S` of the Ohm--Rush `1 × 1` minors (content) ideals of the images of `N`
under left multiplication by `1 ⊗ₜ s` followed by the quotient projection
`A ⊗[R] S →ₗ[A] (A ⊗[R] S) ⧸ N.toSubmodule`. An `R`-algebra homomorphism `f : A →ₐ[R] B`
annihilates `N.hilbIdealLocus` if and only if `(map f N).toSubmodule` underlies an ideal of
`B ⊗[R] S` (`Module.Grassmannian.hilbIdealLocus_le_ker_iff`). -/
noncomputable def hilbIdealLocus (N : G(k, A ⊗[R] S; A)) : Ideal A :=
  ⨆ s : S, (N.toSubmodule.map
    (N.toSubmodule.mkQ ∘ₗ LinearMap.mulLeft A ((1 : A) ⊗ₜ[R] s))).minorsIdeal 1

/-- Definitional expansion of `Module.Grassmannian.hilbIdealLocus` as the supremum over `s : S`
of the `1 × 1` minors ideals of `(N.toSubmodule.mkQ ∘ₗ LinearMap.mulLeft A (1 ⊗ₜ s))(N)`. -/
theorem hilbIdealLocus_def (N : G(k, A ⊗[R] S; A)) :
    N.hilbIdealLocus =
      ⨆ s : S, (N.toSubmodule.map
        (N.toSubmodule.mkQ ∘ₗ LinearMap.mulLeft A ((1 : A) ⊗ₜ[R] s))).minorsIdeal 1 :=
  (rfl)

/-- Each functional evaluation `φ (π_N ((1 ⊗ₜ s) * z))` for `z ∈ N` belongs to
`N.hilbIdealLocus`. -/
theorem apply_mkQ_mul_mem_hilbIdealLocus {N : G(k, A ⊗[R] S; A)}
    (φ : Module.Dual A ((A ⊗[R] S) ⧸ N.toSubmodule)) (s : S) {z : A ⊗[R] S}
    (hz : z ∈ N.toSubmodule) :
    φ (N.toSubmodule.mkQ (((1 : A) ⊗ₜ[R] s) * z)) ∈ N.hilbIdealLocus :=
  Ideal.mem_iSup_of_mem s <|
    φ.apply_mem_minorsIdeal_one ⟨z, hz, rfl⟩

/-- Explicit upper-bound characterization of `N.hilbIdealLocus`: `N.hilbIdealLocus ≤ J` if and
only if every `A`-linear functional on `(A ⊗[R] S) ⧸ N` sends `π_N ((1 ⊗ₜ s) * z)` into `J` for
all `s : S` and `z ∈ N`. -/
theorem hilbIdealLocus_le_iff (N : G(k, A ⊗[R] S; A)) (J : Ideal A) :
    N.hilbIdealLocus ≤ J ↔
      ∀ (s : S) (φ : Module.Dual A ((A ⊗[R] S) ⧸ N.toSubmodule)) {z : A ⊗[R] S},
        z ∈ N.toSubmodule → φ (N.toSubmodule.mkQ (((1 : A) ⊗ₜ[R] s) * z)) ∈ J := by
  rw [hilbIdealLocus_def, iSup_le_iff]
  refine forall_congr' fun s ↦ ?_
  rw [Submodule.minorsIdeal_one_le_iff]
  constructor
  · exact fun h φ z hz ↦ h φ _ ⟨z, hz, rfl⟩
  · rintro h φ _ ⟨z, hz, rfl⟩
    exact h φ hz

private theorem minorsIdeal_mulLeft_le_ker_iff (f : A →ₐ[R] B) (N : G(k, A ⊗[R] S; A))
    (s : S) :
    (N.toSubmodule.map
      (N.toSubmodule.mkQ ∘ₗ LinearMap.mulLeft A ((1 : A) ⊗ₜ[R] s))).minorsIdeal 1 ≤
      RingHom.ker (f : A →+* B) ↔
      ∀ {z : B ⊗[R] S}, z ∈ (map f N).toSubmodule →
        ((1 : B) ⊗ₜ[R] s) * z ∈ (map f N).toSubmodule := by
  algebraize [f.toRingHom]
  have hf_eq : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun _ ↦ rfl
  have hgQ := TensorProduct.isBaseChange A ((A ⊗[R] S) ⧸ N.toSubmodule) B
  have hf : (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B) (.id R S)).toLinearMap =
      (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor S := by
    rw [Algebra.TensorProduct.toLinearMap_map, AlgebraTensorModule.map_eq, AlgHom.toLinearMap_id,
      LinearMap.rTensor]
  have hfmul (x y : A ⊗[R] S) :
      (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor S (x * y) =
        (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor S x *
          (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor S y := by
    simp only [← hf, AlgHom.toLinearMap_apply, map_mul]
  have hf1 :
      (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor S ((1 : A) ⊗ₜ[R] s) =
        (1 : B) ⊗ₜ[R] s := by
    simp
  have hmul := ker_baseChangeMkQ_le_ker_iff_minorsIdeal_le N.toSubmodule
    (baseChangeMkQ B N.toSubmodule ∘ₗ LinearMap.mulLeft B ((1 : B) ⊗ₜ[R] s))
    (N.toSubmodule.mkQ ∘ₗ LinearMap.mulLeft A ((1 : A) ⊗ₜ[R] s)) hgQ fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← hf1, ← hfmul,
        baseChangeMkQ_rTensor, LinearMap.comp_apply, TensorProduct.mk_apply,
        LinearMap.mulLeft_apply]
  rw [← hf_eq, map_toAlgHom_toSubmodule]
  exact hmul.symm

private theorem exists_ideal_restrictScalars_eq_iff_forall_mul_mem
    (M : Submodule B (B ⊗[R] S)) :
    (∃ I : Ideal (B ⊗[R] S), I.restrictScalars B = M) ↔
      ∀ (s : S) {z : B ⊗[R] S}, z ∈ M → ((1 : B) ⊗ₜ[R] s) * z ∈ M := by
  constructor
  · rintro ⟨I, rfl⟩ s z hz
    exact I.mul_mem_left ((1 : B) ⊗ₜ[R] s) hz
  · intro hmul
    have hmulAll (c : B ⊗[R] S) {z : B ⊗[R] S} (hz : z ∈ M) : c * z ∈ M := by
      induction c using TensorProduct.inductionOn with
      | tmul b s =>
        rw [tmul_eq_smul_one_tmul b s, smul_mul_assoc]
        exact M.smul_mem b (hmul s hz)
      | add x y hx hy =>
        rw [add_mul]
        exact M.add_mem hx hy
    exact ⟨{ M.toAddSubmonoid with smul_mem' := fun c _ hz ↦ hmulAll c hz }, rfl⟩

/-- Multiplier-stability universal property of `hilbIdealLocus`: for any `R`-algebra homomorphism
`f : A →ₐ[R] B`, `N.hilbIdealLocus ≤ RingHom.ker (f : A →+* B)` if and only if
`(map f N).toSubmodule` is closed under multiplication by `1 ⊗ₜ s` for every `s : S`. -/
theorem hilbIdealLocus_le_ker_iff_forall_mul_mem (f : A →ₐ[R] B) (N : G(k, A ⊗[R] S; A)) :
    N.hilbIdealLocus ≤ RingHom.ker (f : A →+* B) ↔
      ∀ (s : S) {z : B ⊗[R] S}, z ∈ (map f N).toSubmodule →
        ((1 : B) ⊗ₜ[R] s) * z ∈ (map f N).toSubmodule := by
  rw [hilbIdealLocus_def, iSup_le_iff]
  exact forall_congr' fun s ↦ minorsIdeal_mulLeft_le_ker_iff f N s

/-- **Universal closed-condition property of `hilbIdealLocus`.** For any `R`-algebra homomorphism
`f : A →ₐ[R] B` and `N : G(k, A ⊗[R] S; A)`, `f` kills `N.hilbIdealLocus` if and only if the
base-changed submodule `(map f N).toSubmodule` is the underlying `B`-submodule of an ideal of
`B ⊗[R] S`. -/
theorem hilbIdealLocus_le_ker_iff (f : A →ₐ[R] B) (N : G(k, A ⊗[R] S; A)) :
    N.hilbIdealLocus ≤ RingHom.ker (f : A →+* B) ↔
      ∃ I : Ideal (B ⊗[R] S), I.restrictScalars B = (map f N).toSubmodule :=
  (hilbIdealLocus_le_ker_iff_forall_mul_mem f N).trans
    (exists_ideal_restrictScalars_eq_iff_forall_mul_mem (map f N).toSubmodule).symm

/-- `N : G(k, A ⊗[R] S; A)` underlies an ideal of `A ⊗[R] S` if and only if
`N.hilbIdealLocus = ⊥`. -/
@[simp, grind =]
theorem hilbIdealLocus_eq_bot_iff (N : G(k, A ⊗[R] S; A)) :
    N.hilbIdealLocus = ⊥ ↔
      ∃ I : Ideal (A ⊗[R] S), I.restrictScalars A = N.toSubmodule := by
  have hker : RingHom.ker ((AlgHom.id R A : A →ₐ[R] A) : A →+* A) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id
  rw [← le_bot_iff, ← hker, hilbIdealLocus_le_ker_iff, map_id k (.of R A) N]

/-- `N.hilbIdealLocus = ⊥` if and only if `N.toSubmodule` is closed under multiplication by
`1 ⊗ₜ s` for every `s : S`. -/
theorem hilbIdealLocus_eq_bot_iff_forall_mul_mem (N : G(k, A ⊗[R] S; A)) :
    N.hilbIdealLocus = ⊥ ↔
      ∀ (s : S) {z : A ⊗[R] S}, z ∈ N.toSubmodule → ((1 : A) ⊗ₜ[R] s) * z ∈ N.toSubmodule :=
  (hilbIdealLocus_eq_bot_iff N).trans
    (exists_ideal_restrictScalars_eq_iff_forall_mul_mem N.toSubmodule)

/-- `N.hilbIdealLocus = ⊥` if and only if `N.toSubmodule` is closed under multiplication by all
elements of `A ⊗[R] S`. -/
theorem hilbIdealLocus_eq_bot_iff_forall_mul_mem' (N : G(k, A ⊗[R] S; A)) :
    N.hilbIdealLocus = ⊥ ↔
      ∀ (x : A ⊗[R] S) {z : A ⊗[R] S}, z ∈ N.toSubmodule → x * z ∈ N.toSubmodule := by
  rw [hilbIdealLocus_eq_bot_iff]
  refine ⟨fun ⟨I, hI⟩ x z hz ↦ ?_, fun h ↦ ?_⟩
  · rw [← hI] at hz ⊢
    exact I.mul_mem_left x hz
  · exact ⟨{ N.toSubmodule.toAddSubmonoid with smul_mem' := fun x _ hz ↦ h x hz }, rfl⟩

/-- Three-way equivalence characterizing vanishing of `N.hilbIdealLocus`:
(1) `N.hilbIdealLocus = ⊥`, (2) `N.toSubmodule` is the underlying `A`-submodule of an ideal of
`A ⊗[R] S`, and (3) `N.toSubmodule` is closed under left multiplication by `1 ⊗ₜ s` for every
`s : S`. -/
theorem hilbIdealLocus_eq_bot_tfae (N : G(k, A ⊗[R] S; A)) :
    List.TFAE
      [N.hilbIdealLocus = ⊥,
        ∃ I : Ideal (A ⊗[R] S), I.restrictScalars A = N.toSubmodule,
        ∀ (s : S) (z : A ⊗[R] S), z ∈ N.toSubmodule →
          ((1 : A) ⊗ₜ[R] s) * z ∈ N.toSubmodule] := by
  tfae_have 1 ↔ 2 := hilbIdealLocus_eq_bot_iff N
  tfae_have 1 ↔ 3 := hilbIdealLocus_eq_bot_iff_forall_mul_mem N
  tfae_finish

/-- **Formation of `hilbIdealLocus` commutes with base change** along any `R`-algebra homomorphism
`f : A →ₐ[R] B`. -/
@[simp]
theorem hilbIdealLocus_map (f : A →ₐ[R] B) (N : G(k, A ⊗[R] S; A)) :
    (map f N).hilbIdealLocus = Ideal.map (f : A →+* B) N.hilbIdealLocus := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.2 ?_)
  · let g := Ideal.Quotient.mkₐ R (Ideal.map (f : A →+* B) N.hilbIdealLocus)
    have h := (hilbIdealLocus_le_ker_iff (g.comp f) N).1 fun x hx ↦ by
      rw [RingHom.mem_ker, RingHom.coe_coe, AlgHom.comp_apply,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem (f : A →+* B) hx
    rw [map_comp] at h
    exact ((hilbIdealLocus_le_ker_iff g (map f N)).2 h).trans (Ideal.Quotient.mkₐ_ker R _).le
  · let g := Ideal.Quotient.mkₐ R (map f N).hilbIdealLocus
    have h := (hilbIdealLocus_le_ker_iff g (map f N)).1 (Ideal.Quotient.mkₐ_ker R _).ge
    rw [← map_comp] at h
    intro x hx
    have hx' := (hilbIdealLocus_le_ker_iff (g.comp f) N).2 h hx
    rwa [RingHom.mem_ker, RingHom.coe_coe, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hx'

/-- **Stability of the ideal locus under base change**: if `N.hilbIdealLocus = ⊥`, then
`(map f N).hilbIdealLocus = ⊥` for every `f : A →ₐ[R] B`. -/
theorem hilbIdealLocus_map_eq_bot {N : G(k, A ⊗[R] S; A)} (hN : N.hilbIdealLocus = ⊥)
    (f : A →ₐ[R] B) : (map f N).hilbIdealLocus = ⊥ := by
  rw [hilbIdealLocus_map, hN, Ideal.map_bot]

/-- **Reduction of `hilbIdealLocus` to `R`-algebra generators**: if `G ⊆ S` generates `S` as an
`R`-algebra (`Algebra.adjoin R G = ⊤`), then `N.hilbIdealLocus` is already generated by the
`1 × 1` minors ideals for multipliers `g ∈ G`. -/
theorem hilbIdealLocus_eq_iSup_of_adjoin_eq_top {G : Set S} (hG : Algebra.adjoin R G = ⊤)
    (N : G(k, A ⊗[R] S; A)) :
    N.hilbIdealLocus =
      ⨆ g : G, (N.toSubmodule.map
        (N.toSubmodule.mkQ ∘ₗ LinearMap.mulLeft A ((1 : A) ⊗ₜ[R] g.val))).minorsIdeal 1 := by
  set JG : Ideal A :=
    ⨆ g : G, (N.toSubmodule.map
      (N.toSubmodule.mkQ ∘ₗ LinearMap.mulLeft A ((1 : A) ⊗ₜ[R] g.val))).minorsIdeal 1
  refine le_antisymm ?_ (iSup_le fun g ↦ le_iSup_of_le g.val le_rfl)
  let q : A →ₐ[R] A ⧸ JG := Ideal.Quotient.mkₐ R JG
  have hqker : RingHom.ker (q : A →+* A ⧸ JG) = JG := Ideal.Quotient.mkₐ_ker R JG
  suffices hmul : ∀ (s : S) {z : (A ⧸ JG) ⊗[R] S},
      z ∈ (map q N).toSubmodule → ((1 : A ⧸ JG) ⊗ₜ[R] s) * z ∈ (map q N).toSubmodule by
    exact hqker ▸ (hilbIdealLocus_le_ker_iff_forall_mul_mem q N).2 hmul
  have hg_mem : ∀ g ∈ G, ∀ {z : (A ⧸ JG) ⊗[R] S},
      z ∈ (map q N).toSubmodule → ((1 : A ⧸ JG) ⊗ₜ[R] g) * z ∈ (map q N).toSubmodule := by
    intro g hg
    refine (minorsIdeal_mulLeft_le_ker_iff q N g).1 ?_
    rw [hqker]
    exact le_iSup (fun x : G ↦ (N.toSubmodule.map
      (N.toSubmodule.mkQ ∘ₗ LinearMap.mulLeft A ((1 : A) ⊗ₜ[R] x.val))).minorsIdeal 1) ⟨g, hg⟩
  intro s
  have hs : s ∈ Algebra.adjoin R G := hG ▸ Algebra.mem_top
  induction hs using Algebra.adjoin_induction with
  | mem g hg => exact fun hz ↦ hg_mem g hg hz
  | algebraMap r =>
    intro z hz
    have hsmul : ((1 : A ⧸ JG) ⊗ₜ[R] algebraMap R S r) * z = algebraMap R (A ⧸ JG) r • z := by
      have h1 : ((1 : A ⧸ JG) ⊗ₜ[R] algebraMap R S r) =
          algebraMap R (A ⧸ JG) r • (1 : (A ⧸ JG) ⊗[R] S) := by
        rw [Algebra.algebraMap_eq_smul_one, tmul_smul, ← algebraMap_smul (A ⧸ JG)]
        rfl
      rw [h1, smul_mul_assoc, one_mul]
    rw [hsmul]
    exact (map q N).toSubmodule.smul_mem _ hz
  | add s₁ s₂ _ _ hs₁ hs₂ =>
    intro z hz
    rw [tmul_add, add_mul]
    exact (map q N).toSubmodule.add_mem (hs₁ hz) (hs₂ hz)
  | mul s₁ s₂ _ _ hs₁ hs₂ =>
    intro z hz
    have hmul_tmul :
        ((1 : A ⧸ JG) ⊗ₜ[R] (s₁ * s₂)) * z =
          ((1 : A ⧸ JG) ⊗ₜ[R] s₁) * (((1 : A ⧸ JG) ⊗ₜ[R] s₂) * z) := by
      rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hmul_tmul]
    exact hs₁ (hs₂ hz)

/-- **Finite generation of `hilbIdealLocus` for finite-type `S` and finitely generated `N`.**
Whenever `S` is a finitely generated `R`-algebra and `N.toSubmodule` is finitely generated over
`A`, `N.hilbIdealLocus` is a finitely generated ideal of `A`. -/
theorem hilbIdealLocus_fg_of_fg [Algebra.FiniteType R S] {N : G(k, A ⊗[R] S; A)}
    (hN : N.toSubmodule.FG) : N.hilbIdealLocus.FG := by
  obtain ⟨G, hG⟩ := Algebra.FiniteType.out (R := R) (A := S)
  rw [hilbIdealLocus_eq_iSup_of_adjoin_eq_top hG N]
  exact Submodule.fg_iSup _ fun _ ↦ (hN.map _).minorsIdeal_one

/-- **Finite generation of `hilbIdealLocus` for module-finite `S`.** When `S` is finitely
generated as an `R`-module, every Grassmannian point `N : G(k, A ⊗[R] S; A)` has finitely
generated underlying `A`-submodule, so `N.hilbIdealLocus` is unconditionally finitely generated. -/
theorem hilbIdealLocus_fg [Module.Finite R S] (N : G(k, A ⊗[R] S; A)) :
    N.hilbIdealLocus.FG := by
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := S)
  have hN : N.toSubmodule.FG := N.fg_toSubmodule
  rw [hilbIdealLocus_def, Submodule.iSup_minorsIdeal_one_map_eq (s := (G : Set S)) N.toSubmodule
      (fun s ↦ N.toSubmodule.mkQ ∘ₗ LinearMap.mulLeft A ((1 : A) ⊗ₜ[R] s))
      (fun _ _ ↦ by ext; simp [tmul_add, add_mul])
      (fun _ _ ↦ by ext; simp [tmul_smul, ← algebraMap_smul A]) hG]
  exact Submodule.fg_iSup _ fun _ ↦ (hN.map _).minorsIdeal_one

end IdealLocus

/-! ### 2. Quotient ideal, quotient algebra, rank/finiteness, and base-change isomorphism -/

section QuotientAlgebra

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  {k : ℕ} {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

section HilbIdeal

variable (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)

/-- The ideal of `A ⊗[R] S` underlying a point `N : G(k, A ⊗[R] S; A)` on the ideal locus
`N.hilbIdealLocus = ⊥`. Its underlying additive submonoid is `N.toSubmodule.toAddSubmonoid`, so
`(N.hilbIdeal hN).restrictScalars A = N.toSubmodule` holds definitionally. -/
@[expose] noncomputable def hilbIdeal : Ideal (A ⊗[R] S) where
  __ := N.toSubmodule.toAddSubmonoid
  smul_mem' c _ hy := (hilbIdealLocus_eq_bot_iff_forall_mul_mem' N).1 hN c hy

/-- Definitional constructor identity for `Module.Grassmannian.hilbIdeal`. -/
theorem hilbIdeal_def :
    N.hilbIdeal hN =
      { N.toSubmodule.toAddSubmonoid with
        smul_mem' := fun c _ hy ↦ (hilbIdealLocus_eq_bot_iff_forall_mul_mem' N).1 hN c hy } :=
  (rfl)

/-- Restricting scalars of `N.hilbIdeal hN` to `A` recovers `N.toSubmodule` definitionally. -/
@[simp, grind =]
theorem restrictScalars_hilbIdeal : (N.hilbIdeal hN).restrictScalars A = N.toSubmodule :=
  (rfl)

/-- Membership in `N.hilbIdeal hN` coincides definitionally with membership in `N.toSubmodule`. -/
@[simp, grind =]
theorem mem_hilbIdeal {x : A ⊗[R] S} : x ∈ N.hilbIdeal hN ↔ x ∈ N.toSubmodule :=
  Iff.rfl

/-- Uniqueness of `N.hilbIdeal hN`: any ideal of `A ⊗[R] S` whose underlying `A`-submodule is
`N.toSubmodule` equals `N.hilbIdeal hN`. -/
theorem hilbIdeal_eq {I : Ideal (A ⊗[R] S)} (hI : I.restrictScalars A = N.toSubmodule) :
    N.hilbIdeal hN = I :=
  Submodule.restrictScalars_injective A _ _ ((restrictScalars_hilbIdeal N hN).trans hI.symm)

/-- On the ideal locus `N.hilbIdealLocus = ⊥`, the ideal of `A ⊗[R] S` generated by `N` is
`N.hilbIdeal hN`. -/
@[simp]
theorem span_toSubmodule_eq_hilbIdeal :
    Ideal.span (N.toSubmodule : Set (A ⊗[R] S)) = N.hilbIdeal hN :=
  Ideal.span_eq (N.hilbIdeal hN)

/-- Canonical `A`-linear equivalence between the quotient `A`-algebra `(A ⊗[R] S) ⧸ N.hilbIdeal hN`
and the Grassmannian quotient `A`-module `(A ⊗[R] S) ⧸ N.toSubmodule`, acting as the identity on
quotient classes. -/
@[expose] noncomputable def quotHilbIdealLinearEquiv :
    ((A ⊗[R] S) ⧸ N.hilbIdeal hN) ≃ₗ[A] ((A ⊗[R] S) ⧸ N.toSubmodule) :=
  (Submodule.Quotient.restrictScalarsEquiv A (N.hilbIdeal hN)).symm.trans
    (Submodule.quotEquivOfEq _ _ (restrictScalars_hilbIdeal N hN))

/-- Definitional description of `Module.Grassmannian.quotHilbIdealLinearEquiv`. -/
theorem quotHilbIdealLinearEquiv_def :
    quotHilbIdealLinearEquiv N hN =
      (Submodule.Quotient.restrictScalarsEquiv A (N.hilbIdeal hN)).symm.trans
        (Submodule.quotEquivOfEq _ _ (restrictScalars_hilbIdeal N hN)) :=
  (rfl)

/-- `quotHilbIdealLinearEquiv` sends the ideal-quotient class of `x` to its submodule-quotient
class. -/
@[simp, grind =]
theorem quotHilbIdealLinearEquiv_mk (x : A ⊗[R] S) :
    quotHilbIdealLinearEquiv N hN (Ideal.Quotient.mk (N.hilbIdeal hN) x) =
      Submodule.Quotient.mk x :=
  (rfl)

/-- `(quotHilbIdealLinearEquiv N hN).symm` sends the submodule-quotient class of `x` to its
ideal-quotient class. -/
@[simp, grind =]
theorem quotHilbIdealLinearEquiv_symm_mk (x : A ⊗[R] S) :
    (quotHilbIdealLinearEquiv N hN).symm (Submodule.Quotient.mk x) =
      Ideal.Quotient.mk (N.hilbIdeal hN) x :=
  (rfl)

/-- The quotient `A`-algebra `(A ⊗[R] S) ⧸ N.hilbIdeal hN` is module-finite over `A`. -/
instance instFiniteQuotientHilbIdeal : Module.Finite A ((A ⊗[R] S) ⧸ N.hilbIdeal hN) :=
  Module.Finite.equiv (quotHilbIdealLinearEquiv N hN).symm

/-- The quotient `A`-algebra `(A ⊗[R] S) ⧸ N.hilbIdeal hN` is projective as an `A`-module. -/
instance instProjectiveQuotientHilbIdeal : Module.Projective A ((A ⊗[R] S) ⧸ N.hilbIdeal hN) :=
  Module.Projective.of_equiv (quotHilbIdealLinearEquiv N hN).symm

/-- The quotient `A`-algebra `(A ⊗[R] S) ⧸ N.hilbIdeal hN` is finitely presented over `A`. -/
instance instFinitePresentationQuotientHilbIdeal :
    Module.FinitePresentation A ((A ⊗[R] S) ⧸ N.hilbIdeal hN) :=
  Module.finitePresentation_of_projective A ((A ⊗[R] S) ⧸ N.hilbIdeal hN)

/-- The quotient `A`-algebra `(A ⊗[R] S) ⧸ N.hilbIdeal hN` is flat over `A`. -/
instance instFlatQuotientHilbIdeal : Module.Flat A ((A ⊗[R] S) ⧸ N.hilbIdeal hN) :=
  Module.Flat.of_projective

/-- The quotient `A`-algebra `(A ⊗[R] S) ⧸ N.hilbIdeal hN` has constant stalk rank `k` at every
prime ideal `p : PrimeSpectrum A`. -/
@[simp]
theorem rankAtStalk_quotient_hilbIdeal (p : PrimeSpectrum A) :
    Module.rankAtStalk ((A ⊗[R] S) ⧸ N.hilbIdeal hN) p = k := by
  rw [Module.rankAtStalk_eq_of_equiv (quotHilbIdealLinearEquiv N hN)]
  exact N.rankAtStalk_eq p

end HilbIdeal

section HilbIdealLocusEquiv

/-- **Canonical bijection between ideal-locus Grassmannian points and ideals with finite projective
constant-rank-`k` quotient.** Sending `(N, hN)` to `N.hilbIdeal hN` identifies
`{N : G(k, A ⊗[R] S; A) // N.hilbIdealLocus = ⊥}` with ideals `I : Ideal (A ⊗[R] S)` such that
`(A ⊗[R] S) ⧸ I` is finitely generated, projective, and of constant stalk rank `k` over `A`. -/
noncomputable def hilbIdealLocusEquiv :
    {N : G(k, A ⊗[R] S; A) // N.hilbIdealLocus = ⊥} ≃
      {I : Ideal (A ⊗[R] S) //
        Module.Finite A ((A ⊗[R] S) ⧸ I) ∧ Module.Projective A ((A ⊗[R] S) ⧸ I) ∧
          ∀ p : PrimeSpectrum A, Module.rankAtStalk ((A ⊗[R] S) ⧸ I) p = k} where
  toFun N := ⟨N.val.hilbIdeal N.property,
    ⟨inferInstance, inferInstance, rankAtStalk_quotient_hilbIdeal N.val N.property⟩⟩
  invFun I :=
    have := I.property.1
    have := I.property.2.1
    ⟨{ toSubmodule := I.val.restrictScalars A
       finite_quotient :=
         Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv A I.val).symm
       projective_quotient :=
         Module.Projective.of_equiv (Submodule.Quotient.restrictScalarsEquiv A I.val).symm
       rankAtStalk_eq p := by
         rw [Module.rankAtStalk_eq_of_equiv (Submodule.Quotient.restrictScalarsEquiv A I.val)]
         exact I.property.2.2 p },
      (hilbIdealLocus_eq_bot_iff _).2 ⟨I.val, rfl⟩⟩
  left_inv N := Subtype.ext <| Grassmannian.ext <| restrictScalars_hilbIdeal N.val N.property
  right_inv I := Subtype.ext <| Ideal.ext fun _ ↦ Iff.rfl

/-- Explicit component description of `Module.Grassmannian.hilbIdealLocusEquiv` on subtypes. -/
theorem hilbIdealLocusEquiv_def (N : {N : G(k, A ⊗[R] S; A) // N.hilbIdealLocus = ⊥}) :
    hilbIdealLocusEquiv N =
      ⟨N.val.hilbIdeal N.property,
        ⟨inferInstance, inferInstance, rankAtStalk_quotient_hilbIdeal N.val N.property⟩⟩ :=
  (rfl)

/-- The underlying ideal of `hilbIdealLocusEquiv N` is `N.1.hilbIdeal N.2`. -/
@[simp]
theorem hilbIdealLocusEquiv_apply_coe (N : {N : G(k, A ⊗[R] S; A) // N.hilbIdealLocus = ⊥}) :
    (hilbIdealLocusEquiv N).val = N.val.hilbIdeal N.property :=
  (rfl)

/-- The underlying `A`-submodule of `(hilbIdealLocusEquiv.symm I).1` is `I.1.restrictScalars A`. -/
@[simp]
theorem toSubmodule_hilbIdealLocusEquiv_symm_apply
    (I : {I : Ideal (A ⊗[R] S) //
      Module.Finite A ((A ⊗[R] S) ⧸ I) ∧ Module.Projective A ((A ⊗[R] S) ⧸ I) ∧
        ∀ p : PrimeSpectrum A, Module.rankAtStalk ((A ⊗[R] S) ⧸ I) p = k}) :
    (hilbIdealLocusEquiv.symm I).val.toSubmodule = I.val.restrictScalars A :=
  (rfl)

end HilbIdealLocusEquiv

section BaseChangeAlgebra

variable {N : G(k, A ⊗[R] S; A)} (hN : N.hilbIdealLocus = ⊥)
  [Algebra A B] [IsScalarTower R A B]

/-- Along any scalar tower `R → A → B`, the extension ideal of `N.hilbIdeal hN` in `B ⊗[R] S`
along `f ⊗ id_S` coincides with `(map f N).hilbIdeal _`. -/
theorem map_hilbIdeal :
    (N.hilbIdeal hN).map
      ((Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B) (AlgHom.id R S) :
          A ⊗[R] S →ₐ[R] B ⊗[R] S) : A ⊗[R] S →+* B ⊗[R] S) =
      (map (IsScalarTower.toAlgHom R A B) N).hilbIdeal (hilbIdealLocus_map_eq_bot hN _) := by
  rw [← span_toSubmodule_eq_hilbIdeal N hN, ← span_toSubmodule_map,
    span_toSubmodule_eq_hilbIdeal]

private noncomputable def hilbBaseChangeAlgHom :
    B ⊗[R] S →ₐ[B] B ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN) :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.includeLeft : B →ₐ[B] B ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN))
    ((Algebra.TensorProduct.includeRight.restrictScalars R).comp
      (((Ideal.Quotient.mkₐ A (N.hilbIdeal hN)).restrictScalars R).comp
        Algebra.TensorProduct.includeRight))
    fun b s ↦ by
      rw [Commute, SemiconjBy]
      simp [Algebra.TensorProduct.tmul_mul_tmul]

private theorem hilbBaseChangeAlgHom_tmul (b : B) (s : S) :
    hilbBaseChangeAlgHom (B := B) hN (b ⊗ₜ[R] s) =
      b ⊗ₜ[A] Ideal.Quotient.mk (N.hilbIdeal hN) ((1 : A) ⊗ₜ[R] s) := by
  simp [hilbBaseChangeAlgHom, Algebra.TensorProduct.tmul_mul_tmul]

private theorem hilbBaseChangeAlgHom_apply (x : B ⊗[R] S) :
    hilbBaseChangeAlgHom (B := B) hN x =
      (quotHilbIdealLinearEquiv N hN).symm.baseChange A B _ _
        (baseChangeMkQ B N.toSubmodule x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b s => simp [hilbBaseChangeAlgHom_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private theorem hilbBaseChangeAlgHom_surjective :
    Function.Surjective (hilbBaseChangeAlgHom (B := B) hN) := by
  intro z
  obtain ⟨x, hx⟩ := baseChangeMkQ_surjective (B := B) N.toSubmodule
    (((quotHilbIdealLinearEquiv N hN).symm.baseChange A B _ _).symm z)
  exact ⟨x, by rw [hilbBaseChangeAlgHom_apply, hx, LinearEquiv.apply_symm_apply]⟩

private theorem ker_hilbBaseChangeAlgHom :
    RingHom.ker ((hilbBaseChangeAlgHom (B := B) hN) :
      B ⊗[R] S →+* B ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) =
      (map (IsScalarTower.toAlgHom R A B) N).hilbIdeal (hilbIdealLocus_map_eq_bot hN _) := by
  ext x
  rw [RingHom.mem_ker, RingHom.coe_coe, mem_hilbIdeal,
    map_toAlgHom_toSubmodule, LinearMap.mem_ker, hilbBaseChangeAlgHom_apply,
    LinearEquiv.map_eq_zero_iff]

/-- **Base-change `B`-algebra isomorphism for quotient algebras on the ideal locus.**
For `N : G(k, A ⊗[R] S; A)` with `N.hilbIdealLocus = ⊥` and any `A`-algebra `B` forming a scalar
tower `R → A → B`, descending `b ⊗ₜ s ↦ b ⊗ₜ [1 ⊗ₜ s]` yields a canonical `B`-algebra isomorphism
`((B ⊗[R] S) ⧸ (map f N).hilbIdeal _) ≃ₐ[B] B ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)`. -/
noncomputable def quotHilbIdealMapAlgEquiv :
    ((B ⊗[R] S) ⧸ (map (IsScalarTower.toAlgHom R A B) N).hilbIdeal
      (hilbIdealLocus_map_eq_bot hN _)) ≃ₐ[B] B ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN) :=
  (Ideal.quotientEquivAlgOfEq B (ker_hilbBaseChangeAlgHom (B := B) hN).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (hilbBaseChangeAlgHom_surjective (B := B) hN))

/-- Explicit definition of `Module.Grassmannian.quotHilbIdealMapAlgEquiv` on quotient classes via
the scalar-extended quotient map `baseChangeMkQ`. -/
theorem quotHilbIdealMapAlgEquiv_def (x : B ⊗[R] S) :
    quotHilbIdealMapAlgEquiv (B := B) hN (Ideal.Quotient.mk _ x) =
      (quotHilbIdealLinearEquiv N hN).symm.baseChange A B _ _
        (baseChangeMkQ B N.toSubmodule x) :=
  hilbBaseChangeAlgHom_apply (B := B) hN x

/-- `quotHilbIdealMapAlgEquiv` sends the quotient class of `b ⊗ₜ[R] s` to
`b ⊗ₜ[A] [1 ⊗ₜ[R] s]`. -/
@[simp]
theorem quotHilbIdealMapAlgEquiv_mk_tmul (b : B) (s : S) :
    quotHilbIdealMapAlgEquiv (B := B) hN (Ideal.Quotient.mk _ (b ⊗ₜ[R] s)) =
      b ⊗ₜ[A] Ideal.Quotient.mk (N.hilbIdeal hN) ((1 : A) ⊗ₜ[R] s) :=
  hilbBaseChangeAlgHom_tmul (B := B) hN b s

/-- `(quotHilbIdealMapAlgEquiv hN).symm` sends `b ⊗ₜ[A] [x]` to the `b`-scaled base-changed class
of `x`. -/
@[simp]
theorem quotHilbIdealMapAlgEquiv_symm_tmul_mk (b : B) (x : A ⊗[R] S) :
    (quotHilbIdealMapAlgEquiv (B := B) hN).symm
        (b ⊗ₜ[A] Ideal.Quotient.mk (N.hilbIdeal hN) x) =
      b • Ideal.Quotient.mk _ ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor S x) := by
  apply (quotHilbIdealMapAlgEquiv (B := B) hN).injective
  rw [AlgEquiv.apply_symm_apply, map_smul, quotHilbIdealMapAlgEquiv_def, baseChangeMkQ_rTensor]
  simp [smul_tmul']

end BaseChangeAlgebra

/-! ### 3. Extreme rank `k = 0` -/

/-- Every point `N : G(0, A ⊗[R] S; A)` of rank `0` has `N.toSubmodule = ⊤`, hence unconditionally
lies on the ideal locus `N.hilbIdealLocus = ⊥`. -/
@[simp]
theorem hilbIdealLocus_of_zero (N : G(0, A ⊗[R] S; A)) : N.hilbIdealLocus = ⊥ := by
  have : Module.Flat A ((A ⊗[R] S) ⧸ N.toSubmodule) := Module.Flat.of_projective
  have hsub : Subsingleton ((A ⊗[R] S) ⧸ N.toSubmodule) :=
    (Module.rankAtStalk_eq_zero_iff_subsingleton (R := A)).1 (funext N.rankAtStalk_eq)
  have htop : N.toSubmodule = ⊤ := Submodule.Quotient.subsingleton_iff.1 hsub
  exact (hilbIdealLocus_eq_bot_iff_forall_mul_mem N).2 fun _ _ _ ↦ htop ▸ Submodule.mem_top

end QuotientAlgebra

/-! ### 4. Concrete positive and negative witnesses over `ℤ` and `ℤ[X]` at `k = 2` -/

section IntPolyWitnesses

open Polynomial

private theorem monic_X_sq_sub_one_int : Monic (X ^ 2 - 1 : ℤ[X]) := by
  simpa using monic_X_pow_sub_C (1 : ℤ) (by norm_num : 2 ≠ 0)

private noncomputable def sqSubOneIntBasis :
    Module.Basis (Fin 2) ℤ (AdjoinRoot (X ^ 2 - 1 : ℤ[X])) :=
  (AdjoinRoot.powerBasis' monic_X_sq_sub_one_int).basis.reindex
    (finCongr (by
      rw [AdjoinRoot.powerBasis'_dim]
      simpa using natDegree_X_pow_sub_C (n := 2) (a := (1 : ℤ))))

private noncomputable def sqSubOneIntQuotAlg :
    ℤ ⊗[ℤ] ℤ[X] →ₐ[ℤ] AdjoinRoot (X ^ 2 - 1 : ℤ[X]) :=
  (AdjoinRoot.mkₐ (X ^ 2 - 1 : ℤ[X])).comp (Algebra.TensorProduct.lid ℤ ℤ[X]).toAlgHom

private noncomputable def sqSubOneIntIdeal : Ideal (ℤ ⊗[ℤ] ℤ[X]) :=
  RingHom.ker (sqSubOneIntQuotAlg : ℤ ⊗[ℤ] ℤ[X] →+* AdjoinRoot (X ^ 2 - 1 : ℤ[X]))

private noncomputable def sqSubOneIntQuotEquiv :
    ((ℤ ⊗[ℤ] ℤ[X]) ⧸ sqSubOneIntIdeal) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (Ideal.quotientKerAlgEquivOfSurjective
    (Ideal.Quotient.mk_surjective.comp
      (Algebra.TensorProduct.lid ℤ ℤ[X]).surjective)).toLinearEquiv.trans
    sqSubOneIntBasis.equivFun

/-- Positive witness in `G(2, ℤ ⊗[ℤ] ℤ[X]; ℤ)`: the Grassmannian point corresponding to the
principal ideal `(X ^ 2 - 1) ⊆ ℤ[X]`, whose quotient `ℤ[X] ⧸ (X ^ 2 - 1) ≅ ℤ²` is free of rank
`2` over `ℤ`. -/
noncomputable def intPolySqSubOnePoint : G(2, ℤ ⊗[ℤ] ℤ[X]; ℤ) :=
  (hilbIdealLocusEquiv.symm
    ⟨sqSubOneIntIdeal,
      Module.Finite.equiv sqSubOneIntQuotEquiv.symm,
      Module.Projective.of_equiv sqSubOneIntQuotEquiv.symm,
      fun p ↦ by
        rw [Module.rankAtStalk_eq_of_equiv sqSubOneIntQuotEquiv]
        simp⟩).val

/-- The Grassmannian point `intPolySqSubOnePoint` corresponding to `(X ^ 2 - 1) ⊆ ℤ[X]` lies on the
ideal-multiplication locus (`hilbIdealLocus = ⊥`). -/
@[simp]
theorem hilbIdealLocus_intPolySqSubOnePoint : intPolySqSubOnePoint.hilbIdealLocus = ⊥ :=
  (hilbIdealLocusEquiv.symm _).property

private noncomputable def nonIdealIntCoeffMap : ℤ ⊗[ℤ] ℤ[X] →ₗ[ℤ] (Fin 2 → ℤ) :=
  (LinearMap.pi fun i : Fin 2 ↦ lcoeff ℤ (if i = 0 then 0 else 2)).comp
    (Algebra.TensorProduct.lid ℤ ℤ[X]).toLinearMap

private theorem nonIdealIntCoeffMap_apply (z : ℤ ⊗[ℤ] ℤ[X]) (i : Fin 2) :
    nonIdealIntCoeffMap z i =
      (Algebra.TensorProduct.lid ℤ ℤ[X] z).coeff (if i = 0 then 0 else 2) :=
  (rfl)

private theorem nonIdealIntCoeffMap_surjective : Function.Surjective nonIdealIntCoeffMap :=
  fun w ↦ ⟨1 ⊗ₜ (C (w 0) + C (w 1) * X ^ 2), by
    ext i
    rw [nonIdealIntCoeffMap_apply, Algebra.TensorProduct.lid_tmul, one_smul]
    fin_cases i
    · simp
    · dsimp only
      rw [ite_eq_right_iff.2 (by decide), coeff_add, coeff_C,
        ite_eq_right_iff.2 fun h ↦ absurd h (by decide),
        zero_add, coeff_C_mul, coeff_X_pow, ite_eq_left_iff.2 fun h ↦ (h rfl).elim, mul_one]
      rfl⟩

/-- Negative witness in `G(2, ℤ ⊗[ℤ] ℤ[X]; ℤ)`: the kernel of `1 ⊗ₜ f ↦ ![f.coeff 0, f.coeff 2]`,
spanned as a complementary `ℤ`-direct summand to `ℤ · 1 ⊕ ℤ · X²` by `{X} ∪ {X ^ m | m ≥ 3}`. It
contains `1 ⊗ₜ X` but not `(1 ⊗ₜ X) * (1 ⊗ₜ X) = 1 ⊗ₜ X ^ 2`, so it fails to be an ideal. -/
noncomputable def intPolyNonIdealPoint : G(2, ℤ ⊗[ℤ] ℤ[X]; ℤ) :=
  ofSurjective nonIdealIntCoeffMap nonIdealIntCoeffMap_surjective fun _ ↦ by simp

/-- The non-ideal Grassmannian point `intPolyNonIdealPoint` has unit ideal-multiplication content
locus `hilbIdealLocus = ⊤`. -/
@[simp]
theorem hilbIdealLocus_intPolyNonIdealPoint : intPolyNonIdealPoint.hilbIdealLocus = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  let l : ℤ ⊗[ℤ] ℤ[X] →ₗ[ℤ] ℤ := (LinearMap.proj (1 : Fin 2)).comp nonIdealIntCoeffMap
  have hker : intPolyNonIdealPoint.toSubmodule ≤ LinearMap.ker l := by
    intro z hz
    rw [intPolyNonIdealPoint, toSubmodule_ofSurjective, LinearMap.mem_ker] at hz
    rw [LinearMap.mem_ker]
    exact congrFun hz 1
  let φ : Module.Dual ℤ ((ℤ ⊗[ℤ] ℤ[X]) ⧸ intPolyNonIdealPoint.toSubmodule) :=
    intPolyNonIdealPoint.toSubmodule.liftQ l hker
  let z : ℤ ⊗[ℤ] ℤ[X] := (1 : ℤ) ⊗ₜ[ℤ] X
  have hz : z ∈ intPolyNonIdealPoint.toSubmodule := by
    rw [intPolyNonIdealPoint, toSubmodule_ofSurjective, LinearMap.mem_ker]
    ext i
    rw [Pi.zero_apply, nonIdealIntCoeffMap_apply, Algebra.TensorProduct.lid_tmul, one_smul]
    fin_cases i <;> simp [coeff_X]
  have heval : φ (intPolyNonIdealPoint.toSubmodule.mkQ (((1 : ℤ) ⊗ₜ[ℤ] X) * z)) = 1 := by
    change nonIdealIntCoeffMap (((1 : ℤ) ⊗ₜ[ℤ] X) * z) 1 = 1
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, nonIdealIntCoeffMap_apply,
      Algebra.TensorProduct.lid_tmul, one_smul, ← sq]
    simp
  exact heval ▸ apply_mkQ_mul_mem_hilbIdealLocus φ X hz

/-- The ideal-multiplication content locus of `intPolyNonIdealPoint` is nonzero (`≠ ⊥`). -/
theorem hilbIdealLocus_intPolyNonIdealPoint_ne_bot :
    intPolyNonIdealPoint.hilbIdealLocus ≠ ⊥ := by
  rw [hilbIdealLocus_intPolyNonIdealPoint]
  exact top_ne_bot

/-- Non-vacuity witness: there exists a rank-`2` Grassmannian point over `ℤ` in `ℤ ⊗[ℤ] ℤ[X]` whose
ideal-multiplication content locus vanishes. -/
theorem exists_hilbIdealLocus_eq_bot_int :
    ∃ N : G(2, ℤ ⊗[ℤ] ℤ[X]; ℤ), N.hilbIdealLocus = ⊥ :=
  ⟨intPolySqSubOnePoint, hilbIdealLocus_intPolySqSubOnePoint⟩

/-- Non-tautology witness: there exists a rank-`2` Grassmannian point over `ℤ` in `ℤ ⊗[ℤ] ℤ[X]`
whose ideal-multiplication content locus is nonzero. -/
theorem exists_hilbIdealLocus_ne_bot_int :
    ∃ N : G(2, ℤ ⊗[ℤ] ℤ[X]; ℤ), N.hilbIdealLocus ≠ ⊥ :=
  ⟨intPolyNonIdealPoint, hilbIdealLocus_intPolyNonIdealPoint_ne_bot⟩

end IntPolyWitnesses

end Module.Grassmannian

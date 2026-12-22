module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Hom.Ring
public import Mathlib.Analysis.Convex.Between
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.Algebra.Order.Archimedean.Hom
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The Fundamental Theorem of Affine Geometry and Semilinear Coordinate Maps

This module develops bridges between Mathlib's `Collinear` and `Wbtw` predicates and affine line
parameterizations, constructs componentwise semilinear maps induced by ring and ordered-ring
isomorphisms, and proves the Fundamental Theorem of Affine Geometry (FTAG) completely under
standard Lean axioms:

1. **Collinearity and betweenness bridges**: equivalences between `Collinear k ({a, b, c} : Set P)`
   and line parameterization `AffineMap.lineMap`, between `Wbtw R a b c` and `[0, 1]`-parameterized
   `AffineMap.lineMap`, and between `Collinear k {a, b, c}` and the three `Wbtw` disjunctions in a
   strictly linearly ordered field (`Collinear.triple_iff_wbtw`).
2. **Componentwise semilinear maps**: the coordinatewise bijection `RingEquiv.piCongrMap` and
   bundled semilinear equivalence `Affine.compRingEquiv` induced by `σ : R ≃+* S`, together with
   invariance of `AffineMap.lineMap`, `Collinear`, and (for `σ : R ≃+*o S`) `Wbtw`.
3. **Fundamental Theorem of Affine Geometry**:
   * **General dimension `≥ 2` over fields with `|F| > 2`** (`Affine.ftag_collinear`,
     `Affine.ftag_collinear_of_linearIndependent`, `Affine.ftag_collinear_unique`): every
     collinearity-preserving bijection `α : V ≃ V` decomposes uniquely as `v ↦ L v + t` for a
     field automorphism `σ : F ≃+* F`, a `σ`-semilinear equivalence `L`, and a translation `t : V`.
   * **Coordinate spaces `Fin d → F` with `2 ≤ d`** (`Affine.ftag_collinear_fin`): unique
     decomposition (`∃!`) into an affine equivalence `A : (Fin d → F) ≃ᵃ[F] (Fin d → F)` and a
     componentwise field automorphism `σ : F ≃+* F`, i.e., `∀ x, α x = A (fun i ↦ σ (x i))`.
   * **Ordered-field `Wbtw` upgrade** (`Affine.ftag_wbtw`, `Affine.ftag_wbtw_fin`,
     `Affine.ftag_wbtw_archimedean`, `Affine.ftag_wbtw_fin_archimedean`): any `Wbtw`-preserving
     bijection over a strictly linearly ordered field forces `σ : F ≃+*o F` (`OrderRingIso`), and
     over an Archimedean field forces `α` itself to be an `F`-affine equivalence.

## Main declarations

* `Collinear.triple_iff_eq_or_exists_lineMap`, `Collinear.triple_iff_exists_lineMap`,
  `Collinear.triple_iff_exists_smul_add`, `Wbtw.iff_exists_lineMap`, `Wbtw.iff_exists_smul_add`,
  `Collinear.triple_iff_wbtw`.
* `RingEquiv.piCongrMap`, `RingEquiv.piCongrMap_apply`, `RingEquiv.piCongrMap_symm_apply`,
  `RingEquiv.pi_map_collinear_iff`, `RingEquiv.pi_map_collinear_triple_iff`,
  `OrderRingIso.pi_map_wbtw_iff`, `Affine.compRingEquiv`, `Affine.compRingEquiv_apply`,
  `Affine.compRingEquiv_symm_apply`, `Affine.compRingEquiv_map_collinear_iff`,
  `Affine.compRingEquiv_map_wbtw_iff`.
* `Affine.le_rank_two_iff_exists_linearIndependent`, `Affine.semilinearEquiv_map_collinear_iff`,
  `Affine.ftag_collinear`, `Affine.ftag_collinear_of_linearIndependent`,
  `Affine.ftag_collinear_unique`, `Affine.ftag_collinear_fin`, `Affine.ftag_wbtw`,
  `Affine.ftag_wbtw_fin`, `Affine.ftag_wbtw_archimedean`, `Affine.ftag_wbtw_fin_archimedean`.

## References

* Mike Stannett, *Definability from Factorised Symmetry in Ultrapowers*, arXiv:2607.29366 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open AffineSubspace

/-! ### 1. Bridges for `Collinear` and `Wbtw` -/

namespace Collinear

section DivisionRing

variable {k V P : Type*} [DivisionRing k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- Three points `a, b, c` in an affine space over a division ring `k` are collinear if and only
if `a = c` or `b` lies on the `AffineMap.lineMap a c` line. -/
theorem triple_iff_eq_or_exists_lineMap {a b c : P} :
    Collinear k ({a, b, c} : Set P) ↔ a = c ∨ ∃ t : k, b = AffineMap.lineMap a c t := by
  constructor
  · intro h
    by_cases hac : a = c
    · exact Or.inl hac
    · refine Or.inr ?_
      have hb : b ∈ line[k, a, c] :=
        h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hac
      obtain ⟨t, ht⟩ := _root_.mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb
      exact ⟨t, ht.symm⟩
  · rintro (rfl | ⟨t, rfl⟩)
    · have hset : ({a, b, a} : Set P) = ({a, b} : Set P) := by
        ext x
        simp
        tauto
      rw [hset]
      exact collinear_pair k a b
    · have hset : ({a, AffineMap.lineMap a c t, c} : Set P) =
          ({AffineMap.lineMap a c t, a, c} : Set P) := Set.insert_comm _ _ _
      rw [hset]
      exact collinear_insert_of_mem_affineSpan_pair
        (AffineMap.lineMap_mem_affineSpan_pair t a c)

/-- Three points `a, b, c` in an affine space over a division ring `k` are collinear if and only
if two of them coincide or `b = AffineMap.lineMap a c t` for some `t : k`. -/
theorem triple_iff_exists_lineMap {a b c : P} :
    Collinear k ({a, b, c} : Set P) ↔
      a = b ∨ b = c ∨ a = c ∨ ∃ t : k, b = AffineMap.lineMap a c t := by
  rw [triple_iff_eq_or_exists_lineMap]
  constructor
  · rintro (rfl | ⟨t, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨t, rfl⟩))
  · rintro (rfl | rfl | rfl | ⟨t, rfl⟩)
    · exact Or.inr ⟨0, by simp⟩
    · exact Or.inr ⟨1, by simp⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t, rfl⟩

/-- Module specialization of `Collinear.triple_iff_exists_lineMap` expressing `AffineMap.lineMap`
explicitly as `(1 - t) • a + t • c`. -/
theorem triple_iff_exists_smul_add {a b c : V} :
    Collinear k ({a, b, c} : Set V) ↔
      a = b ∨ b = c ∨ a = c ∨ ∃ t : k, b = (1 - t) • a + t • c := by
  simp_rw [triple_iff_exists_lineMap, AffineMap.lineMap_apply_module]

end DivisionRing

section LinearOrderedField

variable {k V P : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- In an affine space over a strictly linearly ordered field, three points `a, b, c` are
collinear if and only if one of them lies weakly between the other two. -/
theorem triple_iff_wbtw {a b c : P} :
    Collinear k ({a, b, c} : Set P) ↔ Wbtw k a b c ∨ Wbtw k b a c ∨ Wbtw k a c b := by
  constructor
  · intro h
    rcases h.wbtw_or_wbtw_or_wbtw with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2.symm)
    · exact Or.inr (Or.inl h3.symm)
  · rintro (h1 | h2 | h3)
    · exact h1.collinear
    · have hset : ({b, a, c} : Set P) = ({a, b, c} : Set P) := Set.insert_comm b a {c}
      simpa [hset] using h2.collinear
    · have hset : ({a, c, b} : Set P) = ({a, b, c} : Set P) := by
        ext x
        simp
        tauto
      simpa [hset] using h3.collinear

end LinearOrderedField

end Collinear

namespace Wbtw

section OrderedRing

variable {R V P : Type*} [Ring R] [PartialOrder R] [AddCommGroup V] [Module R V] [AddTorsor V P]

/-- A point `b` lies weakly between `a` and `c` (`Wbtw R a b c`) if and only if
`b = AffineMap.lineMap a c t` for some `t : R` with `0 ≤ t ≤ 1`. -/
theorem iff_exists_lineMap {a b c : P} :
    Wbtw R a b c ↔ ∃ t : R, 0 ≤ t ∧ t ≤ 1 ∧ b = AffineMap.lineMap a c t := by
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨t, ht0, ht1, rfl⟩
  · rintro ⟨t, ht0, ht1, rfl⟩
    exact ⟨t, ⟨ht0, ht1⟩, rfl⟩

/-- Module specialization of `Wbtw.iff_exists_lineMap` expressing `AffineMap.lineMap` explicitly as
`(1 - t) • a + t • c`. -/
theorem iff_exists_smul_add {a b c : V} :
    Wbtw R a b c ↔ ∃ t : R, 0 ≤ t ∧ t ≤ 1 ∧ b = (1 - t) • a + t • c := by
  simp_rw [iff_exists_lineMap, AffineMap.lineMap_apply_module]

end OrderedRing

end Wbtw

/-! ### 2. Componentwise Semilinear Maps and Incidence Preservation -/

namespace RingEquiv

section Basic

variable {R S : Type*} [Mul R] [Add R] [Mul S] [Add S]

/-- The componentwise bijection `(ι → R) ≃ (ι → S)` induced by a ring isomorphism `σ : R ≃+* S`. -/
def piCongrMap (σ : R ≃+* S) (ι : Type*) : (ι → R) ≃ (ι → S) :=
  Equiv.piCongrRight fun _ ↦ σ.toEquiv

/-- Definitional unfolding of `RingEquiv.piCongrMap`. -/
theorem piCongrMap_def (σ : R ≃+* S) (ι : Type*) :
    σ.piCongrMap ι = Equiv.piCongrRight fun _ ↦ σ.toEquiv := by
  unfold piCongrMap
  rfl

/-- Applying `σ.piCongrMap ι` acts coordinatewise by `σ`. -/
@[simp, grind =]
theorem piCongrMap_apply (σ : R ≃+* S) (ι : Type*) (x : ι → R) :
    σ.piCongrMap ι x = fun i ↦ σ (x i) := by
  rw [piCongrMap_def]
  rfl

/-- Applying `(σ.piCongrMap ι).symm` acts coordinatewise by `σ.symm`. -/
@[simp, grind =]
theorem piCongrMap_symm_apply (σ : R ≃+* S) (ι : Type*) (y : ι → S) :
    (σ.piCongrMap ι).symm y = fun i ↦ σ.symm (y i) := by
  rw [piCongrMap_def]
  rfl

/-- `RingEquiv.piCongrMap` commutes with taking inverses. -/
theorem piCongrMap_symm (σ : R ≃+* S) (ι : Type*) :
    (σ.piCongrMap ι).symm = σ.symm.piCongrMap ι := by
  ext y i
  simp [piCongrMap_apply, piCongrMap_symm_apply]

end Basic

/-- `RingEquiv.piCongrMap` sends the identity ring isomorphism to `Equiv.refl`. -/
@[simp]
theorem piCongrMap_refl (R : Type*) [Mul R] [Add R] (ι : Type*) :
    (RingEquiv.refl R).piCongrMap ι = Equiv.refl (ι → R) := by
  ext x i
  simp [piCongrMap_apply]

/-- `RingEquiv.piCongrMap` respects composition of ring isomorphisms. -/
theorem piCongrMap_trans {R S T : Type*} [Mul R] [Add R] [Mul S] [Add S] [Mul T] [Add T]
    (σ : R ≃+* S) (τ : S ≃+* T) (ι : Type*) :
    (σ.piCongrMap ι).trans (τ.piCongrMap ι) = (σ.trans τ).piCongrMap ι := by
  ext x i
  simp [piCongrMap_apply]

section Ring

variable {ι R S : Type*} [Ring R] [Ring S]

/-- Componentwise application of a ring isomorphism intertwines `AffineMap.lineMap`. -/
theorem pi_map_lineMap (σ : R ≃+* S) (a c : ι → R) (t : R) :
    (fun i ↦ σ (AffineMap.lineMap a c t i)) =
      AffineMap.lineMap (fun i ↦ σ (a i)) (fun i ↦ σ (c i)) (σ t) := by
  ext i
  simp [AffineMap.pi_lineMap_apply, AffineMap.lineMap_apply_ring', map_add, map_mul, map_sub]

end Ring

end RingEquiv

namespace Affine

/-- Any semilinear equivalence over a ring isomorphism between division rings preserves
collinearity of arbitrary subsets. -/
theorem semilinearEquiv_map_collinear_iff {R S V W : Type*} [DivisionRing R] [DivisionRing S]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]
    {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : V ≃ₛₗ[σ] W) (s : Set V) :
    Collinear S (e '' s) ↔ Collinear R s := by
  constructor
  · intro h
    rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
    rcases h with ⟨q₀, w, hw⟩
    refine ⟨e.symm q₀, e.symm w, fun p hp ↦ ?_⟩
    rcases hw (e p) (Set.mem_image_of_mem e hp) with ⟨r, hr⟩
    refine ⟨σ' r, ?_⟩
    have hinv : p = e.symm (e p) := (e.symm_apply_apply p).symm
    rw [hinv, hr, vadd_eq_add, map_add, e.symm.map_smulₛₗ, ← vadd_eq_add]
  · intro h
    rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
    rcases h with ⟨p₀, v, hv⟩
    refine ⟨e p₀, e v, fun q hq ↦ ?_⟩
    rcases hq with ⟨p, hp, rfl⟩
    rcases hv p hp with ⟨r, rfl⟩
    refine ⟨σ r, ?_⟩
    rw [vadd_eq_add, map_add, e.map_smulₛₗ, ← vadd_eq_add]

section CompRingEquiv

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The componentwise `σ`-semilinear equivalence `(ι → R) ≃ₛₗ[(σ : R →+* S)] (ι → S)` induced by
a ring isomorphism `σ : R ≃+* S`. -/
def compRingEquiv (ι : Type*) {R S : Type*} [Semiring R] [Semiring S] (σ : R ≃+* S) :
    (ι → R) ≃ₛₗ[(σ : R →+* S)] (ι → S) where
  toFun x i := σ (x i)
  invFun y i := σ.symm (y i)
  left_inv x := funext fun i ↦ σ.symm_apply_apply (x i)
  right_inv y := funext fun i ↦ σ.apply_symm_apply (y i)
  map_add' x y := funext fun i ↦ map_add σ (x i) (y i)
  map_smul' c x := funext fun i ↦ map_mul σ c (x i)

/-- Applying `Affine.compRingEquiv ι σ` acts coordinatewise by `σ`. -/
@[simp, grind =]
theorem compRingEquiv_apply (ι : Type*) {R S : Type*} [Semiring R] [Semiring S] (σ : R ≃+* S)
    (x : ι → R) : compRingEquiv ι σ x = fun i ↦ σ (x i) := by
  unfold compRingEquiv
  rfl

/-- Applying `(Affine.compRingEquiv ι σ).symm` acts coordinatewise by `σ.symm`. -/
@[simp, grind =]
theorem compRingEquiv_symm_apply (ι : Type*) {R S : Type*} [Semiring R] [Semiring S]
    (σ : R ≃+* S) (y : ι → S) : (compRingEquiv ι σ).symm y = fun i ↦ σ.symm (y i) := by
  unfold compRingEquiv
  rfl

/-- The underlying type equivalence of `Affine.compRingEquiv ι σ` equals `σ.piCongrMap ι`. -/
theorem compRingEquiv_toEquiv (ι : Type*) {R S : Type*} [Semiring R] [Semiring S] (σ : R ≃+* S) :
    (compRingEquiv ι σ).toEquiv = σ.piCongrMap ι := by
  ext x i
  simp [compRingEquiv_apply, RingEquiv.piCongrMap_apply]

/-- `Affine.compRingEquiv ι` sends `RingEquiv.refl R` to `LinearEquiv.refl R (ι → R)`. -/
@[simp]
theorem compRingEquiv_refl (ι R : Type*) [Semiring R] :
    compRingEquiv ι (RingEquiv.refl R) = LinearEquiv.refl R (ι → R) := by
  ext x
  rw [compRingEquiv_apply]
  rfl

/-- `Affine.compRingEquiv ι σ` intertwines `AffineMap.lineMap`. -/
theorem compRingEquiv_lineMap (ι : Type*) {R S : Type*} [Ring R] [Ring S] (σ : R ≃+* S)
    (a c : ι → R) (t : R) :
    compRingEquiv ι σ (AffineMap.lineMap a c t) =
      AffineMap.lineMap (compRingEquiv ι σ a) (compRingEquiv ι σ c) (σ t) := by
  simpa [compRingEquiv_apply] using RingEquiv.pi_map_lineMap σ a c t

/-- `Affine.compRingEquiv ι σ` preserves collinearity of sets over division rings. -/
theorem compRingEquiv_map_collinear_iff (ι : Type*) {R S : Type*} [DivisionRing R] [DivisionRing S]
    (σ : R ≃+* S) (s : Set (ι → R)) :
    Collinear S (compRingEquiv ι σ '' s) ↔ Collinear R s :=
  semilinearEquiv_map_collinear_iff (compRingEquiv ι σ) s

/-- `Affine.compRingEquiv ι σ` preserves collinearity of triples over division rings. -/
theorem compRingEquiv_map_collinear_triple_iff (ι : Type*) {R S : Type*} [DivisionRing R]
    [DivisionRing S] (σ : R ≃+* S) (a b c : ι → R) :
    Collinear S ({compRingEquiv ι σ a, compRingEquiv ι σ b, compRingEquiv ι σ c} :
        Set (ι → S)) ↔
      Collinear R ({a, b, c} : Set (ι → R)) := by
  have himg : compRingEquiv ι σ '' ({a, b, c} : Set (ι → R)) =
      ({compRingEquiv ι σ a, compRingEquiv ι σ b, compRingEquiv ι σ c} : Set (ι → S)) := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [← himg]
  exact compRingEquiv_map_collinear_iff ι σ {a, b, c}

end CompRingEquiv

end Affine

namespace RingEquiv

variable {ι R S : Type*} [DivisionRing R] [DivisionRing S]

/-- Componentwise application of a ring isomorphism between division rings preserves collinearity of
arbitrary sets. -/
theorem pi_map_collinear_iff (σ : R ≃+* S) (s : Set (ι → R)) :
    Collinear S ((fun (x : ι → R) i ↦ σ (x i)) '' s) ↔ Collinear R s := by
  simpa [Affine.compRingEquiv_apply] using Affine.compRingEquiv_map_collinear_iff ι σ s

/-- Componentwise application of a ring isomorphism between division rings preserves collinearity of
triples. -/
theorem pi_map_collinear_triple_iff (σ : R ≃+* S) (a b c : ι → R) :
    Collinear S ({fun i ↦ σ (a i), fun i ↦ σ (b i), fun i ↦ σ (c i)} : Set (ι → S)) ↔
      Collinear R ({a, b, c} : Set (ι → R)) := by
  simpa [Affine.compRingEquiv_apply] using Affine.compRingEquiv_map_collinear_triple_iff ι σ a b c

/-- `RingEquiv.piCongrMap` preserves collinearity of arbitrary sets over division rings. -/
theorem piCongrMap_collinear_iff (σ : R ≃+* S) (s : Set (ι → R)) :
    Collinear S (σ.piCongrMap ι '' s) ↔ Collinear R s := by
  simpa [piCongrMap_apply] using pi_map_collinear_iff σ s

/-- `RingEquiv.piCongrMap` preserves collinearity of triples over division rings. -/
theorem piCongrMap_collinear_triple_iff (σ : R ≃+* S) (a b c : ι → R) :
    Collinear S ({σ.piCongrMap ι a, σ.piCongrMap ι b, σ.piCongrMap ι c} : Set (ι → S)) ↔
      Collinear R ({a, b, c} : Set (ι → R)) := by
  simpa [piCongrMap_apply] using pi_map_collinear_triple_iff σ a b c

end RingEquiv

namespace OrderRingIso

variable {ι R S : Type*} [Ring R] [PartialOrder R] [Ring S] [PartialOrder S]

/-- Componentwise application of an ordered ring isomorphism preserves weak betweenness `Wbtw`. -/
theorem pi_map_wbtw_iff (σ : R ≃+*o S) (a b c : ι → R) :
    Wbtw S (fun i ↦ σ (a i)) (fun i ↦ σ (b i)) (fun i ↦ σ (c i)) ↔ Wbtw R a b c := by
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, hline⟩
    refine ⟨σ.symm t, ⟨?_, ?_⟩, funext fun i ↦ ?_⟩
    · simpa [map_zero] using (map_le_map_iff σ.symm).2 ht0
    · simpa [map_one] using (map_le_map_iff σ.symm).2 ht1
    · have hi := congrFun hline i
      simp only [AffineMap.pi_lineMap_apply, AffineMap.lineMap_apply_ring'] at hi ⊢
      have hsym := congrArg σ.symm hi
      simpa [map_add, map_mul, map_sub] using hsym
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨σ t, ⟨?_, ?_⟩, ?_⟩
    · simpa [map_zero] using (map_le_map_iff σ).2 ht0
    · simpa [map_one] using (map_le_map_iff σ).2 ht1
    · exact (RingEquiv.pi_map_lineMap (σ : R ≃+* S) a c t).symm

/-- `RingEquiv.piCongrMap` of an ordered ring isomorphism preserves `Wbtw`. -/
theorem piCongrMap_wbtw_iff (σ : R ≃+*o S) (a b c : ι → R) :
    Wbtw S ((σ : R ≃+* S).piCongrMap ι a) ((σ : R ≃+* S).piCongrMap ι b)
        ((σ : R ≃+* S).piCongrMap ι c) ↔
      Wbtw R a b c := by
  simpa [RingEquiv.piCongrMap_apply] using pi_map_wbtw_iff σ a b c

end OrderRingIso

namespace Affine

/-- `Affine.compRingEquiv` of an ordered ring isomorphism preserves `Wbtw`. -/
theorem compRingEquiv_map_wbtw_iff (ι : Type*) {R S : Type*} [Ring R] [PartialOrder R] [Ring S]
    [PartialOrder S] (σ : R ≃+*o S) (a b c : ι → R) :
    Wbtw S (compRingEquiv ι (σ : R ≃+* S) a) (compRingEquiv ι (σ : R ≃+* S) b)
        (compRingEquiv ι (σ : R ≃+* S) c) ↔
      Wbtw R a b c := by
  simpa [compRingEquiv_apply] using OrderRingIso.pi_map_wbtw_iff σ a b c

end Affine

/-! ### 3. The Fundamental Theorem of Affine Geometry -/

namespace Affine

section Helpers

private theorem exists_ne_zero_ne_one_of_two_lt_mk {F : Type*} [Field F]
    (hF : 2 < Cardinal.mk F) : ∃ t : F, t ≠ 0 ∧ t ≠ 1 := by
  classical
  by_contra h
  push Not at h
  have hle : Cardinal.mk F ≤ Cardinal.mk (ULift Bool) := by
    refine Cardinal.mk_le_of_injective (f := fun x : F ↦ ULift.up (decide (x = 1))) ?_
    intro x y hxy
    have hxy' : decide (x = 1) = decide (y = 1) := congrArg ULift.down hxy
    by_cases hx1 : x = 1
    · have hy1 : y = 1 := of_decide_eq_true (by simpa [hx1] using hxy'.symm)
      exact hx1.trans hy1.symm
    · have hy1 : y ≠ 1 := fun hy ↦ hx1 (of_decide_eq_true (by simpa [hy] using hxy'))
      have hx0 : x = 0 := by
        by_contra hx0
        exact hx1 (h x hx0)
      have hy0 : y = 0 := by
        by_contra hy0
        exact hy1 (h y hy0)
      exact hx0.trans hy0.symm
  have hbool : Cardinal.mk (ULift Bool) = 2 := by simp
  exact (hle.trans_eq hbool).not_gt hF

private theorem two_lt_mk_of_linearOrderedField {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] : 2 < Cardinal.mk F := by
  have hle : Cardinal.mk (ULift (Fin 3)) ≤ Cardinal.mk F := by
    refine Cardinal.mk_le_of_injective (f := fun i : ULift (Fin 3) ↦ (i.down : F)) ?_
    intro a b hab
    have hfin : a.down = b.down := by
      rcases a with ⟨a⟩
      rcases b with ⟨b⟩
      dsimp only at hab
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by norm_num)
    exact congrArg ULift.up hfin
  have h3 : (2 : Cardinal) < Cardinal.mk (ULift (Fin 3)) := by norm_num
  exact lt_of_lt_of_le h3 hle

private theorem linearIndependent_pair_iff {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {u v : V} :
    LinearIndependent F ![u, v] ↔ ∀ a b : F, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a b hab
    have h0 : ∑ i : Fin 2, ![a, b] i • ![u, v] i = 0 := by
      simpa [Fin.sum_univ_two] using hab
    have hc := h ![a, b] h0
    exact ⟨by simpa using hc 0, by simpa using hc 1⟩
  · intro h c hc
    rw [Fin.sum_univ_two] at hc
    obtain ⟨hc0, hc1⟩ := h (c 0) (c 1) hc
    intro i
    fin_cases i
    · exact hc0
    · exact hc1

private theorem linearIndependent_pair_iff_not_collinear {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] {u v : V} :
    LinearIndependent F ![u, v] ↔ ¬ Collinear F ({0, u, v} : Set V) := by
  rw [linearIndependent_pair_iff]
  constructor
  · intro h hcol
    rw [collinear_iff_of_mem (Set.mem_insert 0 _)] at hcol
    rcases hcol with ⟨w, hw⟩
    obtain ⟨r₁, hr₁⟩ := hw u (by simp)
    obtain ⟨r₂, hr₂⟩ := hw v (by simp)
    simp only [vadd_eq_add, add_zero] at hr₁ hr₂
    by_cases hr1 : r₁ = 0
    · have hu0 : u = 0 := by simpa [hr1] using hr₁
      have : (1 : F) = 0 ∧ (0 : F) = 0 := h 1 0 (by simp [hu0])
      exact one_ne_zero this.1
    · have hcomb : (-(r₂ * r₁⁻¹)) • u + (1 : F) • v = 0 := by
        rw [hr₁, hr₂, smul_smul, one_smul, neg_mul, mul_assoc, inv_mul_cancel₀ hr1, mul_one,
          neg_smul, neg_add_cancel]
      obtain ⟨_, hb⟩ := h (-(r₂ * r₁⁻¹)) 1 hcomb
      exact one_ne_zero hb
  · intro h a b hab
    by_contra hne
    rw [not_and_or] at hne
    rcases hne with ha | hb
    · have hu : u = (-a⁻¹ * b) • v := by
        have h1 : a • u = -(b • v) := eq_neg_of_add_eq_zero_left hab
        have h2 := congrArg (a⁻¹ • ·) h1
        simpa [smul_smul, ha, smul_neg, neg_smul] using h2
      have hcol : Collinear F ({0, u, v} : Set V) := by
        rw [collinear_iff_of_mem (Set.mem_insert 0 _)]
        refine ⟨v, fun p hp ↦ ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨-a⁻¹ * b, by simpa using hu⟩
        · exact ⟨1, by simp⟩
      exact h hcol
    · have hv : v = (-b⁻¹ * a) • u := by
        have h1 : b • v = -(a • u) := eq_neg_of_add_eq_zero_right hab
        have h2 := congrArg (b⁻¹ • ·) h1
        simpa [smul_smul, hb, smul_neg, neg_smul] using h2
      have hcol : Collinear F ({0, u, v} : Set V) := by
        rw [collinear_iff_of_mem (Set.mem_insert 0 _)]
        refine ⟨u, fun p hp ↦ ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨-b⁻¹ * a, by simpa using hv⟩
      exact h hcol

private theorem linearIndependent_pair_symm {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {u v : V} (h : LinearIndependent F ![u, v]) : LinearIndependent F ![v, u] := by
  rw [linearIndependent_pair_iff] at h ⊢
  intro a b hab
  obtain ⟨hb, ha⟩ := h b a (by rwa [add_comm])
  exact ⟨ha, hb⟩

private theorem linearIndependent_ne_left {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {u v : V} (h : LinearIndependent F ![u, v]) : u ≠ 0 := by
  intro hu
  rw [linearIndependent_pair_iff] at h
  exact one_ne_zero (h 1 0 (by simp [hu])).1

private theorem linearIndependent_ne_right {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {u v : V} (h : LinearIndependent F ![u, v]) : v ≠ 0 :=
  linearIndependent_ne_left (linearIndependent_pair_symm h)

private theorem exists_linearIndependent_partner {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {u₀ v₀ : V} (huv : LinearIndependent F ![u₀, v₀]) {x : V} (hx : x ≠ 0) :
    ∃ z : V, LinearIndependent F ![x, z] := by
  by_cases hxu : ∃ c : F, x = c • u₀
  · rcases hxu with ⟨c, rfl⟩
    have hc : c ≠ 0 := fun h ↦ hx (by simp [h])
    refine ⟨v₀, linearIndependent_pair_iff.mpr fun a b hab ↦ ?_⟩
    rw [smul_smul] at hab
    obtain ⟨ha, hb⟩ := linearIndependent_pair_iff.mp huv (a * c) b hab
    exact ⟨(mul_eq_zero.mp ha).resolve_right hc, hb⟩
  · refine ⟨u₀, linearIndependent_pair_iff.mpr fun a b hab ↦ ?_⟩
    by_cases ha : a = 0
    · subst ha
      simp only [zero_smul, zero_add] at hab
      have hb : b = 0 := by
        by_contra hb
        have hu0 : u₀ = 0 := by
          have := congrArg (b⁻¹ • ·) hab
          simpa [smul_smul, hb] using this
        exact linearIndependent_ne_left huv hu0
      exact ⟨rfl, hb⟩
    · exfalso
      apply hxu
      refine ⟨-a⁻¹ * b, ?_⟩
      have h1 : a • x = -(b • u₀) := eq_neg_of_add_eq_zero_left hab
      have h2 := congrArg (a⁻¹ • ·) h1
      simpa [smul_smul, ha, smul_neg, neg_smul] using h2

private theorem f_symm_collinear {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {f : V ≃ V}
    (hf : ∀ a b c : V, Collinear F ({f a, f b, f c} : Set V) ↔ Collinear F ({a, b, c} : Set V))
    (a b c : V) :
    Collinear F ({f.symm a, f.symm b, f.symm c} : Set V) ↔ Collinear F ({a, b, c} : Set V) := by
  have h := hf (f.symm a) (f.symm b) (f.symm c)
  simpa using h.symm

private theorem f_mem_line_iff {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {f : V ≃ V}
    (hf : ∀ a b c : V, Collinear F ({f a, f b, f c} : Set V) ↔ Collinear F ({a, b, c} : Set V))
    {a b : V} (hab : a ≠ b) (z : V) :
    f z ∈ line[F, f a, f b] ↔ z ∈ line[F, a, b] := by
  have hfab : f a ≠ f b := f.injective.ne hab
  constructor
  · intro hz
    have hcol : Collinear F ({f a, f b, f z} : Set V) := by
      have hset : ({f a, f b, f z} : Set V) = ({f z, f a, f b} : Set V) := by
        ext x
        simp
        tauto
      rw [hset]
      exact collinear_insert_of_mem_affineSpan_pair hz
    exact ((hf a b z).mp hcol).mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
  · intro hz
    have hcol : Collinear F ({a, b, z} : Set V) := by
      have hset : ({a, b, z} : Set V) = ({z, a, b} : Set V) := by
        ext x
        simp
        tauto
      rw [hset]
      exact collinear_insert_of_mem_affineSpan_pair hz
    exact ((hf a b z).mpr hcol).mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hfab

private theorem f_smul_mem {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {f : V ≃ V} (hf0 : f 0 = 0)
    (hf : ∀ a b c : V, Collinear F ({f a, f b, f c} : Set V) ↔ Collinear F ({a, b, c} : Set V))
    {v : V} (hv : v ≠ 0) (r : F) :
    ∃ s : F, f (r • v) = s • f v := by
  have hmem : r • v ∈ line[F, 0, v] := by
    simpa [AffineMap.lineMap_apply_module] using AffineMap.lineMap_mem_affineSpan_pair r 0 v
  have hfmem : f (r • v) ∈ line[F, 0, f v] := by
    rw [← hf0]
    exact (f_mem_line_iff hf hv.symm (r • v)).mpr hmem
  obtain ⟨s, hs⟩ := _root_.mem_affineSpan_pair_iff_exists_lineMap_eq.mp hfmem
  refine ⟨s, ?_⟩
  simpa [AffineMap.lineMap_apply_module] using hs.symm

private theorem f_span_pair_mem {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (hF : 2 < Cardinal.mk F) {f : V ≃ V} (hf0 : f 0 = 0)
    (hf : ∀ a b c : V, Collinear F ({f a, f b, f c} : Set V) ↔ Collinear F ({a, b, c} : Set V))
    {u v : V} (huv : LinearIndependent F ![u, v]) (a b : F) :
    ∃ α β : F, f (a • u + b • v) = α • f u + β • f v := by
  have hu0 : u ≠ 0 := linearIndependent_ne_left huv
  have hv0 : v ≠ 0 := linearIndependent_ne_right huv
  by_cases ha : a = 0
  · obtain ⟨β, hβ⟩ := f_smul_mem hf0 hf hv0 b
    refine ⟨0, β, ?_⟩
    simpa [ha] using hβ
  by_cases hb : b = 0
  · obtain ⟨α, hα⟩ := f_smul_mem hf0 hf hu0 a
    refine ⟨α, 0, ?_⟩
    simpa [hb] using hα
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_ne_one_of_two_lt_mk hF
  have ht1' : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  let p : V := (t⁻¹ * a) • u
  let q : V := ((1 - t)⁻¹ * b) • v
  have hpq : p ≠ q := by
    intro hpq
    have hcomb : (t⁻¹ * a) • u + (-((1 - t)⁻¹ * b)) • v = 0 := by
      simp [p, q, hpq, neg_smul]
    obtain ⟨hpa, _⟩ := linearIndependent_pair_iff.mp huv _ _ hcomb
    exact (mul_ne_zero (inv_ne_zero ht0) ha) hpa
  have hw : a • u + b • v ∈ line[F, p, q] := by
    refine _root_.mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨1 - t, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    simp only [p, q, sub_sub_cancel, smul_smul]
    rw [← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
    rw [← mul_assoc, mul_inv_cancel₀ ht1', one_mul]
  have hfw : f (a • u + b • v) ∈ line[F, f p, f q] := (f_mem_line_iff hf hpq _).mpr hw
  obtain ⟨s, hs⟩ := _root_.mem_affineSpan_pair_iff_exists_lineMap_eq.mp hfw
  obtain ⟨cp, hcp⟩ := f_smul_mem hf0 hf hu0 (t⁻¹ * a)
  obtain ⟨cq, hcq⟩ := f_smul_mem hf0 hf hv0 ((1 - t)⁻¹ * b)
  refine ⟨(1 - s) * cp, s * cq, ?_⟩
  rw [← hs, AffineMap.lineMap_apply_module, hcp, hcq, smul_smul, smul_smul]

private theorem f_add_indep_coeff_eq_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {f : V ≃ V} (hf0 : f 0 = 0)
    (hf : ∀ a b c : V, Collinear F ({f a, f b, f c} : Set V) ↔ Collinear F ({a, b, c} : Set V))
    {u v : V} (huv : LinearIndependent F ![u, v]) {α β : F}
    (hsum : f (u + v) = α • f u + β • f v) : α = 1 := by
  by_contra hα
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  let r : F := (1 - α)⁻¹
  let z : V := AffineMap.lineMap (f u) (f (u + v)) r
  have hz_line1 : z ∈ line[F, f u, f (u + v)] :=
    AffineMap.lineMap_mem_affineSpan_pair r (f u) (f (u + v))
  have hz_eq : z = (r * β) • f v := by
    dsimp only [z]
    rw [AffineMap.lineMap_apply_module, hsum, smul_add, smul_smul, smul_smul, ← add_assoc,
      ← add_smul]
    have hcoeff : (1 - r) + r * α = 0 := by
      have hr : r * (1 - α) = 1 := inv_mul_cancel₀ h1α
      linear_combination -hr
    rw [hcoeff, zero_smul, zero_add]
  have hz_line2 : z ∈ line[F, 0, f v] := by
    rw [hz_eq]
    simpa [AffineMap.lineMap_apply_module] using
      AffineMap.lineMap_mem_affineSpan_pair (r * β) (0 : V) (f v)
  have hu_ne : u ≠ u + v := by
    intro h
    have hv0 : v = 0 := by simpa using h.symm
    exact linearIndependent_ne_right huv hv0
  have hv0 : v ≠ 0 := linearIndependent_ne_right huv
  have h1 : f.symm z ∈ line[F, u, u + v] := by
    have hmem : f (f.symm z) ∈ line[F, f u, f (u + v)] := by simpa using hz_line1
    exact (f_mem_line_iff hf hu_ne (f.symm z)).mp hmem
  have h2 : f.symm z ∈ line[F, 0, v] := by
    have hmem : f (f.symm z) ∈ line[F, f 0, f v] := by simpa [hf0] using hz_line2
    exact (f_mem_line_iff hf hv0.symm (f.symm z)).mp hmem
  obtain ⟨s, hs⟩ := _root_.mem_affineSpan_pair_iff_exists_lineMap_eq.mp h1
  obtain ⟨t, ht⟩ := _root_.mem_affineSpan_pair_iff_exists_lineMap_eq.mp h2
  have hs' : u + s • v = f.symm z := by
    calc
      u + s • v = (1 - s) • u + s • (u + v) := by
        rw [smul_add, sub_smul, one_smul]
        abel
      _ = AffineMap.lineMap u (u + v) s := (AffineMap.lineMap_apply_module u (u + v) s).symm
      _ = f.symm z := hs
  have ht' : t • v = f.symm z := by
    simpa [AffineMap.lineMap_apply_module] using ht
  have hcomb : (1 : F) • u + (s - t) • v = 0 := by
    have heq : u + s • v = t • v := hs'.trans ht'.symm
    calc
      (1 : F) • u + (s - t) • v = (u + s • v) - t • v := by
        rw [one_smul, sub_smul]
        abel
      _ = 0 := sub_eq_zero.mpr heq
  exact one_ne_zero (linearIndependent_pair_iff.mp huv 1 (s - t) hcomb).1

private theorem f_add_of_linearIndependent {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (hF : 2 < Cardinal.mk F) {f : V ≃ V} (hf0 : f 0 = 0)
    (hf : ∀ a b c : V, Collinear F ({f a, f b, f c} : Set V) ↔ Collinear F ({a, b, c} : Set V))
    {u v : V} (huv : LinearIndependent F ![u, v]) :
    f (u + v) = f u + f v := by
  obtain ⟨α, β, hsum⟩ := f_span_pair_mem hF hf0 hf huv 1 1
  simp only [one_smul] at hsum
  have hα : α = 1 := f_add_indep_coeff_eq_one hf0 hf huv hsum
  have hsum' : f (v + u) = β • f v + α • f u := by rw [add_comm v u, hsum, add_comm]
  have hβ : β = 1 := f_add_indep_coeff_eq_one hf0 hf (linearIndependent_pair_symm huv) hsum'
  rw [hsum, hα, hβ, one_smul, one_smul]

private theorem f_neg_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (hF : 2 < Cardinal.mk F) {f : V ≃ V} (hf0 : f 0 = 0)
    (hf : ∀ a b c : V, Collinear F ({f a, f b, f c} : Set V) ↔ Collinear F ({a, b, c} : Set V))
    {u₀ v₀ : V} (huv : LinearIndependent F ![u₀, v₀]) (x : V) :
    f (-x) = -f x := by
  by_cases hx : x = 0
  · subst hx
    simp [hf0]
  obtain ⟨z, hxz⟩ := exists_linearIndependent_partner huv hx
  have h1 : LinearIndependent F ![-x, x + z] := by
    rw [linearIndependent_pair_iff]
    intro a b hab
    have hab' : (-a + b) • x + b • z = 0 := by
      calc
        (-a + b) • x + b • z = a • (-x) + b • (x + z) := by
          rw [smul_neg, smul_add, add_smul, neg_smul]
          abel
        _ = 0 := hab
    obtain ⟨hab0, hb0⟩ := linearIndependent_pair_iff.mp hxz (-a + b) b hab'
    have ha0 : a = 0 := by
      rw [hb0, add_zero, neg_eq_zero] at hab0
      exact hab0
    exact ⟨ha0, hb0⟩
  have hfz : f z = f (-x) + (f x + f z) := by
    calc
      f z = f (-x + (x + z)) := by simp
      _ = f (-x) + f (x + z) := f_add_of_linearIndependent hF hf0 hf h1
      _ = f (-x) + (f x + f z) := by rw [f_add_of_linearIndependent hF hf0 hf hxz]
  have hsum : f (-x) + f x = 0 := by
    have hfz' : (f (-x) + f x) + f z = 0 + f z := by
      calc
        (f (-x) + f x) + f z = f (-x) + (f x + f z) := add_assoc _ _ _
        _ = f z := hfz.symm
        _ = 0 + f z := (zero_add _).symm
    exact add_right_cancel hfz'
  exact eq_neg_of_add_eq_zero_left hsum

private theorem f_map_add {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (hF : 2 < Cardinal.mk F) {f : V ≃ V} (hf0 : f 0 = 0)
    (hf : ∀ a b c : V, Collinear F ({f a, f b, f c} : Set V) ↔ Collinear F ({a, b, c} : Set V))
    {u₀ v₀ : V} (huv : LinearIndependent F ![u₀, v₀]) (x y : V) :
    f (x + y) = f x + f y := by
  by_cases hx : x = 0
  · simp [hx, hf0]
  by_cases hy : y = 0
  · simp [hy, hf0]
  by_cases hxy : LinearIndependent F ![x, y]
  · exact f_add_of_linearIndependent hF hf0 hf hxy
  have hdep : ∃ c : F, y = c • x := by
    rw [linearIndependent_pair_iff] at hxy
    push Not at hxy
    obtain ⟨a, b, hab, hne⟩ := hxy
    have hb : b ≠ 0 := by
      intro hb0
      subst hb0
      simp only [zero_smul, add_zero] at hab
      by_cases ha0 : a = 0
      · simp [ha0] at hne
      · have hx0 : x = 0 := by
          have := congrArg (a⁻¹ • ·) hab
          simpa [smul_smul, ha0] using this
        exact hx hx0
    refine ⟨-b⁻¹ * a, ?_⟩
    have h1 : b • y = -(a • x) := eq_neg_of_add_eq_zero_right hab
    have h2 := congrArg (b⁻¹ • ·) h1
    simpa [smul_smul, hb, smul_neg, neg_smul] using h2
  rcases hdep with ⟨c, rfl⟩
  by_cases hc : c = 0
  · simp [hc, hf0]
  by_cases hc1 : 1 + c = 0
  · have hc_neg : c = -1 := eq_neg_of_add_eq_zero_right hc1
    subst hc_neg
    simp only [neg_smul, one_smul, add_neg_cancel, hf0]
    rw [f_neg_eq hF hf0 hf huv x, add_neg_cancel]
  obtain ⟨z, hxz⟩ := exists_linearIndependent_partner huv hx
  have hyz : LinearIndependent F ![c • x, z] := by
    rw [linearIndependent_pair_iff]
    intro a b hab
    rw [smul_smul] at hab
    obtain ⟨ha, hb⟩ := linearIndependent_pair_iff.mp hxz (a * c) b hab
    exact ⟨(mul_eq_zero.mp ha).resolve_right hc, hb⟩
  have hxyz : LinearIndependent F ![x, c • x + z] := by
    rw [linearIndependent_pair_iff]
    intro a b hab
    have hab' : (a + b * c) • x + b • z = 0 := by
      calc
        (a + b * c) • x + b • z = a • x + b • (c • x + z) := by
          rw [smul_add, smul_smul, add_smul]
          abel
        _ = 0 := hab
    obtain ⟨ha, hb⟩ := linearIndependent_pair_iff.mp hxz (a + b * c) b hab'
    rw [hb, zero_mul, add_zero] at ha
    exact ⟨ha, hb⟩
  have hxpyz : LinearIndependent F ![x + c • x, z] := by
    rw [linearIndependent_pair_iff]
    intro a b hab
    have h1 : x + c • x = (1 + c) • x := by rw [add_smul, one_smul]
    rw [h1, smul_smul] at hab
    obtain ⟨ha, hb⟩ := linearIndependent_pair_iff.mp hxz (a * (1 + c)) b hab
    exact ⟨(mul_eq_zero.mp ha).resolve_right hc1, hb⟩
  have hcancel : f (x + c • x) + f z = (f x + f (c • x)) + f z := by
    calc
      f (x + c • x) + f z = f ((x + c • x) + z) :=
        (f_add_of_linearIndependent hF hf0 hf hxpyz).symm
      _ = f (x + (c • x + z)) := by rw [add_assoc]
      _ = f x + f (c • x + z) := f_add_of_linearIndependent hF hf0 hf hxyz
      _ = f x + (f (c • x) + f z) := by rw [f_add_of_linearIndependent hF hf0 hf hyz]
      _ = (f x + f (c • x)) + f z := (add_assoc _ _ _).symm
  exact add_right_cancel hcancel

end Helpers

/-- Equivalence between `2 ≤ Module.rank F V` and existence of two linearly independent vectors
in `V`. -/
theorem le_rank_two_iff_exists_linearIndependent {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] :
    2 ≤ Module.rank F V ↔ ∃ u v : V, LinearIndependent F ![u, v] := by
  have h2 : ((2 : ℕ) : Cardinal) ≤ Module.rank F V ↔
      ∃ w : Fin 2 → V, LinearIndependent F w := Module.le_rank_iff
  simpa only [Nat.cast_ofNat] using h2.trans ⟨fun ⟨w, hw⟩ ↦ by
    refine ⟨w 0, w 1, ?_⟩
    have hweq : ![w 0, w 1] = w := by
      ext i
      fin_cases i <;> rfl
    rwa [hweq], fun ⟨u, v, huv⟩ ↦ ⟨![u, v], huv⟩⟩

section FTAG

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- **Fundamental Theorem of Affine Geometry** (from an explicit linearly independent pair): any
collinearity-preserving bijection `α : V ≃ V` on a vector space `V` over a field `F` with
`2 < Cardinal.mk F` containing two linearly independent vectors decomposes as `v ↦ L v + t` for
a field automorphism `σ : F ≃+* F`, a `σ`-semilinear equivalence `L`, and `t : V`. -/
theorem ftag_collinear_of_linearIndependent {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (hF : 2 < Cardinal.mk F) {u₀ v₀ : V} (huv : LinearIndependent F ![u₀, v₀])
    (α : V ≃ V)
    (hα : ∀ a b c : V, Collinear F ({α a, α b, α c} : Set V) ↔ Collinear F ({a, b, c} : Set V)) :
    ∃ (σ : F ≃+* F) (L : V ≃ₛₗ[(σ : F →+* F)] V) (t : V), ∀ v : V, α v = L v + t := by
  classical
  let f : V ≃ V := α.trans (Equiv.addRight (-α 0))
  have hf_apply (v : V) : f v = α v - α 0 := by simp [f, sub_eq_add_neg]
  have hf0 : f 0 = 0 := by simp [hf_apply]
  have hf : ∀ a b c : V,
      Collinear F ({f a, f b, f c} : Set V) ↔ Collinear F ({a, b, c} : Set V) := by
    intro a b c
    have htr : ({f a, f b, f c} : Set V) =
        ((AffineEquiv.vaddConst F (-α 0) : V ≃ᵃ[F] V) '' {α a, α b, α c}) := by
      simp [f, vadd_eq_add]
    rw [htr]
    have hcol : Collinear F ((AffineEquiv.vaddConst F (-α 0) : V ≃ᵃ[F] V) '' {α a, α b, α c}) ↔
        Collinear F ({α a, α b, α c} : Set V) := by
      constructor
      · intro h
        rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
        rcases h with ⟨p₀, v, hv⟩
        refine ⟨p₀ + α 0, v, fun q hq ↦ ?_⟩
        obtain ⟨r, hr⟩ := hv (q + -α 0) (Set.mem_image_of_mem _ hq)
        refine ⟨r, ?_⟩
        simp only [vadd_eq_add] at hr ⊢
        rw [← add_assoc, ← hr]
        abel
      · intro h
        rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
        rcases h with ⟨p₀, v, hv⟩
        refine ⟨p₀ - α 0, v, fun q hq ↦ ?_⟩
        rcases hq with ⟨p, hp, rfl⟩
        obtain ⟨r, rfl⟩ := hv p hp
        refine ⟨r, ?_⟩
        simp only [AffineEquiv.vaddConst_apply, vadd_eq_add]
        abel
    exact hcol.trans (hα a b c)
  have hfadd : ∀ x y : V, f (x + y) = f x + f y := f_map_add hF hf0 hf huv
  have hu0 : u₀ ≠ 0 := linearIndependent_ne_left huv
  have hfu0 : f u₀ ≠ 0 := by
    intro h
    exact hu0 (f.injective (h.trans hf0.symm))
  have hσ_ex (c : F) : ∃ s : F, f (c • u₀) = s • f u₀ := f_smul_mem hf0 hf hu0 c
  let σFun : F → F := fun c ↦ (hσ_ex c).choose
  have hσ_spec (c : F) : f (c • u₀) = σFun c • f u₀ := (hσ_ex c).choose_spec
  have hτ_ex (s : F) : ∃ r : F, f.symm (s • f u₀) = r • u₀ := by
    have hf' := f_symm_collinear hf
    have hf0' : f.symm 0 = 0 := f.symm_apply_eq.mpr hf0.symm
    simpa using f_smul_mem hf0' hf' hfu0 s
  let τFun : F → F := fun s ↦ (hτ_ex s).choose
  have hτ_spec (s : F) : f.symm (s • f u₀) = τFun s • u₀ := (hτ_ex s).choose_spec
  have hσ_smul (c : F) (v : V) : f (c • v) = σFun c • f v := by
    by_cases hv : v = 0
    · simp [hv, hf0]
    obtain ⟨s, hs⟩ := f_smul_mem hf0 hf hv c
    suffices hseq : s = σFun c by simpa [hseq] using hs
    have hsmul_indep : ∀ w : V, LinearIndependent F ![u₀, w] →
        ∀ t : F, f (c • w) = t • f w → t = σFun c := by
      intro w huw t ht
      have hfw : LinearIndependent F ![f u₀, f w] := by
        rw [linearIndependent_pair_iff_not_collinear] at huw ⊢
        simpa [hf0] using (hf 0 u₀ w).not.mpr huw
      have huw0 : u₀ + w ≠ 0 := by
        intro hsum
        have := linearIndependent_pair_iff.mp huw 1 1 (by simpa using hsum)
        exact one_ne_zero this.1
      obtain ⟨r, hr⟩ := f_smul_mem hf0 hf huw0 c
      have hcomb : (r - σFun c) • f u₀ + (r - t) • f w = 0 := by
        have hlhs : f (c • (u₀ + w)) = r • f u₀ + r • f w := by
          rw [hr, hfadd, smul_add]
        have hrhs : f (c • (u₀ + w)) = σFun c • f u₀ + t • f w := by
          rw [smul_add, hfadd, hσ_spec, ht]
        have heq := hlhs.symm.trans hrhs
        calc
          (r - σFun c) • f u₀ + (r - t) • f w =
              (r • f u₀ + r • f w) - (σFun c • f u₀ + t • f w) := by
            rw [sub_smul, sub_smul]
            abel
          _ = 0 := sub_eq_zero.mpr heq
      obtain ⟨h1, h2⟩ := linearIndependent_pair_iff.mp hfw (r - σFun c) (r - t) hcomb
      have hr1 : r = σFun c := sub_eq_zero.mp h1
      have hr2 : r = t := sub_eq_zero.mp h2
      exact hr2.symm.trans hr1
    by_cases huv_indep : LinearIndependent F ![u₀, v]
    · exact hsmul_indep v huv_indep s hs
    · obtain ⟨z, huz⟩ := exists_linearIndependent_partner huv hu0
      have hvz : LinearIndependent F ![v, z] := by
        have hdep : ∃ a : F, v = a • u₀ := by
          rw [linearIndependent_pair_iff] at huv_indep
          push Not at huv_indep
          obtain ⟨a, b, hab, hne⟩ := huv_indep
          have hb : b ≠ 0 := by
            intro hb0
            subst hb0
            simp only [zero_smul, add_zero] at hab
            by_cases ha0 : a = 0
            · simp [ha0] at hne
            · have : u₀ = 0 := by
                have := congrArg (a⁻¹ • ·) hab
                simpa [smul_smul, ha0] using this
              exact hu0 this
          refine ⟨-b⁻¹ * a, ?_⟩
          have h1 : b • v = -(a • u₀) := eq_neg_of_add_eq_zero_right hab
          have h2 := congrArg (b⁻¹ • ·) h1
          simpa [smul_smul, hb, smul_neg, neg_smul] using h2
        rcases hdep with ⟨a, rfl⟩
        have ha : a ≠ 0 := fun ha0 ↦ hv (by simp [ha0])
        rw [linearIndependent_pair_iff]
        intro p q hpq
        rw [smul_smul] at hpq
        obtain ⟨hp, hq⟩ := linearIndependent_pair_iff.mp huz (p * a) q hpq
        exact ⟨(mul_eq_zero.mp hp).resolve_right ha, hq⟩
      have hfz : f (c • z) = σFun c • f z := by
        obtain ⟨tz, htz⟩ := f_smul_mem hf0 hf (linearIndependent_ne_right huz) c
        rw [htz, hsmul_indep z huz tz htz]
      have hfvz : LinearIndependent F ![f v, f z] := by
        rw [linearIndependent_pair_iff_not_collinear] at hvz ⊢
        simpa [hf0] using (hf 0 v z).not.mpr hvz
      have hvz0 : v + z ≠ 0 := by
        intro hsum
        have := linearIndependent_pair_iff.mp hvz 1 1 (by simpa using hsum)
        exact one_ne_zero this.1
      obtain ⟨r, hr⟩ := f_smul_mem hf0 hf hvz0 c
      have hcomb : (r - s) • f v + (r - σFun c) • f z = 0 := by
        have hlhs : f (c • (v + z)) = r • f v + r • f z := by
          rw [hr, hfadd, smul_add]
        have hrhs : f (c • (v + z)) = s • f v + σFun c • f z := by
          rw [smul_add, hfadd, hs, hfz]
        have heq := hlhs.symm.trans hrhs
        calc
          (r - s) • f v + (r - σFun c) • f z =
              (r • f v + r • f z) - (s • f v + σFun c • f z) := by
            rw [sub_smul, sub_smul]
            abel
          _ = 0 := sub_eq_zero.mpr heq
      obtain ⟨h1, h2⟩ := linearIndependent_pair_iff.mp hfvz (r - s) (r - σFun c) hcomb
      exact (sub_eq_zero.mp h1).symm.trans (sub_eq_zero.mp h2)
  have hσ_add (a b : F) : σFun (a + b) = σFun a + σFun b := by
    have h1 : σFun (a + b) • f u₀ = (σFun a + σFun b) • f u₀ := by
      rw [← hσ_spec (a + b), add_smul, hfadd, hσ_spec a, hσ_spec b, add_smul]
    exact smul_left_injective F hfu0 h1
  have hσ_mul (a b : F) : σFun (a * b) = σFun a * σFun b := by
    have h1 : σFun (a * b) • f u₀ = (σFun a * σFun b) • f u₀ := by
      rw [← hσ_spec (a * b), mul_smul, hσ_smul a (b • u₀), hσ_spec b, smul_smul]
    exact smul_left_injective F hfu0 h1
  have hleft (r : F) : τFun (σFun r) = r := by
    have h1 : τFun (σFun r) • u₀ = r • u₀ := by
      rw [← hτ_spec (σFun r), ← hσ_spec r, f.symm_apply_apply]
    exact smul_left_injective F hu0 h1
  have hright (s : F) : σFun (τFun s) = s := by
    have h1 : σFun (τFun s) • f u₀ = s • f u₀ := by
      rw [← hσ_spec (τFun s), ← hτ_spec s, f.apply_symm_apply]
    exact smul_left_injective F hfu0 h1
  let σ : F ≃+* F :=
    { toFun := σFun
      invFun := τFun
      left_inv := hleft
      right_inv := hright
      map_mul' := hσ_mul
      map_add' := hσ_add }
  let L : V ≃ₛₗ[(σ : F →+* F)] V :=
    { toFun := f
      invFun := f.symm
      left_inv := f.left_inv
      right_inv := f.right_inv
      map_add' := hfadd
      map_smul' := hσ_smul }
  refine ⟨σ, L, α 0, fun v ↦ ?_⟩
  change α v = f v + α 0
  rw [hf_apply, sub_add_cancel]

/-- **Fundamental Theorem of Affine Geometry**: any collinearity-preserving bijection `α : V ≃ V`
on a vector space `V` of rank at least `2` over a field `F` with `2 < Cardinal.mk F` decomposes
as `v ↦ L v + t` for a field automorphism `σ : F ≃+* F`, a `σ`-semilinear equivalence `L`, and a
translation `t : V`. -/
theorem ftag_collinear {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (hF : 2 < Cardinal.mk F) (hV : 2 ≤ Module.rank F V) (α : V ≃ V)
    (hα : ∀ a b c : V, Collinear F ({α a, α b, α c} : Set V) ↔ Collinear F ({a, b, c} : Set V)) :
    ∃ (σ : F ≃+* F) (L : V ≃ₛₗ[(σ : F →+* F)] V) (t : V), ∀ v : V, α v = L v + t := by
  obtain ⟨u, v, huv⟩ := le_rank_two_iff_exists_linearIndependent.mp hV
  exact ftag_collinear_of_linearIndependent hF huv α hα

/-- Uniqueness of the semilinear decomposition `α v = L v + t` on any nontrivial vector space
`V` over a division ring `F` (`1 ≤ Module.rank F V` or `Nontrivial V`). -/
theorem ftag_collinear_unique {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [Nontrivial V] (α : V → V)
    {σ₁ σ₂ : F ≃+* F}
    {σ₁' σ₂' : F →+* F} [RingHomInvPair (σ₁ : F →+* F) σ₁'] [RingHomInvPair σ₁' (σ₁ : F →+* F)]
    [RingHomInvPair (σ₂ : F →+* F) σ₂'] [RingHomInvPair σ₂' (σ₂ : F →+* F)]
    {L₁ : V ≃ₛₗ[(σ₁ : F →+* F)] V} {L₂ : V ≃ₛₗ[(σ₂ : F →+* F)] V} {t₁ t₂ : V}
    (h₁ : ∀ v : V, α v = L₁ v + t₁) (h₂ : ∀ v : V, α v = L₂ v + t₂) :
    σ₁ = σ₂ ∧ (L₁ : V → V) = L₂ ∧ t₁ = t₂ := by
  have ht : t₁ = t₂ := by
    have h01 := h₁ 0
    have h02 := h₂ 0
    simp only [map_zero, zero_add] at h01 h02
    exact h01.symm.trans h02
  subst ht
  have hL : ∀ v : V, L₁ v = L₂ v := fun v ↦ by
    have hv := (h₁ v).symm.trans (h₂ v)
    exact add_right_cancel hv
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hLv₀ : L₁ v₀ ≠ 0 := fun h ↦ hv₀ (L₁.injective (h.trans (map_zero L₁).symm))
  have hσ : σ₁ = σ₂ := by
    ext c
    have hsmul : σ₁ c • L₁ v₀ = σ₂ c • L₁ v₀ := by
      calc
        σ₁ c • L₁ v₀ = L₁ (c • v₀) := (L₁.map_smulₛₗ c v₀).symm
        _ = L₂ (c • v₀) := hL (c • v₀)
        _ = σ₂ c • L₂ v₀ := L₂.map_smulₛₗ c v₀
        _ = σ₂ c • L₁ v₀ := by rw [hL v₀]
    exact smul_left_injective F hLv₀ hsmul
  exact ⟨hσ, funext hL, rfl⟩

/-- **Fundamental Theorem of Affine Geometry in Coordinate Form**: for `2 ≤ d` and a field `F`
with `2 < Cardinal.mk F`, every collinearity-preserving bijection `α : (Fin d → F) ≃ (Fin d → F)`
decomposes uniquely (`∃!`) into an affine equivalence `A : (Fin d → F) ≃ᵃ[F] (Fin d → F)` and a
field automorphism `σ : F ≃+* F` via `α x = A (fun i ↦ σ (x i))`. -/
theorem ftag_collinear_fin {F : Type*} [Field F] (hF : 2 < Cardinal.mk F) {d : ℕ} (hd : 2 ≤ d)
    (α : (Fin d → F) ≃ (Fin d → F))
    (hα : ∀ a b c : Fin d → F,
      Collinear F ({α a, α b, α c} : Set (Fin d → F)) ↔
        Collinear F ({a, b, c} : Set (Fin d → F))) :
    ∃! p : ((Fin d → F) ≃ᵃ[F] (Fin d → F)) × (F ≃+* F),
      ∀ x : Fin d → F, α x = p.1 (fun i ↦ p.2 (x i)) := by
  have hrank : 2 ≤ Module.rank F (Fin d → F) := by
    rw [_root_.rank_fin_fun]
    exact Nat.ofNat_le_cast.mpr hd
  obtain ⟨σ, L, t, hL⟩ := ftag_collinear hF hrank α hα
  let L₀ : (Fin d → F) ≃ₗ[F] (Fin d → F) :=
    { toFun := fun x ↦ L (fun i ↦ σ.symm (x i))
      invFun := fun y i ↦ σ (L.symm y i)
      left_inv := fun x ↦ funext fun i ↦ by
        simp only [LinearEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]
      right_inv := fun y ↦ by
        have hcomp : (fun i ↦ σ.symm (σ (L.symm y i))) = L.symm y :=
          funext fun i ↦ σ.symm_apply_apply (L.symm y i)
        simp only [hcomp, LinearEquiv.apply_symm_apply]
      map_add' := fun x y ↦ by
        have hsum : (fun i ↦ σ.symm ((x + y) i)) =
            (fun i ↦ σ.symm (x i)) + (fun i ↦ σ.symm (y i)) :=
          funext fun i ↦ map_add σ.symm (x i) (y i)
        rw [hsum, map_add]
      map_smul' := fun c x ↦ by
        have hsmul : (fun i ↦ σ.symm ((c • x) i)) = σ.symm c • (fun i ↦ σ.symm (x i)) :=
          funext fun i ↦ map_mul σ.symm c (x i)
        simp only [hsmul, L.map_smulₛₗ, RingHom.coe_coe, σ.apply_symm_apply, RingHom.id_apply] }
  have hL₀ (y : Fin d → F) : L₀ y = L (fun i ↦ σ.symm (y i)) := rfl
  let A : (Fin d → F) ≃ᵃ[F] (Fin d → F) :=
    AffineEquiv.mk' (L₀.toEquiv.trans (Equiv.addRight t)) L₀ 0 fun p ↦ by
      simp [L₀, vadd_eq_add]
      rfl
  refine ⟨(A, σ), fun x ↦ ?_, ?_⟩
  · have hcomp : (fun i ↦ σ.symm (σ (x i))) = x := funext fun i ↦ σ.symm_apply_apply (x i)
    simp only [A, AffineEquiv.coe_mk', Equiv.trans_apply, LinearEquiv.coe_toEquiv,
      Equiv.coe_addRight, hL₀]
    rw [hcomp, hL x]
  · rintro ⟨A', σ'⟩ hA'
    have hEq : ∀ x : Fin d → F, A' (fun i ↦ σ' (x i)) = A (fun i ↦ σ (x i)) := fun x ↦ by
      rw [← hA' x]
      have hcomp : (fun i ↦ σ.symm (σ (x i))) = x := funext fun i ↦ σ.symm_apply_apply (x i)
      simp only [A, AffineEquiv.coe_mk', Equiv.trans_apply, LinearEquiv.coe_toEquiv,
        Equiv.coe_addRight, hL₀]
      rw [hcomp, hL x]
    let B : (Fin d → F) ≃ᵃ[F] (Fin d → F) := A'.trans A.symm
    have hB : ∀ x : Fin d → F, B (fun i ↦ σ' (x i)) = fun i ↦ σ (x i) := fun x ↦ by
      simp only [B, AffineEquiv.trans_apply]
      exact A.symm_apply_eq.mpr (hEq x)
    have hB0 : B 0 = 0 := by
      have hz := hB 0
      simp only [Pi.zero_apply, map_zero] at hz
      exact hz
    have hBlin : ∀ x : Fin d → F, B.linear (fun i ↦ σ' (x i)) = fun i ↦ σ (x i) := fun x ↦ by
      have h1 := B.map_vadd 0 (fun i ↦ σ' (x i))
      simp only [vadd_eq_add, add_zero, hB0] at h1
      rw [← h1, hB x]
    have hBsingle (i : Fin d) : B.linear (Pi.single (M := fun _ ↦ F) i 1) =
        Pi.single (M := fun _ ↦ F) i 1 := by
      have h1 := hBlin (Pi.single i 1)
      have hσ' : (fun j ↦ σ' (Pi.single (M := fun _ ↦ F) i 1 j)) =
          Pi.single (M := fun _ ↦ F) i 1 := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji]
      have hσ : (fun j ↦ σ (Pi.single (M := fun _ ↦ F) i 1 j)) =
          Pi.single (M := fun _ ↦ F) i 1 := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji]
      rwa [hσ', hσ] at h1
    have hBid : ∀ y : Fin d → F, B y = y := fun y ↦ by
      have h1 : B y = B.linear y := by
        have hv := B.map_vadd 0 y
        simpa [vadd_eq_add, add_zero, hB0] using hv
      rw [h1]
      have hsingle : ∀ i : Fin d,
          (fun j ↦ if i = j then (1 : F) else 0) = Pi.single (M := fun _ ↦ F) i 1 := by
        intro i
        ext j
        simp [Pi.single_apply, eq_comm]
      have hy : y = ∑ i : Fin d, y i • Pi.single (M := fun _ ↦ F) i 1 := by
        simpa [hsingle] using pi_eq_sum_univ y
      conv_lhs => rw [hy]
      simp only [map_sum, map_smul, hBsingle]
      exact hy.symm
    have hAeq : A' = A := AffineEquiv.ext fun y ↦ by
      have := hBid y
      simp only [B, AffineEquiv.trans_apply] at this
      exact A.symm_apply_eq.mp this
    subst hAeq
    have hσeq : σ' = σ := by
      ext c
      have h1 : (fun i : Fin d ↦ σ' c) = (fun i : Fin d ↦ σ c) := by
        have hc := hB (fun _ ↦ c)
        rwa [hBid] at hc
      exact congrFun h1 ⟨0, by omega⟩
    exact Prod.ext rfl hσeq

private theorem ringEquiv_orderRingIso_of_wbtw {F V : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [AddCommGroup V] [Module F V]
    {σ : F ≃+* F} {σ' : F →+* F} [RingHomInvPair (σ : F →+* F) σ']
    [RingHomInvPair σ' (σ : F →+* F)] (L : V ≃ₛₗ[(σ : F →+* F)] V) {v₀ : V} (hv₀ : v₀ ≠ 0)
    (hL_wbtw : ∀ a b c : V, Wbtw F (L a) (L b) (L c) ↔ Wbtw F a b c) :
    ∃ σ₀ : F ≃+*o F, (σ₀ : F ≃+* F) = σ := by
  have hLv₀ : L v₀ ≠ 0 := fun h ↦ hv₀ (L.injective (h.trans (map_zero L).symm))
  have hunit : ∀ r : F, 0 ≤ r → r ≤ 1 → 0 ≤ σ r ∧ σ r ≤ 1 := by
    intro r hr0 hr1
    have hw : Wbtw F (0 : V) (r • v₀) v₀ := by
      refine ⟨r, ⟨hr0, hr1⟩, ?_⟩
      simp [AffineMap.lineMap_apply_module]
    have hw' : Wbtw F (0 : V) (σ r • L v₀) (L v₀) := by
      have h := (hL_wbtw 0 (r • v₀) v₀).mpr hw
      simpa [map_zero, L.map_smulₛₗ] using h
    rcases hw' with ⟨s, ⟨hs0, hs1⟩, hs_eq⟩
    have hseq : s = σ r := by
      have hline : s • L v₀ = σ r • L v₀ := by
        simpa [AffineMap.lineMap_apply_module] using hs_eq
      exact smul_left_injective F hLv₀ hline
    exact ⟨hseq ▸ hs0, hseq ▸ hs1⟩
  have hnonneg : ∀ x : F, 0 ≤ x → 0 ≤ σ x := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hxpos
    · simp
    have h1x : 0 < 1 + x := by positivity
    have hinv0 : 0 ≤ (1 + x)⁻¹ := inv_nonneg.mpr h1x.le
    have hinv1 : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    obtain ⟨hs0, hs1⟩ := hunit (1 + x)⁻¹ hinv0 hinv1
    have hσ_inv : σ (1 + x)⁻¹ = (1 + σ x)⁻¹ := by
      have h1 : σ (1 + x) = 1 + σ x := by simp [map_add, map_one]
      rw [map_inv₀, h1]
    rw [hσ_inv] at hs0 hs1
    have hne : 1 + σ x ≠ 0 := by
      have h1x_ne : (1 + x) ≠ 0 := h1x.ne'
      have : σ (1 + x) ≠ 0 := fun h ↦ h1x_ne (σ.injective (h.trans (map_zero σ).symm))
      simpa [map_add, map_one] using this
    have hpos_inv : 0 < (1 + σ x)⁻¹ := lt_of_le_of_ne hs0 (Ne.symm (inv_ne_zero hne))
    have hpos_denom : 0 < 1 + σ x := inv_pos.mp hpos_inv
    have hle1 : 1 ≤ 1 + σ x := (inv_le_one₀ hpos_denom).mp hs1
    linarith
  have hmono : Monotone σ := fun a b hab ↦ by
    have hsub := hnonneg (b - a) (sub_nonneg.mpr hab)
    rw [map_sub] at hsub
    exact sub_nonneg.mp hsub
  have hstrict : StrictMono σ := hmono.strictMono_of_injective σ.injective
  exact ⟨{ σ with map_le_map_iff' := fun {_ _} ↦ hstrict.le_iff_le }, rfl⟩

/-- **Fundamental Theorem of Affine Geometry for Betweenness** (`Wbtw`): over a strictly linearly
ordered field `F`, any `Wbtw`-preserving bijection `α : V ≃ V` on a vector space `V` of rank at
least `2` decomposes as `v ↦ L v + t` for an ordered-field automorphism `σ : F ≃+*o F`, a
`σ`-semilinear equivalence `L`, and a translation `t : V`. -/
theorem ftag_wbtw {F V : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [AddCommGroup V] [Module F V] (hV : 2 ≤ Module.rank F V) (α : V ≃ V)
    (hα : ∀ a b c : V, Wbtw F (α a) (α b) (α c) ↔ Wbtw F a b c) :
    ∃ (σ : F ≃+*o F) (L : V ≃ₛₗ[((σ : F ≃+* F) : F →+* F)] V) (t : V),
      ∀ v : V, α v = L v + t := by
  have hF : 2 < Cardinal.mk F := two_lt_mk_of_linearOrderedField
  have hcol : ∀ a b c : V,
      Collinear F ({α a, α b, α c} : Set V) ↔ Collinear F ({a, b, c} : Set V) := by
    intro a b c
    simp only [Collinear.triple_iff_wbtw, hα]
  obtain ⟨σ, L, t, hL⟩ := ftag_collinear hF hV α hcol
  obtain ⟨u, _, huv⟩ := le_rank_two_iff_exists_linearIndependent.mp hV
  have hL_wbtw : ∀ a b c : V, Wbtw F (L a) (L b) (L c) ↔ Wbtw F a b c := by
    intro a b c
    have h1 : ∀ x : V, L x = α x - t := fun x ↦ eq_sub_of_add_eq (hL x).symm
    simp_rw [h1, wbtw_sub_const_iff]
    exact hα a b c
  obtain ⟨σ₀, hσ₀⟩ := ringEquiv_orderRingIso_of_wbtw L (linearIndependent_ne_left huv) hL_wbtw
  subst hσ₀
  exact ⟨σ₀, L, t, hL⟩

/-- **Coordinate Fundamental Theorem of Affine Geometry for Betweenness**: over a strictly linearly
ordered field `F`, for `2 ≤ d`, every `Wbtw`-preserving bijection `α : (Fin d → F) ≃ (Fin d → F)`
decomposes uniquely (`∃!`) into an affine equivalence `A : (Fin d → F) ≃ᵃ[F] (Fin d → F)` and an
ordered-field automorphism `σ : F ≃+*o F` via `α x = A (fun i ↦ σ (x i))`. -/
theorem ftag_wbtw_fin {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (hd : 2 ≤ d) (α : (Fin d → F) ≃ (Fin d → F))
    (hα : ∀ a b c : Fin d → F, Wbtw F (α a) (α b) (α c) ↔ Wbtw F a b c) :
    ∃! p : ((Fin d → F) ≃ᵃ[F] (Fin d → F)) × (F ≃+*o F),
      ∀ x : Fin d → F, α x = p.1 (fun i ↦ p.2 (x i)) := by
  have hF : 2 < Cardinal.mk F := two_lt_mk_of_linearOrderedField
  have hcol : ∀ a b c : Fin d → F,
      Collinear F ({α a, α b, α c} : Set (Fin d → F)) ↔
        Collinear F ({a, b, c} : Set (Fin d → F)) := by
    intro a b c
    simp only [Collinear.triple_iff_wbtw, hα]
  obtain ⟨⟨A, σ⟩, hAσ, huniq⟩ := ftag_collinear_fin hF hd α hcol
  have hwbtw_σ : ∀ a b c : Fin d → F,
      Wbtw F (fun i ↦ σ (a i)) (fun i ↦ σ (b i)) (fun i ↦ σ (c i)) ↔ Wbtw F a b c := by
    intro a b c
    have h1 := hα a b c
    rw [hAσ a, hAσ b, hAσ c, AffineEquiv.wbtw_map_iff] at h1
    exact h1
  have hσ_ord : ∃ σ₀ : F ≃+*o F, (σ₀ : F ≃+* F) = σ := by
    let L : (Fin d → F) ≃ₛₗ[(σ : F →+* F)] (Fin d → F) := compRingEquiv (Fin d) σ
    have hne : Pi.single (M := fun _ ↦ F) (⟨0, by omega⟩ : Fin d) (1 : F) ≠ 0 := by
      intro h
      have := congrFun h ⟨0, by omega⟩
      simp at this
    exact ringEquiv_orderRingIso_of_wbtw L hne hwbtw_σ
  obtain ⟨σ₀, hσ₀⟩ := hσ_ord
  refine ⟨(A, σ₀), fun x ↦ ?_, ?_⟩
  · have hσ₀' : ∀ r : F, σ₀ r = σ r := fun r ↦ congrArg (fun e : F ≃+* F ↦ e r) hσ₀
    simp_rw [hσ₀']
    exact hAσ x
  · rintro ⟨A', σ'⟩ hA'
    have hpair : (A', (σ' : F ≃+* F)) = (A, σ) :=
      huniq (A', (σ' : F ≃+* F)) (fun x ↦ by simpa using hA' x)
    have hA_eq : A' = A := congrArg Prod.fst hpair
    have hσ_eq : (σ' : F ≃+* F) = σ := congrArg Prod.snd hpair
    have hσ0_eq : σ' = σ₀ := OrderRingIso.ext fun x ↦ by
      have hx := congrFun (congrArg DFunLike.coe (hσ_eq.trans hσ₀.symm)) x
      exact hx
    exact Prod.ext hA_eq hσ0_eq

/-- Over an Archimedean strictly linearly ordered field `F` (such as `ℚ` or `ℝ`), every
`Wbtw`-preserving bijection `α : V ≃ V` in dimension `≥ 2` is an `F`-affine equivalence. -/
theorem ftag_wbtw_archimedean {F V : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Archimedean F] [AddCommGroup V] [Module F V] (hV : 2 ≤ Module.rank F V) (α : V ≃ V)
    (hα : ∀ a b c : V, Wbtw F (α a) (α b) (α c) ↔ Wbtw F a b c) :
    ∃ A : V ≃ᵃ[F] V, ∀ v : V, α v = A v := by
  obtain ⟨σ, L, t, hL⟩ := ftag_wbtw hV α hα
  have hσ_id : σ = OrderRingIso.refl F := OrderRingIso.eq_refl σ
  have hσ_coe : ∀ c : F, ((σ : F ≃+* F) : F →+* F) c = c := fun c ↦ by
    rw [hσ_id]
    rfl
  let L₀ : V ≃ₗ[F] V :=
    { toFun := L
      invFun := L.symm
      left_inv := L.left_inv
      right_inv := L.right_inv
      map_add' := L.map_add
      map_smul' := fun c v ↦ by
        rw [L.map_smulₛₗ, hσ_coe c, RingHom.id_apply] }
  let A : V ≃ᵃ[F] V :=
    AffineEquiv.mk' (L₀.toEquiv.trans (Equiv.addRight t)) L₀ 0 fun p ↦ by
      simp [L₀, vadd_eq_add]
  refine ⟨A, fun v ↦ ?_⟩
  rw [hL v]
  rfl

/-- Coordinate form of `Affine.ftag_wbtw_archimedean`: over an Archimedean strictly linearly ordered
field `F` and for `2 ≤ d`, every `Wbtw`-preserving bijection `α : (Fin d → F) ≃ (Fin d → F)` is
a unique `F`-affine equivalence. -/
theorem ftag_wbtw_fin_archimedean {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Archimedean F] {d : ℕ} (hd : 2 ≤ d) (α : (Fin d → F) ≃ (Fin d → F))
    (hα : ∀ a b c : Fin d → F, Wbtw F (α a) (α b) (α c) ↔ Wbtw F a b c) :
    ∃! A : (Fin d → F) ≃ᵃ[F] (Fin d → F), ∀ x : Fin d → F, α x = A x := by
  obtain ⟨⟨A, σ⟩, hAσ, huniq⟩ := ftag_wbtw_fin hd α hα
  have hσ_id : σ = OrderRingIso.refl F := OrderRingIso.eq_refl σ
  refine ⟨A, fun x ↦ ?_, fun A' hA' ↦ ?_⟩
  · simpa [hσ_id] using hAσ x
  · have hpair := huniq (A', OrderRingIso.refl F) (fun x ↦ by simpa using hA' x)
    exact congrArg Prod.fst hpair

end FTAG

end Affine

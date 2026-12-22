module

public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Bialgebra

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-!
# Skew Schur Polynomials, Symmetry, Coproduct, and Skew Littlewood–Richardson Rule

Theory of `TauCeti.skewSchurPoly` and `TauCeti.stableSkewSchur` over a commutative semiring `R`:
subdiagram order ideals (`YoungDiagram.subdiagrams`), evaluation splitting
(`TauCeti.aeval_sum_elim_diagramSchurPoly`), symmetry and stability
(`TauCeti.isSymmetric_skewSchurPoly`, `TauCeti.stableSkewSchur`), Schur coproduct
(`TauCeti.SymmetricFunction.comul_of_stableSchur`), skew Littlewood–Richardson expansions and Hall
adjointness (`TauCeti.hallInner_skewSchurPoly_left`), and separation witnesses on `(2, 1) / (1)`.

## Main declarations

* `YoungDiagram.subdiagrams`, `YoungDiagram.subdiagrams_eq_Icc`.
* `TauCeti.aeval_sum_elim_diagramSchurPoly`, `TauCeti.eval_sum_elim_diagramSchurPoly`,
  `TauCeti.isSymmetric_skewSchurPoly`, `TauCeti.stableSkewSchur`,
  `TauCeti.SymmetricFunction.specialization_of_stableSkewSchur`,
  `TauCeti.SymmetricFunction.of_stableSkewSchur_self`,
  `TauCeti.SymmetricFunction.of_stableSkewSchur_bot`,
  `TauCeti.SymmetricFunction.comul_of_stableSchur`.
* `TauCeti.skewSchurPoly_eq_sum_natCard_lrTableau_smul_schurPoly`,
  `TauCeti.stableSkewSchur_eq_sum_natCard_lrTableau_smul_stableSchur`,
  `TauCeti.SymmetricFunction.of_stableSkewSchur_eq_sum_natCard_lrTableau_smul`,
  `TauCeti.stableSchurBasis_repr_stableSkewSchur`, `TauCeti.hallInner_skewSchurPoly_left`,
  `TauCeti.skewSchurPoly_ones_one_singletonSecondRow_one`,
  `TauCeti.exists_skewSchurPoly_ne_zero_and_forall_ne_diagramSchurPoly`.
-/

public section

namespace YoungDiagram

/-- The finite set of all subdiagrams `μ ≤ outer` of a Young diagram `outer`. -/
noncomputable def subdiagrams (outer : YoungDiagram) : Finset YoungDiagram :=
  outer.finite_Iic.toFinset

/-- Definitional expansion of `YoungDiagram.subdiagrams`. -/
theorem subdiagrams_def (outer : YoungDiagram) : outer.subdiagrams = outer.finite_Iic.toFinset :=
    (rfl)

@[simp, grind =] theorem mem_subdiagrams {μ outer : YoungDiagram} : μ ∈ outer.subdiagrams ↔ μ ≤
    outer := Set.Finite.mem_toFinset _

/-- `outer.subdiagrams` coincides with the closed order interval `Finset.Icc ⊥ outer`. -/
theorem subdiagrams_eq_Icc (outer : YoungDiagram) : outer.subdiagrams = Finset.Icc ⊥ outer := by
  ext μ
  simp

/-- The empty Young diagram belongs to `outer.subdiagrams`. -/
theorem bot_mem_subdiagrams (outer : YoungDiagram) : ⊥ ∈ outer.subdiagrams :=
  mem_subdiagrams.mpr bot_le

/-- Every Young diagram belongs to its own `subdiagrams`. -/
theorem self_mem_subdiagrams (outer : YoungDiagram) : outer ∈ outer.subdiagrams :=
  mem_subdiagrams.mpr le_rfl

@[simp] theorem subdiagrams_bot : (⊥ : YoungDiagram).subdiagrams = {⊥} := by ext μ; simp
    [le_bot_iff]

/-- Containment of Young diagrams induces inclusion of their finite sets of subdiagrams. -/
theorem subdiagrams_mono {inner outer : YoungDiagram} (h : inner ≤ outer) : inner.subdiagrams ⊆
    outer.subdiagrams :=
  fun _ hμ ↦ mem_subdiagrams.mpr ((mem_subdiagrams.mp hμ).trans h)

/-- The subtype `{μ : YoungDiagram // μ ≤ outer}` of subdiagrams of `outer` is finite. -/
instance instFiniteSubdiagramSubtype (outer : YoungDiagram) : Finite {μ : YoungDiagram // μ ≤ outer}
    := outer.finite_Iic

/-- Noncomputable `Fintype` structure on `{μ : YoungDiagram // μ ≤ outer}`. -/
noncomputable instance instFintypeSubdiagramSubtype (outer : YoungDiagram) : Fintype {μ :
    YoungDiagram // μ ≤ outer} := Fintype.ofFinite _
end YoungDiagram

namespace TauCeti

open Finset MvPolynomial
open YoungDiagram (ofPartition card_ofPartition)

/-- **Evaluation form of Schur alphabet splitting** on `Sum.elim x y ∘ finSumFinEquiv.symm`. -/
theorem aeval_sum_elim_diagramSchurPoly {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R
    A] (d e : ℕ) (outer : YoungDiagram) (x : Fin d → A) (y : Fin e → A) : aeval (Sum.elim x y ∘
    finSumFinEquiv.symm) (diagramSchurPoly (d + e) R outer) = ∑ inner ∈ outer.subdiagrams, aeval x
    (diagramSchurPoly d R inner) * aeval y (skewSchurPoly e R inner outer) := by
  rw [← aeval_rename, rename_finSumFinEquiv_symm_diagramSchurPoly,
    ← YoungDiagram.subdiagrams_eq_Icc, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- Scalar evaluation form of Schur alphabet splitting in `R`. -/
theorem eval_sum_elim_diagramSchurPoly {R : Type*} [CommSemiring R] (d e : ℕ) (outer : YoungDiagram)
    (x : Fin d → R) (y : Fin e → R) : eval (Sum.elim x y ∘ finSumFinEquiv.symm) (diagramSchurPoly (d
    + e) R outer) = ∑ inner ∈ outer.subdiagrams, eval x (diagramSchurPoly d R inner) * eval y
    (skewSchurPoly e R inner outer) := by
  simpa only [aeval_eq_eval] using aeval_sum_elim_diagramSchurPoly (R := R) d e outer x y

private lemma sumAlgEquiv_rename_inl_diagramSchurPoly_mul_rename_inr {R : Type*} [CommSemiring R] {σ
    : Type*} (d : ℕ) (μ : YoungDiagram) (q : MvPolynomial σ R) : sumAlgEquiv R (Fin d) σ (rename
    Sum.inl (diagramSchurPoly d R μ) * rename Sum.inr q) = q • diagramSchurPoly d (MvPolynomial σ R)
    μ := by
  have hinl := AlgHom.congr_fun (sumAlgEquiv_comp_rename_inl R (Fin d) σ) (diagramSchurPoly d R μ)
  have hinr := AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr R (Fin d) σ) q
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hinl hinr
  rw [map_mul, hinl, hinr, mapAlgHom_apply, map_diagramSchurPoly, IsScalarTower.toAlgHom_apply,
    Algebra.smul_def, mul_comm]

private lemma eq_zero_of_sum_smul_diagramSchurPoly_eq_zero {S : Type*} [CommRing S] {d : ℕ} {s :
    Finset YoungDiagram} {c : YoungDiagram → S} {μ₀ : YoungDiagram} (hμ₀ : μ₀ ∈ s) (hd : μ₀.card ≤
    d) (hsum : ∑ μ ∈ s, c μ • diagramSchurPoly d S μ = 0) : c μ₀ = 0 := by
  classical
  have hhom := congrArg (homogeneousComponent μ₀.card) hsum
  simp only [map_zero, map_sum, LinearMap.map_smul,
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr isHomogeneous_diagramSchurPoly),
    smul_ite, smul_zero, ← Finset.sum_filter] at hhom
  have hpart : ∑ ν : μ₀.card.Partition,
      (if ofPartition ν ∈ s then c (ofPartition ν) else 0) • schurPoly (Fin d) S ν = 0 := by
    simp only [ite_smul, zero_smul, ← Finset.sum_filter]; rw [← hhom]
    exact Finset.sum_bij (fun ν _ ↦ ofPartition ν)
      (fun ν hν ↦ mem_filter.mpr ⟨(mem_filter.mp hν).2, (card_ofPartition ν).symm⟩)
      (fun _ _ _ _ h ↦ YoungDiagram.ofPartition_injective h)
      (fun μ hμ ↦ ⟨μ.toPartition (mem_filter.mp hμ).2.symm, mem_filter.mpr
        ⟨mem_univ _, by rw [YoungDiagram.ofPartition_toPartition]; exact (mem_filter.mp hμ).1⟩,
        YoungDiagram.ofPartition_toPartition _⟩)
      fun ν _ ↦ by rw [schurPoly_eq_rename, rename_diagramSchurPoly]
  have hli := Fintype.linearIndependent_iff.mp
    (linearIndependent_schurPoly (σ := Fin d) (R := S) (by simpa using hd)) _ hpart
    (shapePartition μ₀)
  rwa [ofPartition_shapePartition, ite_eq_left hμ₀] at hli

private lemma eq_of_sum_rename_inl_diagramSchurPoly_mul_rename_inr_eq {R : Type*} [CommRing R] {σ :
    Type*} {d : ℕ} {s : Finset YoungDiagram} {f g : YoungDiagram → MvPolynomial σ R} {μ₀ :
    YoungDiagram} (hμ₀ : μ₀ ∈ s) (hd : μ₀.card ≤ d) (h : ∑ μ ∈ s, rename Sum.inl (diagramSchurPoly d
    R μ) * rename Sum.inr (f μ) = ∑ μ ∈ s, rename Sum.inl (diagramSchurPoly d R μ) * rename Sum.inr
    (g μ)) : f μ₀ = g μ₀ := by
  refine sub_eq_zero.mp
    (eq_zero_of_sum_smul_diagramSchurPoly_eq_zero (c := fun μ ↦ f μ - g μ) hμ₀ hd ?_)
  have h' := congrArg (sumAlgEquiv R (Fin d) σ) h
  simp only [map_sum, sumAlgEquiv_rename_inl_diagramSchurPoly_mul_rename_inr] at h'
  simpa only [← Finset.sum_sub_distrib, sub_smul] using sub_eq_zero.mpr h'

private lemma isSymmetric_skewSchurPoly_int (e : ℕ) (inner outer : YoungDiagram) : (skewSchurPoly e
    ℤ inner outer).IsSymmetric := by
  by_cases hle : inner ≤ outer
  · intro π; let d := outer.card
    let π' : Equiv.Perm (Fin d ⊕ Fin e) := Equiv.sumCongr (.refl (Fin d)) π
    have hlhs : rename π' (rename finSumFinEquiv.symm (diagramSchurPoly (d + e) ℤ outer)) =
        rename finSumFinEquiv.symm (diagramSchurPoly (d + e) ℤ outer) := by
      have hcomp : (⇑π' ∘ ⇑finSumFinEquiv.symm) =
          ⇑finSumFinEquiv.symm ∘ ⇑(finSumFinEquiv.symm.trans (π'.trans finSumFinEquiv)) :=
        funext fun _ ↦ by simp
      rw [rename_rename, hcomp, ← rename_rename, isSymmetric_diagramSchurPoly (d + e) ℤ outer]
    rw [rename_finSumFinEquiv_symm_diagramSchurPoly, ← YoungDiagram.subdiagrams_eq_Icc,
      map_sum] at hlhs
    have hinl : (⇑π' ∘ Sum.inl : Fin d → Fin d ⊕ Fin e) = Sum.inl := funext fun _ ↦ rfl
    have hinr : (⇑π' ∘ Sum.inr : Fin e → Fin d ⊕ Fin e) = Sum.inr ∘ ⇑π := funext fun _ ↦ rfl
    refine eq_of_sum_rename_inl_diagramSchurPoly_mul_rename_inr_eq
      (f := fun μ ↦ rename π (skewSchurPoly e ℤ μ outer)) (YoungDiagram.mem_subdiagrams.mpr hle)
      (card_le_card (YoungDiagram.cells_subset_iff.mpr hle))
      ((Finset.sum_congr rfl fun μ _ ↦ ?_).symm.trans hlhs)
    rw [map_mul, rename_rename, rename_rename, hinl, hinr, ← rename_rename]
  · rw [skewSchurPoly_eq_zero_of_not_le hle]; exact IsSymmetric.zero

/-- **Skew Schur polynomials are symmetric** over every commutative semiring `R`. -/
theorem isSymmetric_skewSchurPoly (e : ℕ) (R : Type*) [CommSemiring R] (inner outer : YoungDiagram)
    : (skewSchurPoly e R inner outer).IsSymmetric := fun π ↦ by
  have hnat : rename π (skewSchurPoly e ℕ inner outer) = skewSchurPoly e ℕ inner outer :=
    MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective <| by
      rw [map_rename, map_skewSchurPoly, isSymmetric_skewSchurPoly_int e inner outer π]
  rw [← map_skewSchurPoly (Nat.castRingHom R), ← map_rename, hnat]

/-- Every skew Schur polynomial belongs to `MvPolynomial.symmetricSubalgebra`. -/
theorem skewSchurPoly_mem_symmetricSubalgebra (e : ℕ) (R : Type*) [CommSemiring R] (inner outer :
    YoungDiagram) : skewSchurPoly e R inner outer ∈ symmetricSubalgebra (Fin e) R :=
  (mem_symmetricSubalgebra _).mpr (isSymmetric_skewSchurPoly e R inner outer)

/-- Every skew Schur polynomial is symmetric and homogeneous of degree `outer.card - inner.card`. -/
theorem skewSchurPoly_mem_symmetricHomogeneousSubmodule (e : ℕ) (R : Type*) [CommSemiring R] (inner
    outer : YoungDiagram) : skewSchurPoly e R inner outer ∈ symmetricHomogeneousSubmodule (Fin e) R
    (outer.card - inner.card) :=
  mem_symmetricHomogeneousSubmodule.mpr
    ⟨isSymmetric_skewSchurPoly e R inner outer, isHomogeneous_skewSchurPoly⟩

/-- Every diagram Schur polynomial is symmetric and homogeneous of degree `μ.card`. -/
theorem diagramSchurPoly_mem_symmetricHomogeneousSubmodule (e : ℕ) (R : Type*) [CommSemiring R] (μ :
    YoungDiagram) : diagramSchurPoly e R μ ∈ symmetricHomogeneousSubmodule (Fin e) R μ.card :=
  mem_symmetricHomogeneousSubmodule.mpr
    ⟨isSymmetric_diagramSchurPoly e R μ, isHomogeneous_diagramSchurPoly⟩

@[simp] theorem rename_skewSchurPoly {M N : ℕ} {R : Type*} [CommSemiring R] (inner outer :
    YoungDiagram) (f : Fin M ≃ Fin N) : rename f (skewSchurPoly M R inner outer) = skewSchurPoly N R
    inner outer := by
  have h : M = N := by simpa only [Fintype.card_fin] using Fintype.card_congr f
  subst M; exact isSymmetric_skewSchurPoly N R inner outer f

section StableSkewSchur
variable (R : Type*) [CommSemiring R]
/-- **The stable skew Schur function** `s_{outer / inner}` in degree `outer.card - inner.card`. -/
noncomputable def stableSkewSchur (inner outer : YoungDiagram) : stableSymmetricSubmodule R
    (outer.card - inner.card) :=
  ⟨fun d ↦ ⟨skewSchurPoly d R inner outer,
      skewSchurPoly_mem_symmetricHomogeneousSubmodule d R inner outer⟩,
    mem_stableSymmetricSubmodule.mpr fun _ ↦ aeval_snoc_zero_skewSchurPoly⟩
variable {R}
/-- Definitional expansion of `TauCeti.stableSkewSchur` via `stableSymmetricProj`. -/
theorem stableSkewSchur_def (d : ℕ) (inner outer : YoungDiagram) : stableSymmetricProj R (outer.card
    - inner.card) d (stableSkewSchur R inner outer) = ⟨skewSchurPoly d R inner outer,
    skewSchurPoly_mem_symmetricHomogeneousSubmodule d R inner outer⟩ := by
  rw [stableSkewSchur, stableSymmetricProj_mk]

@[simp, grind =] theorem coe_stableSymmetricProj_stableSkewSchur (d : ℕ) (inner outer :
    YoungDiagram) : (stableSymmetricProj R (outer.card - inner.card) d (stableSkewSchur R inner
    outer) : MvPolynomial (Fin d) R) = skewSchurPoly d R inner outer := by rw [stableSkewSchur_def]

/-- When `inner` is not contained in `outer`, the stable skew Schur function vanishes. -/
theorem stableSkewSchur_eq_zero_of_not_le {inner outer : YoungDiagram} (h : ¬ inner ≤ outer) :
    stableSkewSchur R inner outer = 0 :=
  stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp [skewSchurPoly_eq_zero_of_not_le h])

@[simp] theorem stableSchur_partition_zero (p : Nat.Partition 0) : stableSchur R p =
    stableSymmetricOne R := stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp)

private lemma eq_cast_stableSymmetricOne {n : ℕ} (hn : n = 0) (f : stableSymmetricSubmodule R n) (hf
    : ∀ d, (stableSymmetricProj R n d f : MvPolynomial (Fin d) R) = 1) : f = hn.symm ▸
    stableSymmetricOne R := by
  subst hn; exact stableSymmetricSubmodule_ext fun d ↦ Subtype.ext (by simp [hf d])

/-- The stable skew Schur function of `μ / μ` is `stableSymmetricOne R` cast along
`μ.card - μ.card = 0`. -/
theorem stableSkewSchur_self (μ : YoungDiagram) : stableSkewSchur R μ μ = (Nat.sub_self μ.card).symm
    ▸ stableSymmetricOne R :=
  eq_cast_stableSymmetricOne (Nat.sub_self μ.card) _ fun d ↦ by
    rw [coe_stableSymmetricProj_stableSkewSchur, skewSchurPoly_self]

/-- The stable skew Schur function of `outer / ⊥` equals `stableSchur R (shapePartition outer)`. -/
theorem stableSkewSchur_bot (outer : YoungDiagram) : stableSkewSchur R ⊥ outer = stableSchur R
    (shapePartition outer) :=
  stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    rw [coe_stableSymmetricProj_stableSkewSchur, skewSchurPoly_bot]
    exact ((coe_stableSymmetricProj_stableSchur d (shapePartition outer)).trans
      (schurPoly_fin_shapePartition d outer)).symm

namespace SymmetricFunction
/-- Specializing the graded embedding of `stableSkewSchur R inner outer` to `Fin d` yields
`skewSchurPoly d R inner outer`. -/
theorem specialization_of_stableSkewSchur (d : ℕ) (inner outer : YoungDiagram) : specialization R d
    (DirectSum.of (fun n ↦ stableSymmetricSubmodule R n) (outer.card - inner.card) (stableSkewSchur
    R inner outer)) = skewSchurPoly d R inner outer := by
  rw [specialization_of, coe_stableSymmetricProj_stableSkewSchur]

/-- When `inner` is not contained in `outer`, the graded skew Schur function vanishes. -/
theorem of_stableSkewSchur_eq_zero_of_not_le {inner outer : YoungDiagram} (h : ¬ inner ≤ outer) :
    DirectSum.of (fun n ↦ stableSymmetricSubmodule R n) (outer.card - inner.card) (stableSkewSchur R
    inner outer) = 0 := by
  rw [stableSkewSchur_eq_zero_of_not_le h, map_zero]

/-- The empty skew shape $\mu / \mu$ embeds as `1` in `SymmetricFunction R`. -/
@[simp] theorem of_stableSkewSchur_self (μ : YoungDiagram) : DirectSum.of (fun n ↦
    stableSymmetricSubmodule R n) (μ.card - μ.card) (stableSkewSchur R μ μ) = 1 :=
  ext_specialization fun _ ↦ by
    rw [specialization_of, coe_stableSymmetricProj_stableSkewSchur, skewSchurPoly_self, map_one]

/-- Straight skew Schur function $\lambda / \emptyset$ embeds as $s_\lambda$ in $\Lambda_R$. -/
@[simp] theorem of_stableSkewSchur_bot (outer : YoungDiagram) : DirectSum.of (fun n ↦
    stableSymmetricSubmodule R n) (outer.card - (⊥ : YoungDiagram).card) (stableSkewSchur R ⊥ outer)
    = DirectSum.of _ outer.card (stableSchur R (shapePartition outer)) :=
  ext_specialization fun _ ↦ by simp [schurPoly_eq_rename]
end SymmetricFunction
end StableSkewSchur

namespace SymmetricFunction
section Comul
variable (R : Type*) [CommRing R]
/-- **Coproduct of a diagram-indexed Schur function**:
`Δ(s_outer) = ∑_{mu ⊆ outer} s_mu ⊗ s_{outer / mu}`. -/
theorem comul_of_stableSchur_shapePartition (outer : YoungDiagram) : Coalgebra.comul (R := R) (A :=
    SymmetricFunction R)
        (DirectSum.of _ outer.card (stableSchur R (shapePartition outer))) =
      ∑ mu ∈ outer.subdiagrams,
        (DirectSum.of _ mu.card (stableSchur R (shapePartition mu)) : SymmetricFunction R) ⊗ₜ[R]
          DirectSum.of _ (outer.card - mu.card) (stableSkewSchur R mu outer) :=
  ext_splitSpecialization R fun _ ↦ by
    simp [splitSpecialization_comul, rename_finSumFinEquiv_symm_diagramSchurPoly,
      YoungDiagram.subdiagrams_eq_Icc]

/-- **Coproduct of a partition-indexed Schur function**:
`Δ(s_lam) = ∑_{mu ⊆ ofPartition lam} s_mu ⊗ s_{ofPartition lam / mu}`. -/
@[simp] theorem comul_of_stableSchur {n : ℕ} (lam : n.Partition) : Coalgebra.comul (R := R) (A :=
    SymmetricFunction R)
        (DirectSum.of _ n (stableSchur R lam)) =
      ∑ mu ∈ (ofPartition lam).subdiagrams,
        (DirectSum.of _ mu.card (stableSchur R (shapePartition mu)) : SymmetricFunction R) ⊗ₜ[R]
          DirectSum.of _ ((ofPartition lam).card - mu.card)
            (stableSkewSchur R mu (ofPartition lam)) := by
  have hof : DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) n (stableSchur R lam) =
      DirectSum.of _ (ofPartition lam).card (stableSchur R (shapePartition (ofPartition lam))) :=
    ext_specialization fun _ ↦ by simp [schurPoly_eq_rename]
  rw [hof, comul_of_stableSchur_shapePartition]
end Comul
end SymmetricFunction

section SkewLR
private abbrev Poly2 (D : ℕ) := MvPolynomial (Fin D ⊕ Fin D) ℤ

private abbrev Poly3 (D : ℕ) := MvPolynomial (Fin D) (Poly2 D)

private lemma isHomogeneous_of_eq {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R} {m n : ℕ}
    (hp : p.IsHomogeneous m) (h : m = n) : p.IsHomogeneous n := h ▸ hp

private lemma eq_of_le_of_aeval_snoc_zero {R : Type*} [CommSemiring R] (f g : ∀ m, MvPolynomial (Fin
    m) R) (hf : ∀ m, aeval (Fin.snoc (X : Fin m → MvPolynomial (Fin m) R) 0) (f (m + 1)) = f m) (hg
    : ∀ m, aeval (Fin.snoc (X : Fin m → MvPolynomial (Fin m) R) 0) (g (m + 1)) = g m) {e m : ℕ} (hem
    : e ≤ m) (h : f m = g m) : f e = g e := by
  induction m, hem using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    have hs := congrArg (aeval (Fin.snoc (X : Fin m → MvPolynomial (Fin m) R) 0)) h
    rw [hf m, hg m] at hs; exact ih hs

private lemma repr_diagramSchurPoly_mul_diagramSchurPoly {S : Type*} [CommRing S] {D n : ℕ} (hD : n
    ≤ D) {μ₁ μ₂ : YoungDiagram} (hn : μ₁.card + μ₂.card = n) (κ : n.Partition) : (schurPolyBasis
    (Fin D) S n).repr ⟨diagramSchurPoly D S μ₁ * diagramSchurPoly D S μ₂,
    mem_symmetricHomogeneousSubmodule.mpr ⟨(isSymmetric_diagramSchurPoly D S μ₁).mul
    (isSymmetric_diagramSchurPoly D S μ₂), isHomogeneous_of_eq (isHomogeneous_diagramSchurPoly.mul
    isHomogeneous_diagramSchurPoly) hn⟩⟩ (partitionEquivSchurIndex (Fin D) n (by simpa using hD) κ)
    = (Nat.card (LRTableau μ₁ (ofPartition κ) μ₂) : S) := by
  subst hn; conv_rhs =>
    rw [← partitionEquivSchurIndex_apply (Fin D) (μ₁.card + μ₂.card) (by simpa using hD) κ]
  refine schurPolyBasis_repr_of_coe_eq_sum (σ := Fin D)
    (c := fun l ↦ (Nat.card (LRTableau μ₁ (ofPartition l) μ₂) : S)) ?_ _
  simp only [diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau, Nat.cast_smul_eq_nsmul]
  exact Finset.sum_congr rfl fun l _ ↦ congrArg _
    ((schurPoly_eq_rename (σ := Fin D) (R := S) l).trans (rename_diagramSchurPoly _ _)).symm

private lemma aeval_C_X_comp {α σ τ R : Type*} [CommSemiring R] (g : α → σ) (p : MvPolynomial α R) :
    aeval (fun i : α ↦ (C (X (g i)) : MvPolynomial τ (MvPolynomial σ R))) p = C (rename g p) := by
  have h : (aeval fun i : α ↦ (C (X (g i)) : MvPolynomial τ (MvPolynomial σ R))) =
      (IsScalarTower.toAlgHom R (MvPolynomial σ R) (MvPolynomial τ (MvPolynomial σ R))).comp
        (rename g) := MvPolynomial.algHom_ext fun _ ↦ by simp
  simpa [Algebra.algebraMap_eq_smul_one] using DFunLike.congr_fun h p

private lemma aeval_X_int {τ S : Type*} [CommRing S] [Algebra ℤ (MvPolynomial τ S)] (p :
    MvPolynomial τ ℤ) : aeval (X : τ → MvPolynomial τ S) p = MvPolynomial.map (Int.castRingHom S) p
    := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [eq_intCast]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_X]

private lemma rename_finSumFinEquiv_symm_diagramSchurPoly_eq_cauchy_lr {D : ℕ} (outer :
    YoungDiagram) (hD : outer.card ≤ D) : rename finSumFinEquiv.symm (diagramSchurPoly (D + D) ℤ
    outer) = ∑ ab ∈ antidiagonal outer.card, ∑ ρ : ab.1.Partition, ∑ ν : ab.2.Partition, (Nat.card
    (LRTableau (ofPartition ρ) outer (ofPartition ν)) : ℤ) • (rename Sum.inl (schurPoly (Fin D) ℤ ρ)
    * rename Sum.inr (schurPoly (Fin D) ℤ ν)) := by
  have hcauchy := sum_aeval_schurPoly_mul_aeval_schurPoly (R := ℤ)
    (fun u : Fin D ⊕ Fin D ↦ (C (X u) : Poly3 D)) (X : Fin D → Poly3 D) outer.card
  have hlhs : ∑ κ : outer.card.Partition,
      aeval (fun u : Fin D ⊕ Fin D ↦ (C (X u) : Poly3 D)) (schurPoly (Fin D ⊕ Fin D) ℤ κ) *
        aeval (X : Fin D → Poly3 D) (schurPoly (Fin D) ℤ κ) =
      ∑ κ : outer.card.Partition,
        (schurPoly (Fin D ⊕ Fin D) ℤ κ : Poly2 D) • schurPoly (Fin D) (Poly2 D) κ := by
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    have hc := aeval_C_X_comp (τ := Fin D) id (schurPoly (Fin D ⊕ Fin D) ℤ κ)
    simp only [id_eq, rename_id_apply] at hc
    rw [hc, aeval_X_int, map_schurPoly, ← smul_eq_C_mul]
  let e := Equiv.sumProdDistrib (Fin D) (Fin D) (Fin D)
  have hrhs : aeval (fun p : (Fin D ⊕ Fin D) × Fin D ↦ (C (X p.1) : Poly3 D) * X p.2)
        (hsymm ((Fin D ⊕ Fin D) × Fin D) ℤ outer.card) =
      ∑ ab ∈ antidiagonal outer.card, ∑ ρ : ab.1.Partition, ∑ ν : ab.2.Partition,
        (rename Sum.inl (schurPoly (Fin D) ℤ ρ) * rename Sum.inr (schurPoly (Fin D) ℤ ν) :
          Poly2 D) • (diagramSchurPoly D (Poly2 D) (ofPartition ρ) *
            diagramSchurPoly D (Poly2 D) (ofPartition ν)) := by
    rw [← rename_hsymm _ ℤ outer.card e.symm, hsymm_sum_type, aeval_rename, map_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_; rw [map_mul, aeval_rename, aeval_rename]
    have h₁ : ((fun p : (Fin D ⊕ Fin D) × Fin D ↦ (C (X p.1) : Poly3 D) * X p.2) ∘ ⇑e.symm) ∘
        Sum.inl = fun p ↦ (C (X (Sum.inl p.1)) : Poly3 D) * X p.2 := funext fun _ ↦ rfl
    have h₂ : ((fun p : (Fin D ⊕ Fin D) × Fin D ↦ (C (X p.1) : Poly3 D) * X p.2) ∘ ⇑e.symm) ∘
        Sum.inr = fun p ↦ (C (X (Sum.inr p.1)) : Poly3 D) * X p.2 := funext fun _ ↦ rfl
    rw [h₁, h₂,
      ← sum_aeval_schurPoly_mul_aeval_schurPoly (R := ℤ)
        (fun i : Fin D ↦ (C (X (Sum.inl i)) : Poly3 D)) (X : Fin D → Poly3 D) ab.1,
      ← sum_aeval_schurPoly_mul_aeval_schurPoly (R := ℤ)
        (fun j : Fin D ↦ (C (X (Sum.inr j)) : Poly3 D)) (X : Fin D → Poly3 D) ab.2,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [aeval_C_X_comp Sum.inl, aeval_C_X_comp Sum.inr, aeval_X_int, aeval_X_int, map_schurPoly,
      map_schurPoly, smul_eq_C_mul, map_mul, schurPoly_eq_rename (σ := Fin D) (R := Poly2 D) ρ,
      rename_diagramSchurPoly, schurPoly_eq_rename (σ := Fin D) (R := Poly2 D) ν,
      rename_diagramSchurPoly]; ring
  rw [hlhs, hrhs] at hcauchy
  let idx := partitionEquivSchurIndex (Fin D) outer.card (by simpa using hD) (shapePartition outer)
  let uR : symmetricHomogeneousSubmodule (Fin D) (Poly2 D) outer.card :=
    ∑ ab ∈ (antidiagonal outer.card).attach, ∑ ρ : ab.val.1.Partition, ∑ ν : ab.val.2.Partition,
      (rename Sum.inl (schurPoly (Fin D) ℤ ρ) * rename Sum.inr (schurPoly (Fin D) ℤ ν) : Poly2 D) •
        ⟨diagramSchurPoly D (Poly2 D) (ofPartition ρ) *
          diagramSchurPoly D (Poly2 D) (ofPartition ν),
          mem_symmetricHomogeneousSubmodule.mpr
            ⟨(isSymmetric_diagramSchurPoly D _ _).mul (isSymmetric_diagramSchurPoly D _ _),
              isHomogeneous_of_eq
                (isHomogeneous_diagramSchurPoly.mul isHomogeneous_diagramSchurPoly)
                (by rw [card_ofPartition, card_ofPartition, mem_antidiagonal.mp ab.property])⟩⟩
  have hrepr : (schurPolyBasis (Fin D) (Poly2 D) outer.card).coord idx uR =
      rename finSumFinEquiv.symm (diagramSchurPoly (D + D) ℤ outer) := by
    rw [Module.Basis.coord_apply, schurPolyBasis_repr_of_coe_eq_sum (σ := Fin D) (p := uR)
      (c := fun κ ↦ (schurPoly (Fin D ⊕ Fin D) ℤ κ : Poly2 D))
      (by
        rw [← Finset.sum_attach (antidiagonal outer.card)] at hcauchy
        simpa only [uR, Submodule.coe_sum, Submodule.coe_smul] using hcauchy.symm) idx,
      partitionEquivSchurIndex_apply, schurPoly_eq_rename, ofPartition_shapePartition]
    let β := (Fintype.equivFin (Fin D ⊕ Fin D)).symm.trans finSumFinEquiv
    have hβ : (Fintype.equivFin (Fin D ⊕ Fin D)).symm = finSumFinEquiv.symm ∘ β :=
      funext fun _ ↦ by simp [β]
    rw [hβ, ← rename_rename, rename_diagramSchurPoly]
  refine hrepr.symm.trans ?_; rw [← Finset.sum_attach (antidiagonal outer.card)]
  simp only [uR, map_sum, LinearMap.map_smul, Module.Basis.coord_apply]
  refine Finset.sum_congr rfl fun ab _ ↦
    Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  have hcard : (ofPartition ρ).card + (ofPartition ν).card = outer.card := by
    rw [card_ofPartition, card_ofPartition, mem_antidiagonal.mp ab.property]
  have hr := repr_diagramSchurPoly_mul_diagramSchurPoly (S := Poly2 D) hD hcard
    (shapePartition outer)
  rw [ofPartition_shapePartition] at hr
  rw [hr, smul_eq_mul, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℤ]

private lemma skewSchurPoly_eq_sum_lr_int_of_le {inner outer : YoungDiagram} (h : inner ≤ outer) {D
    : ℕ} (hD : outer.card ≤ D) : skewSchurPoly D ℤ inner outer = ∑ ν : (outer.card -
    inner.card).Partition, (Nat.card (LRTableau inner outer (ofPartition ν)) : ℤ) • schurPoly (Fin
    D) ℤ ν := by
  classical
  let t : Finset YoungDiagram :=
    (Finset.range (outer.card + 1)).biUnion fun a ↦ Finset.univ.image (ofPartition (n := a))
  have hdisj : (↑(Finset.range (outer.card + 1)) : Set ℕ).PairwiseDisjoint
      (fun a ↦ Finset.univ.image (ofPartition (n := a))) := by
    intro a₁ _ a₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; rintro μ h₁ h₂
    obtain ⟨_, -, rfl⟩ := mem_image.mp h₁; obtain ⟨_, -, heq⟩ := mem_image.mp h₂
    have hc := congrArg YoungDiagram.card heq
    rw [card_ofPartition, card_ofPartition] at hc; exact hne hc.symm
  have hsub : outer.subdiagrams ⊆ t := fun μ hμ ↦ mem_biUnion.mpr
    ⟨μ.card, mem_range.mpr (Nat.lt_succ_of_le
      (card_le_card (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.mem_subdiagrams.mp hμ)))),
      mem_image.mpr ⟨shapePartition μ, mem_univ _, ofPartition_shapePartition μ⟩⟩
  have hsplit : rename finSumFinEquiv.symm (diagramSchurPoly (D + D) ℤ outer) =
      ∑ μ ∈ t, rename Sum.inl (diagramSchurPoly D ℤ μ) *
        rename Sum.inr (skewSchurPoly D ℤ μ outer) := by
    rw [rename_finSumFinEquiv_symm_diagramSchurPoly, ← YoungDiagram.subdiagrams_eq_Icc]
    refine Finset.sum_subset hsub fun μ _ hnot ↦ ?_
    rw [skewSchurPoly_eq_zero_of_not_le (YoungDiagram.mem_subdiagrams.not.mp hnot), map_zero,
      mul_zero]
  have hcauchy : rename finSumFinEquiv.symm (diagramSchurPoly (D + D) ℤ outer) =
      ∑ μ ∈ t, rename Sum.inl (diagramSchurPoly D ℤ μ) *
        rename Sum.inr (∑ ν : (outer.card - μ.card).Partition,
          (Nat.card (LRTableau μ outer (ofPartition ν)) : ℤ) • schurPoly (Fin D) ℤ ν) := by
    rw [rename_finSumFinEquiv_symm_diagramSchurPoly_eq_cauchy_lr outer hD,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ ∑ ρ : a.Partition, ∑ ν : b.Partition,
        (Nat.card (LRTableau (ofPartition ρ) outer (ofPartition ν)) : ℤ) •
          (rename Sum.inl (schurPoly (Fin D) ℤ ρ) * rename Sum.inr (schurPoly (Fin D) ℤ ν))),
      Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_image fun _ _ _ _ heq ↦ YoungDiagram.ofPartition_injective heq]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [card_ofPartition ρ, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm, schurPoly_eq_rename (σ := Fin D) ρ,
      rename_diagramSchurPoly]
  exact eq_of_sum_rename_inl_diagramSchurPoly_mul_rename_inr_eq
    (hsub (YoungDiagram.mem_subdiagrams.mpr h))
    ((card_le_card (YoungDiagram.cells_subset_iff.mpr h)).trans hD) (hsplit.symm.trans hcauchy)

private lemma skewSchurPoly_eq_sum_lr_int {inner outer : YoungDiagram} (h : inner ≤ outer) (e : ℕ) :
    skewSchurPoly e ℤ inner outer = ∑ ν : (outer.card - inner.card).Partition, (Nat.card (LRTableau
    inner outer (ofPartition ν)) : ℤ) • schurPoly (Fin e) ℤ ν :=
  eq_of_le_of_aeval_snoc_zero (fun m ↦ skewSchurPoly m ℤ inner outer)
    (fun m ↦ ∑ ν : (outer.card - inner.card).Partition,
      (Nat.card (LRTableau inner outer (ofPartition ν)) : ℤ) • schurPoly (Fin m) ℤ ν)
    (fun _ ↦ aeval_snoc_zero_skewSchurPoly)
    (fun _ ↦ by simp only [map_sum, map_zsmul, aeval_snoc_zero_schurPoly])
    (le_max_right outer.card e) (skewSchurPoly_eq_sum_lr_int_of_le h (le_max_left outer.card e))

/-- **Skew Littlewood–Richardson rule**: for any commutative semiring `R`, `inner ≤ outer`, and
`e : ℕ`, `s_{outer / inner}` expands in `schurPoly (Fin e) R ν` with LR multiplicities. -/
theorem skewSchurPoly_eq_sum_natCard_lrTableau_smul_schurPoly {R : Type*} [CommSemiring R] {inner
    outer : YoungDiagram} (h : inner ≤ outer) (e : ℕ) : skewSchurPoly e R inner outer = ∑ ν :
    (outer.card - inner.card).Partition, (Nat.card (LRTableau inner outer (ofPartition ν)) : R) •
    schurPoly (Fin e) R ν := by
  have hnat : skewSchurPoly e ℕ inner outer =
      ∑ ν : (outer.card - inner.card).Partition,
        Nat.card (LRTableau inner outer (ofPartition ν)) • schurPoly (Fin e) ℕ ν :=
    MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective <| by
      simpa [map_skewSchurPoly, map_sum, map_nsmul, map_schurPoly] using
        skewSchurPoly_eq_sum_lr_int h e
  simpa [map_skewSchurPoly, map_sum, map_nsmul, map_schurPoly, Nat.cast_smul_eq_nsmul] using
    congrArg (MvPolynomial.map (Nat.castRingHom R)) hnat

/-- Diagram-indexed Schur form of the skew Littlewood–Richardson expansion. -/
theorem skewSchurPoly_eq_sum_natCard_lrTableau_smul_diagramSchurPoly {R : Type*} [CommSemiring R]
    {inner outer : YoungDiagram} (h : inner ≤ outer) (e : ℕ) : skewSchurPoly e R inner outer = ∑ ν :
    (outer.card - inner.card).Partition, (Nat.card (LRTableau inner outer (ofPartition ν)) : R) •
    diagramSchurPoly e R (ofPartition ν) := by
  rw [skewSchurPoly_eq_sum_natCard_lrTableau_smul_schurPoly h e]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [schurPoly_eq_rename, rename_diagramSchurPoly]

/-- **Stable skew Littlewood–Richardson rule**: when `inner ≤ outer`, `stableSkewSchur R inner
outer` expands in `stableSchur R ν` with Littlewood–Richardson multiplicities. -/
theorem stableSkewSchur_eq_sum_natCard_lrTableau_smul_stableSchur {R : Type*} [CommSemiring R]
    {inner outer : YoungDiagram} (h : inner ≤ outer) : stableSkewSchur R inner outer = ∑ ν :
    (outer.card - inner.card).Partition, (Nat.card (LRTableau inner outer (ofPartition ν)) : R) •
    stableSchur R ν :=
  stableSymmetricSubmodule_ext fun e ↦ Subtype.ext <| by
    simp [skewSchurPoly_eq_sum_natCard_lrTableau_smul_schurPoly h e]

/-- **Graded-ring skew Littlewood–Richardson rule** in `SymmetricFunction R`. -/
theorem SymmetricFunction.of_stableSkewSchur_eq_sum_natCard_lrTableau_smul {R : Type*} [CommSemiring
    R] {inner outer : YoungDiagram} (h : inner ≤ outer) : DirectSum.of (fun n ↦
    stableSymmetricSubmodule R n) (outer.card - inner.card) (stableSkewSchur R inner outer) = ∑ ν :
    (outer.card - inner.card).Partition, (Nat.card (LRTableau inner outer (ofPartition ν)) : R) •
    DirectSum.of _ (outer.card - inner.card) (stableSchur R ν) := by
  rw [stableSkewSchur_eq_sum_natCard_lrTableau_smul_stableSchur h, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ DirectSum.of_smul _ _ _ _

/-- Schur coordinate of $s_{\lambda / \mu}$ at $\nu$ equals $c^\lambda_{\mu,\nu}$. -/
@[simp] theorem stableSchurBasis_repr_stableSkewSchur {R : Type*} [CommRing R] {inner outer :
    YoungDiagram} (h : inner ≤ outer) (ν : (outer.card - inner.card).Partition) : (stableSchurBasis
    R (outer.card - inner.card)).repr (stableSkewSchur R inner outer) ν = (Nat.card (LRTableau inner
    outer (ofPartition ν)) : R) := by
  have hs : stableSkewSchur R inner outer = ∑ μ : (outer.card - inner.card).Partition,
      (Nat.card (LRTableau inner outer (ofPartition μ)) : R) •
        stableSchurBasis R (outer.card - inner.card) μ := by
    simpa only [stableSchurBasis_apply] using
      stableSkewSchur_eq_sum_natCard_lrTableau_smul_stableSchur (R := R) h
  rw [hs, Module.Basis.repr_sum_self]

/-- Multiplying `f` of degree `outer.card - inner.card` (`inner ≤ outer`) by `diagramSchurPoly d R
inner` lands in `symmetricHomogeneousSubmodule (Fin d) R outer.card`. -/
theorem diagramSchurPoly_mul_mem_symmetricHomogeneousSubmodule {R : Type*} [CommSemiring R] {inner
    outer : YoungDiagram} (h : inner ≤ outer) (d : ℕ) (f : symmetricHomogeneousSubmodule (Fin d) R
    (outer.card - inner.card)) : diagramSchurPoly d R inner * (f : MvPolynomial (Fin d) R) ∈
    symmetricHomogeneousSubmodule (Fin d) R outer.card := by
  obtain ⟨hsym, hhom⟩ := mem_symmetricHomogeneousSubmodule.mp f.property
  exact mem_symmetricHomogeneousSubmodule.mpr ⟨(isSymmetric_diagramSchurPoly d R inner).mul hsym,
    isHomogeneous_of_eq (isHomogeneous_diagramSchurPoly.mul hhom)
      (Nat.add_sub_of_le (card_le_card (YoungDiagram.cells_subset_iff.mpr h)))⟩

/-- **Finite-alphabet Hall inner-product adjointness**: when `inner ≤ outer` and `outer.card ≤ d`,
`⟨s_{outer / inner}, f⟩ = ⟨s_outer, s_inner * f⟩`. -/
theorem hallInner_skewSchurPoly_left {R : Type*} [CommRing R] {inner outer : YoungDiagram} (h :
    inner ≤ outer) {d : ℕ} (hd : outer.card ≤ d) (f : symmetricHomogeneousSubmodule (Fin d) R
    (outer.card - inner.card)) : hallInner (Fin d) R (outer.card - inner.card) ⟨skewSchurPoly d R
    inner outer, skewSchurPoly_mem_symmetricHomogeneousSubmodule d R inner outer⟩ f = hallInner (Fin
    d) R outer.card ⟨diagramSchurPoly d R outer, diagramSchurPoly_mem_symmetricHomogeneousSubmodule
    d R outer⟩ ⟨diagramSchurPoly d R inner * (f : MvPolynomial (Fin d) R),
    diagramSchurPoly_mul_mem_symmetricHomogeneousSubmodule h d f⟩ := by
  let k := outer.card - inner.card
  let mulMap : symmetricHomogeneousSubmodule (Fin d) R k →ₗ[R]
      symmetricHomogeneousSubmodule (Fin d) R outer.card :=
    { toFun := fun g ↦ ⟨diagramSchurPoly d R inner * (g : MvPolynomial (Fin d) R),
        diagramSchurPoly_mul_mem_symmetricHomogeneousSubmodule h d g⟩
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (mul_smul_comm _ _ _) }
  have hL : hallInner (Fin d) R k ⟨skewSchurPoly d R inner outer,
        skewSchurPoly_mem_symmetricHomogeneousSubmodule d R inner outer⟩ =
      (hallInner (Fin d) R outer.card ⟨diagramSchurPoly d R outer,
        diagramSchurPoly_mem_symmetricHomogeneousSubmodule d R outer⟩).comp mulMap :=
    (schurPolyBasis (Fin d) R k).ext fun ν ↦ by
      change hallInner (Fin d) R k _ (schurPolyBasis (Fin d) R k ν) =
        hallInner (Fin d) R outer.card _ (mulMap (schurPolyBasis (Fin d) R k ν))
      rw [hallInner_schurPolyBasis_right, schurPolyBasis_repr_of_coe_eq_sum (σ := Fin d)
        (skewSchurPoly_eq_sum_natCard_lrTableau_smul_schurPoly h d) ν]
      let idx := partitionEquivSchurIndex (Fin d) outer.card (by simpa using hd)
        (shapePartition outer)
      have houter : (⟨diagramSchurPoly d R outer,
          diagramSchurPoly_mem_symmetricHomogeneousSubmodule d R outer⟩ :
          symmetricHomogeneousSubmodule (Fin d) R outer.card) =
            schurPolyBasis (Fin d) R outer.card idx := Subtype.ext (by simp [idx])
      have hcard : inner.card + (ofPartition ν.val).card = outer.card := by
        simpa [card_ofPartition] using
          Nat.add_sub_of_le (card_le_card (YoungDiagram.cells_subset_iff.mpr h))
      have hmul : mulMap (schurPolyBasis (Fin d) R k ν) =
          ⟨diagramSchurPoly d R inner * diagramSchurPoly d R (ofPartition ν.val),
            mem_symmetricHomogeneousSubmodule.mpr
              ⟨(isSymmetric_diagramSchurPoly d R _).mul (isSymmetric_diagramSchurPoly d R _),
                isHomogeneous_of_eq
                  (isHomogeneous_diagramSchurPoly.mul isHomogeneous_diagramSchurPoly) hcard⟩⟩ :=
        Subtype.ext (by simp [mulMap, schurPoly_eq_rename])
      rw [houter, hmul, hallInner_schurPolyBasis_left]
      have hr := repr_diagramSchurPoly_mul_diagramSchurPoly (S := R) hd hcard (shapePartition outer)
      rw [ofPartition_shapePartition] at hr; exact hr.symm
  exact DFunLike.congr_fun hL f

/-- Right-hand Hall inner-product adjointness for skew Schur polynomials. -/
theorem hallInner_skewSchurPoly_right {R : Type*} [CommRing R] {inner outer : YoungDiagram} (h :
    inner ≤ outer) {d : ℕ} (hd : outer.card ≤ d) (f : symmetricHomogeneousSubmodule (Fin d) R
    (outer.card - inner.card)) : hallInner (Fin d) R (outer.card - inner.card) f ⟨skewSchurPoly d R
    inner outer, skewSchurPoly_mem_symmetricHomogeneousSubmodule d R inner outer⟩ = hallInner (Fin
    d) R outer.card ⟨diagramSchurPoly d R inner * (f : MvPolynomial (Fin d) R),
    diagramSchurPoly_mul_mem_symmetricHomogeneousSubmodule h d f⟩ ⟨diagramSchurPoly d R outer,
    diagramSchurPoly_mem_symmetricHomogeneousSubmodule d R outer⟩ := by
  rw [hallInner_comm, hallInner_skewSchurPoly_left h hd f, hallInner_comm]
end SkewLR

section Witnesses
private abbrev box1 : YoungDiagram := ofPartition (Nat.Partition.ones 1)

private abbrev hook21 : YoungDiagram := ofPartition (Nat.Partition.singletonSecondRow 1)

private abbrev row2 : YoungDiagram := ofPartition (_root_.Nat.Partition.indiscrete 2)

private abbrev col2 : YoungDiagram := ofPartition (Nat.Partition.ones 2)

private lemma mem_box1 {i j : ℕ} : (i, j) ∈ box1 ↔ i = 0 ∧ j = 0 := by
  rw [YoungDiagram.mem_iff_of_rowLen_le_one (YoungDiagram.rowLen_ofPartition_ones_le_one 1 0),
    YoungDiagram.colLen_zero_ofPartition, Nat.Partition.ones_parts, Multiset.card_replicate,
    Nat.lt_one_iff]

private lemma mem_hook21 {i j : ℕ} : (i, j) ∈ hook21 ↔ (i = 0 ∧ j < 2) ∨ (i = 1 ∧ j = 0) := by
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition,
    Nat.Partition.sort_parts_singletonSecondRow]
  rcases i with _ | _ | i <;> simp [List.getD]

/-- The single-box diagram `(1)` is contained in the hook diagram `(2, 1)`. -/
theorem ofPartition_ones_one_le_singletonSecondRow_one : ofPartition (Nat.Partition.ones 1) ≤
    ofPartition (Nat.Partition.singletonSecondRow 1) := by
  rintro ⟨i, j⟩ hc; obtain ⟨rfl, rfl⟩ := mem_box1.mp hc
  exact mem_hook21.mpr (Or.inl ⟨rfl, by omega⟩)

private lemma mem_sdiff_hook21_box1 {i j : ℕ} : (i, j) ∈ hook21.cells \ box1.cells ↔ (i = 0 ∧ j = 1)
    ∨ (i = 1 ∧ j = 0) := by
  rw [mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_hook21, mem_box1]; omega

private def disconnectedTwoBoxEquiv (e : ℕ) : BoundedSkewSSYT e box1 hook21 ≃ Fin e × Fin e where
  toFun T := (⟨T.val 0 1, T.entry_lt (mem_sdiff_hook21_box1.mpr (Or.inl ⟨rfl, rfl⟩))⟩,
    ⟨T.val 1 0, T.entry_lt (mem_sdiff_hook21_box1.mpr (Or.inr ⟨rfl, rfl⟩))⟩)
  invFun ab :=
    let S : SkewSemistandardYoungTableau box1 hook21 :=
      { entry := fun i j ↦ if i = 0 ∧ j = 1 then ab.1 else if i = 1 ∧ j = 0 then ab.2 else 0
        le := ofPartition_ones_one_le_singletonSecondRow_one
        row_weak' := fun {_ _ _} _ h₁ h₂ ↦ by
          rw [mem_box1] at h₁; rw [mem_hook21] at h₂; exfalso; omega
        col_strict' := fun {_ _ _} _ h₁ h₂ ↦ by
          rw [mem_box1] at h₁; rw [mem_hook21] at h₂; exfalso; omega
        zeros_inner' := fun hc ↦ by obtain ⟨rfl, rfl⟩ := mem_box1.mp hc; rfl
        zeros' := fun hc ↦ by rw [mem_hook21] at hc; grind }
    ⟨S, fun i j hc ↦ by
      change (if i = 0 ∧ j = 1 then (ab.1 : ℕ) else if i = 1 ∧ j = 0 then ab.2 else 0) < e
      rcases mem_sdiff_hook21_box1.mp hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ab.1.isLt
      · exact ab.2.isLt⟩
  left_inv T := BoundedSkewSSYT.ext fun i j hc ↦ by
    rcases mem_sdiff_hook21_box1.mp hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  right_inv _ := Prod.ext (Fin.ext rfl) (Fin.ext rfl)

private lemma eq_indiscrete_or_ones_of_partition_two (μ : (2 : ℕ).Partition) : μ =
    _root_.Nat.Partition.indiscrete 2 ∨ μ = Nat.Partition.ones 2 := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ μ.parts_pos (by simpa using hx)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 2 := μ.sum_sort_parts
  have hlist : μ.parts.sort (· ≥ ·) = [2] ∨ μ.parts.sort (· ≥ ·) = [1, 1] := by
    generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp_all <;> omega
  rcases hlist with h2 | h11
  · left; exact _root_.Nat.Partition.ext <| by
      rw [← Multiset.sort_eq μ.parts (· ≥ ·), h2,
        _root_.Nat.Partition.indiscrete_parts (n := 2) (by decide)]; rfl
  · right; exact _root_.Nat.Partition.ext <| by
      rw [← Multiset.sort_eq μ.parts (· ≥ ·), h11, Nat.Partition.ones_parts]; rfl

private lemma sum_partition_of_eq_two {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : k = 2) (f :
    YoungDiagram → M) : ∑ ν : k.Partition, f (ofPartition ν) = f row2 + f col2 := by
  subst hk; classical
  have hne : _root_.Nat.Partition.indiscrete 2 ≠ Nat.Partition.ones 2 := fun heq ↦ by
    have hp := congrArg _root_.Nat.Partition.parts heq
    rw [_root_.Nat.Partition.indiscrete_parts (by decide), Nat.Partition.ones_parts] at hp
    have hc := congrArg Multiset.card hp; simp at hc
  have huniv : (Finset.univ : Finset (2 : ℕ).Partition) =
      {_root_.Nat.Partition.indiscrete 2, Nat.Partition.ones 2} := by
    ext ν; simpa using eq_indiscrete_or_ones_of_partition_two ν
  rw [huniv, Finset.sum_pair hne]

private lemma rowLen_zero_row2 : row2.rowLen 0 = 2 := by
  have hc := row2.card_eq_rowLen_of_colLen_le_one
    (YoungDiagram.colLen_ofPartition_indiscrete_le_one 2)
  rw [card_ofPartition] at hc; exact hc.symm

private lemma lr_counts_hook21_box1 : Nat.card (LRTableau box1 hook21 row2) = 1 ∧ Nat.card
    (LRTableau box1 hook21 col2) = 1 := by
  have hk : hook21.card - box1.card = 2 := by simp [hook21, box1]
  have hexp (e : ℕ) : eval (fun _ : Fin e ↦ (1 : ℕ)) (skewSchurPoly e ℕ box1 hook21) =
      Nat.card (LRTableau box1 hook21 row2) *
        eval (fun _ : Fin e ↦ (1 : ℕ)) (schurPoly (Fin e) ℕ (_root_.Nat.Partition.indiscrete 2)) +
      Nat.card (LRTableau box1 hook21 col2) *
        eval (fun _ : Fin e ↦ (1 : ℕ)) (schurPoly (Fin e) ℕ (Nat.Partition.ones 2)) := by
    have hs := skewSchurPoly_eq_sum_natCard_lrTableau_smul_diagramSchurPoly
      (R := ℕ) ofPartition_ones_one_le_singletonSecondRow_one e
    simp only [Nat.cast_id] at hs
    rw [sum_partition_of_eq_two hk
      (fun μ ↦ Nat.card (LRTableau box1 hook21 μ) • diagramSchurPoly e ℕ μ)] at hs
    have hev := congrArg (eval (fun _ : Fin e ↦ (1 : ℕ))) hs
    rwa [map_add, map_nsmul, map_nsmul, smul_eq_mul, smul_eq_mul,
      ← (schurPoly_eq_rename (σ := Fin e) (R := ℕ) (_root_.Nat.Partition.indiscrete 2)).trans
        (rename_diagramSchurPoly _ _),
      ← (schurPoly_eq_rename (σ := Fin e) (R := ℕ) (Nat.Partition.ones 2)).trans
        (rename_diagramSchurPoly _ _)] at hev
  have h1 := hexp 1; have h2 := hexp 2
  rw [eval_one_skewSchurPoly, Nat.card_congr (disconnectedTwoBoxEquiv 1), Nat.card_prod,
    Nat.card_fin,
    schurPoly_eq_zero_of_card_lt (Nat.Partition.ones 2) (by rw [Nat.Partition.ones_parts]; decide),
    map_zero, mul_zero, add_zero] at h1
  have hc1 : Nat.card (LRTableau box1 hook21 row2) = 1 :=
    Nat.eq_one_of_mul_eq_one_right (by simpa using h1.symm)
  rw [eval_one_skewSchurPoly, Nat.card_congr (disconnectedTwoBoxEquiv 2), Nat.card_prod,
    Nat.card_fin, hc1, one_mul, schurPoly_indiscrete, eval_hsymm_fin_two] at h2
  simp only [Nat.cast_id] at h2; norm_num [Finset.sum_range_succ] at h2
  exact ⟨hc1, Nat.eq_one_of_mul_eq_one_right
    (Nat.add_left_cancel (h2.symm.trans (by norm_num : (4 : ℕ) = 3 + 1)))⟩

/-- **Explicit expansion of `(2, 1) / (1)`**: `s_{(2, 1) / (1)} = s_{(2)} + s_{(1, 1)}`. -/
theorem skewSchurPoly_ones_one_singletonSecondRow_one (e : ℕ) (R : Type*) [CommSemiring R] :
    skewSchurPoly e R (ofPartition (Nat.Partition.ones 1)) (ofPartition
    (Nat.Partition.singletonSecondRow 1)) = schurPoly (Fin e) R (_root_.Nat.Partition.indiscrete 2)
    + schurPoly (Fin e) R (Nat.Partition.ones 2) := by
  have hk : hook21.card - box1.card = 2 := by simp [hook21, box1]
  rw [skewSchurPoly_eq_sum_natCard_lrTableau_smul_diagramSchurPoly
      ofPartition_ones_one_le_singletonSecondRow_one e,
    sum_partition_of_eq_two hk
      (fun μ ↦ (Nat.card (LRTableau box1 hook21 μ) : R) • diagramSchurPoly e R μ),
    lr_counts_hook21_box1.1, lr_counts_hook21_box1.2, Nat.cast_one, one_smul, one_smul,
    schurPoly_eq_rename, rename_diagramSchurPoly, schurPoly_eq_rename, rename_diagramSchurPoly]

/-- Over any nontrivial commutative semiring `R` and in `e ≥ 1` variables,
`s_{(2, 1) / (1)} ≠ 0`. -/
theorem skewSchurPoly_ones_one_singletonSecondRow_one_ne_zero {R : Type*} [CommSemiring R]
    [Nontrivial R] {e : ℕ} (he : 1 ≤ e) : skewSchurPoly e R (ofPartition (Nat.Partition.ones 1))
    (ofPartition (Nat.Partition.singletonSecondRow 1)) ≠ 0 := by
  intro hz
  have h0 := eq_of_le_of_aeval_snoc_zero (fun m ↦ skewSchurPoly m R box1 hook21) (fun _ ↦ 0)
    (fun _ ↦ aeval_snoc_zero_skewSchurPoly) (fun _ ↦ map_zero _) he hz
  have h1 := congrArg (eval (fun _ : Fin 1 ↦ (1 : R))) h0
  rw [eval_one_skewSchurPoly, Nat.card_congr (disconnectedTwoBoxEquiv 1), Nat.card_prod,
    Nat.card_fin, mul_one, Nat.cast_one, map_zero] at h1
  exact one_ne_zero h1

/-- Over any nontrivial commutative ring `R` and in `e ≥ 2` variables, `s_{(2, 1) / (1)}` differs
from every straight Schur polynomial `s_μ`. -/
theorem skewSchurPoly_ones_one_singletonSecondRow_one_ne_diagramSchurPoly {R : Type*} [CommRing R]
    [Nontrivial R] {e : ℕ} (he : 2 ≤ e) (μ : YoungDiagram) : skewSchurPoly e R (ofPartition
    (Nat.Partition.ones 1)) (ofPartition (Nat.Partition.singletonSecondRow 1)) ≠ diagramSchurPoly e
    R μ := by
  intro heq
  have hspec := eq_of_le_of_aeval_snoc_zero (fun m ↦ skewSchurPoly m R box1 hook21)
    (fun m ↦ diagramSchurPoly m R μ) (fun _ ↦ aeval_snoc_zero_skewSchurPoly)
    (fun m ↦ aeval_snoc_zero_diagramSchurPoly m μ) he heq
  have hexp := (skewSchurPoly_ones_one_singletonSecondRow_one 2 R).symm.trans hspec
  rw [schurPoly_eq_rename, rename_diagramSchurPoly, schurPoly_eq_rename,
    rename_diagramSchurPoly] at hexp
  have hcard : μ.card = 2 := by
    by_contra hne; let w := rowLenWeight 2 row2
    have hc := congrArg (lcoeff R w) hexp
    have hcol : row2.colLen 0 ≤ 2 :=
      (YoungDiagram.colLen_ofPartition_indiscrete_le_one 2).trans (by decide)
    have hcz : (diagramSchurPoly 2 R col2).coeff w = 0 := by
      refine coeff_diagramSchurPoly_eq_zero_of_sum_lt (k := 1) ?_
      rw [mapDomain_rowLenWeight hcol, YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
        ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst, Finset.sum_range_one,
        Finset.sum_range_one, rowLen_zero_row2]
      exact (YoungDiagram.rowLen_ofPartition_ones_le_one 2 0).trans_lt (by decide)
    have hrow1 : row2.rowLen 1 = 0 :=
      YoungDiagram.rowLen_eq_zero_iff.mpr (YoungDiagram.colLen_ofPartition_indiscrete_le_one 2)
    have hdeg : w.degree = 2 := by
      simp only [w, Finsupp.degree_eq_sum, rowLenWeight_apply, Fin.sum_univ_two, Fin.val_zero,
        Fin.val_one, rowLen_zero_row2, hrow1]
    rw [map_add, lcoeff_apply, lcoeff_apply, lcoeff_apply, coeff_diagramSchurPoly_rowLenWeight hcol,
      hcz, add_zero,
      isHomogeneous_diagramSchurPoly.coeff_eq_zero (hdeg.trans_ne (Ne.symm hne))] at hc
    exact one_ne_zero hc
  let p : (2 : ℕ).Partition := μ.toPartition hcard
  rw [← YoungDiagram.ofPartition_toPartition (μ := μ) hcard] at hexp
  rcases eq_indiscrete_or_ones_of_partition_two p with hp | hp <;>
    change _ = diagramSchurPoly 2 R (ofPartition p) at hexp <;> rw [hp] at hexp
  · have hlt := diagramSchurPoly_eq_zero_iff.mp
      (by simpa using congrArg (· - diagramSchurPoly 2 R row2) hexp : diagramSchurPoly 2 R col2 = 0)
    rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.ones_parts] at hlt
    exact absurd hlt (by decide)
  · have hlt := diagramSchurPoly_eq_zero_iff.mp
      (by simpa using congrArg (· - diagramSchurPoly 2 R col2) hexp : diagramSchurPoly 2 R row2 = 0)
    exact absurd (hlt.trans_le (YoungDiagram.colLen_ofPartition_indiscrete_le_one 2)) (by decide)

/-- Non-vacuity and separation witness: over any nontrivial commutative ring `R` and in `e ≥ 2`
variables, there exist `inner ≤ outer` with `s_{outer / inner} ≠ 0`, `∀ μ, s_{outer / inner} ≠ s_μ`,
and `s_{inner / outer} = 0`. -/
theorem exists_skewSchurPoly_ne_zero_and_forall_ne_diagramSchurPoly {R : Type*} [CommRing R]
    [Nontrivial R] {e : ℕ} (he : 2 ≤ e) : ∃ inner outer : YoungDiagram, inner ≤ outer ∧
    skewSchurPoly e R inner outer ≠ 0 ∧ (∀ μ : YoungDiagram, skewSchurPoly e R inner outer ≠
    diagramSchurPoly e R μ) ∧ skewSchurPoly e R outer inner = 0 := by
  refine ⟨box1, hook21, ofPartition_ones_one_le_singletonSecondRow_one,
    skewSchurPoly_ones_one_singletonSecondRow_one_ne_zero (by omega),
    skewSchurPoly_ones_one_singletonSecondRow_one_ne_diagramSchurPoly he,
    skewSchurPoly_eq_zero_of_not_le fun hle ↦ ?_⟩
  have hcard := card_le_card (YoungDiagram.cells_subset_iff.mpr hle)
  simp [box1, hook21] at hcard

/-- Negative containment witness on `(2) ⊈ (1, 1)`: the skew Schur polynomial vanishes. -/
theorem skewSchurPoly_ofPartition_indiscrete_two_ones_two (e : ℕ) (R : Type*) [CommSemiring R] :
    skewSchurPoly e R (ofPartition (_root_.Nat.Partition.indiscrete 2)) (ofPartition
    (Nat.Partition.ones 2)) = 0 :=
  skewSchurPoly_eq_zero_of_not_le fun hle ↦ by
    have := YoungDiagram.rowLen_le_of_le hle 0
    have := YoungDiagram.rowLen_ofPartition_ones_le_one 2 0
    have h2 : (ofPartition (_root_.Nat.Partition.indiscrete 2)).rowLen 0 = 2 := rowLen_zero_row2
    omega

/-- Stable skew Schur vanishing on the incomparable pair `(2) ⊈ (1, 1)`. -/
theorem stableSkewSchur_ofPartition_indiscrete_two_ones_two (R : Type*) [CommSemiring R] :
    stableSkewSchur R (ofPartition (_root_.Nat.Partition.indiscrete 2)) (ofPartition
    (Nat.Partition.ones 2)) = 0 :=
  stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext <| by
    simp [skewSchurPoly_ofPartition_indiscrete_two_ones_two]
end Witnesses
end TauCeti

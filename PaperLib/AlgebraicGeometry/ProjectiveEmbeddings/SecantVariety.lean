module

public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.LinearProjection
public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.RationalNormalCurve
public import PaperLib.RingTheory.Jacobian.PolyImageDim
public import PaperLib.RingTheory.Jacobian.ZariskiTangent

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.FiniteStability
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Projective Secant Varieties, Affine Cones, Dimension, and Terracini's Lemma

This module develops affine cones, projective Zariski closures, Krull-theoretic affine cone and
projective dimensions, higher projective secant varieties, affine and projective Zariski tangent
spaces with `LinearEquiv` equivariance, Terracini's lemma (both supremum and Zariski-open orbit
forms), expected secant dimension upper bounds, non-defectivity and Chiantini--Ciliberto
defectivity criteria, and concrete non-defective and defective witnesses over `ℚ`.

## Main declarations

- `Projectivization.affineCone`, `Projectivization.IsNondegenerate`,
  `Projectivization.affineCone_secantLocus_eq_range_sum`,
  `Projectivization.affineCone_image_map_linearEquiv`,
  `Projectivization.secantLocus_image_map_linearEquiv`: affine cone over a projective subset,
  projective nondegeneracy, `k`-fold sum description of the `k`-secant affine cone, and linear
  equivariance over division rings.
- `Projectivization.projZariskiClosure`, `Projectivization.affineConeDim`,
  `Projectivization.projDim`, `Projectivization.secantVariety`,
  `Projectivization.expectedSecantDim`, `Projectivization.HasExpectedSecantDim`,
  `Projectivization.IsSecantDefective`, `Projectivization.secantDefect`,
  `Projectivization.IsDefective`: projective Zariski closure, Krull-theoretic cone and projective
  dimensions, higher secant varieties, expected secant dimensions, and secant defectivity.
- `Projectivization.affineTangentSpace`, `Projectivization.projTangentSpace`,
  `Projectivization.IsSmoothPoint`, `Projectivization.rep_mem_affineTangentSpace`,
  `Projectivization.affineTangentSpace_image_map_linearEquiv`,
  `Projectivization.isSmoothPoint_image_map_linearEquiv`: affine and projective cone tangent
  spaces, smoothness, radial containment, and `LinearEquiv` equivariance.
- `Projectivization.paramAffineTangentSubspace`, `Projectivization.secantConeMap`,
  `Projectivization.terracini_affineConeDim_eq_sSup`, `Projectivization.terracini_projDim_eq_sSup`,
  `Projectivization.iSup_paramAffineTangentSubspace_le_affineTangentSpace`,
  `Projectivization.iSup_paramAffineTangentSubspace_eq_affineTangentSpace_of_isSmoothPoint`:
  parameterized cone tangent spaces and Terracini's lemma in characteristic zero.
- `Projectivization.projDim_secantVariety_le_expectedSecantDim`,
  `Projectivization.hasExpectedSecantDim_of_iSupIndep_paramAffineTangentSubspace`,
  `Projectivization.hasExpectedSecantDim_of_iSup_paramAffineTangentSubspace_eq_top`,
  `Projectivization.affineConeDim_secantVariety_le_of_forall_eval_ne_zero`,
  `Projectivization.affineConeDim_secantVariety_eq_of_forall_eval_ne_zero`,
  `Projectivization.projDim_secantVariety_eq_of_forall_eval_ne_zero`,
  `Projectivization.finrank_iSup_le_of_finrank_inf_ge_two`,
  `Projectivization.two_le_finrank_affineTangentSpace_inf_range_rnc`,
  `Projectivization.isSecantDefective_of_ne_zero_forall_exists_subspace_inf_ge_two`,
  `Projectivization.isSecantDefective_of_forall_exists_subspace_inf_ge_two`:
  expected secant dimension upper bound, non-defectivity criteria, Zariski-open Terracini
  dimension formulas, and the Chiantini--Ciliberto defectivity criterion.
- `Projectivization.hasExpectedSecantDim_rationalNormalConic_rat`,
  `Projectivization.isSecantDefective_veroneseSurface_rat`: concrete non-defective and defective
  witnesses over `ℚ`.
-/

public section

open Function MvPolynomial Matrix
open scoped LinearAlgebra.Projectivization

namespace Projectivization

private lemma eval_aeval_eq_eval {R σ ι : Type*} [CommSemiring R] (p : ι → MvPolynomial σ R)
    (f : MvPolynomial ι R) (x : σ → R) :
    eval x (aeval p f) = eval (fun i ↦ eval x (p i)) f := by
  simpa [AlgHom.comp_apply, aeval_eq_eval] using AlgHom.congr_fun (comp_aeval p (aeval x)) f

private lemma pderiv_rename_of_notMem_range {R α β : Type*} [CommSemiring R]
    {f : α → β} {b : β} (hb : b ∉ Set.range f) (g : MvPolynomial α R) :
    pderiv b (rename f g) = 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X _ k ih =>
    have hne : f k ≠ b := fun h ↦ hb ⟨k, h⟩
    simp [map_mul, rename_X, ih, pderiv_X, hne]

/-! ### Affine cones, secant loci, and linear equivariance -/

section AffineConeAndSecantLocus
variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The affine cone over `X ⊆ ℙ K V`: `0` together with all nonzero lifts of points in `X`. -/
def affineCone (X : Set (ℙ K V)) : Set V := {v : V | v = 0 ∨ ∃ hv : v ≠ 0, mk K v hv ∈ X}

/-- Definitional unfolding of `Projectivization.affineCone`. -/
theorem affineCone_def (X : Set (ℙ K V)) :
    affineCone X = {v : V | v = 0 ∨ ∃ hv : v ≠ 0, mk K v hv ∈ X} := by rfl

/-- Membership characterization for `Projectivization.affineCone`. -/
@[grind =]
theorem mem_affineCone_iff {X : Set (ℙ K V)} {v : V} :
    v ∈ affineCone X ↔ v = 0 ∨ ∃ hv : v ≠ 0, mk K v hv ∈ X := Iff.rfl

/-- `0` belongs to `affineCone X` for every subset `X ⊆ ℙ K V`. -/
@[simp] theorem zero_mem_affineCone (X : Set (ℙ K V)) : (0 : V) ∈ affineCone X := Or.inl rfl

/-- For nonzero `v : V`, `v ∈ affineCone X ↔ mk K v hv ∈ X`. -/
theorem mem_affineCone_iff_mk_mem {X : Set (ℙ K V)} {v : V} (hv : v ≠ 0) :
    v ∈ affineCone X ↔ mk K v hv ∈ X :=
  ⟨fun h ↦ h.elim (fun h0 ↦ (hv h0).elim) fun ⟨_, hx⟩ ↦ hx, fun h ↦ Or.inr ⟨hv, h⟩⟩

/-- A point representative `x.rep` lies in `affineCone X` iff `x ∈ X`. -/
@[simp] theorem rep_mem_affineCone_iff {X : Set (ℙ K V)} {x : ℙ K V} :
    x.rep ∈ affineCone X ↔ x ∈ X := by rw [mem_affineCone_iff_mk_mem x.rep_ne_zero, mk_rep]

/-- `affineCone X` is closed under scalar multiplication. -/
theorem smul_mem_affineCone {X : Set (ℙ K V)} {v : V} (c : K) (hv : v ∈ affineCone X) :
    c • v ∈ affineCone X := by
  by_cases hcv : c • v = 0
  · exact hcv ▸ zero_mem_affineCone X
  · have hv0 : v ≠ 0 := fun h ↦ hcv (by simp [h])
    refine (mem_affineCone_iff_mk_mem hcv).mpr ?_
    rw [show mk K (c • v) hcv = mk K v hv0 from (mk_eq_mk_iff' K _ _ _ _).mpr ⟨c, rfl⟩]
    exact (mem_affineCone_iff_mk_mem hv0).mp hv

/-- `affineCone` is monotone. -/
theorem affineCone_mono {X Y : Set (ℙ K V)} (hXY : X ⊆ Y) : affineCone X ⊆ affineCone Y := by
  rintro v (rfl | ⟨hv, hx⟩); exacts [zero_mem_affineCone Y, Or.inr ⟨hv, hXY hx⟩]

/-- `affineCone` is injective. -/
theorem affineCone_injective : Injective (affineCone : Set (ℙ K V) → Set V) := fun _ _ h ↦ by
  ext x; rw [← rep_mem_affineCone_iff, h, rep_mem_affineCone_iff]

/-- The affine cone of the empty projective set is `{0}`. -/
@[simp] theorem affineCone_empty : affineCone (∅ : Set (ℙ K V)) = {0} := by
  ext v; simp [mem_affineCone_iff]

/-- `X ⊆ ℙ K V` is nondegenerate if `Subspace.span X = ⊤`. -/
def IsNondegenerate (X : Set (ℙ K V)) : Prop := Subspace.span X = ⊤

/-- Definitional unfolding of `Projectivization.IsNondegenerate`. -/
theorem isNondegenerate_def (X : Set (ℙ K V)) : IsNondegenerate X ↔ Subspace.span X = ⊤ := Iff.rfl

/-- `affineCone (secantLocus k X)` consists of all `k`-fold sums of vectors in `affineCone X`. -/
theorem affineCone_secantLocus_eq_range_sum (k : ℕ) (X : Set (ℙ K V)) :
    affineCone (secantLocus k X) =
      {w : V | ∃ v : Fin k → V, (∀ r, v r ∈ affineCone X) ∧ w = ∑ r, v r} := by
  classical
  ext w; constructor
  · rintro (rfl | ⟨hw, hsec⟩)
    · exact ⟨0, fun _ ↦ zero_mem_affineCone X, by simp⟩
    · obtain ⟨S, hSX, hcard, hmem⟩ := mem_secantLocus_iff.mp hsec
      rw [Subspace.span_eq_projectivization_iSup, Submodule.mem_projectivization_iff_submodule_le,
        submodule_mk, Submodule.span_singleton_le_iff_mem, iSup_subtype',
        Submodule.mem_iSup_iff_exists_finsupp] at hmem
      obtain ⟨f, hf_mem, rfl⟩ := hmem
      let emb : S ↪ Fin k := (Fintype.equivFin S).toEmbedding.trans
        (Fin.castLEEmb (by simpa [Fintype.card_coe] using hcard))
      let v : Fin k → V := fun r ↦ if hr : r ∈ Set.range emb then f (Classical.choose hr) else 0
      refine ⟨v, fun r ↦ ?_, ?_⟩
      · by_cases hr : r ∈ Set.range emb
        · simp only [v, hr, ↓reduceDIte]
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
            ((Classical.choose hr).val.submodule_eq ▸ hf_mem (Classical.choose hr))
          exact hc ▸ smul_mem_affineCone c
            (rep_mem_affineCone_iff.mpr (hSX (Classical.choose hr).property))
        · simp only [v, hr, ↓reduceDIte]; exact zero_mem_affineCone X
      · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        have hsum : ∑ r : Fin k, v r = ∑ r ∈ Finset.univ.image emb, v r :=
          (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ by
            have hnot : r ∉ Set.range emb := by simpa using hr
            simp only [v, hnot, ↓reduceDIte]).symm
        rw [hsum, Finset.sum_image (fun _ _ _ _ h ↦ emb.injective h)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hp : emb p ∈ Set.range emb := ⟨p, rfl⟩
        simp only [v, hp, ↓reduceDIte]
        exact congrArg f (emb.injective (Classical.choose_spec hp)).symm
  · rintro ⟨v, hv, rfl⟩
    by_cases hw : (∑ r : Fin k, v r) = 0
    · exact hw ▸ zero_mem_affineCone _
    · refine (mem_affineCone_iff_mk_mem hw).mpr (mem_secantLocus_iff.mpr ?_)
      let I := Finset.univ.filter fun r : Fin k ↦ v r ≠ 0
      have hI_ne : ∀ r : I, v r.val ≠ 0 := fun r ↦ (Finset.mem_filter.mp r.property).2
      refine ⟨I.attach.image fun r ↦ mk K (v r.val) (hI_ne r), fun p hp ↦ ?_,
        (Finset.card_image_le.trans (by simp [I])).trans
          ((Finset.card_le_univ I).trans (by simp)), ?_⟩
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
        exact (mem_affineCone_iff_mk_mem (hI_ne r)).mp (hv r.val)
      · rw [Subspace.span_eq_projectivization_iSup, Submodule.mem_projectivization_iff_submodule_le,
          submodule_mk, Submodule.span_singleton_le_iff_mem]
        refine Submodule.sum_mem _ fun r _ ↦ ?_
        by_cases hvr : v r = 0
        · rw [hvr]; exact Submodule.zero_mem _
        · exact Submodule.mem_iSup_of_mem (mk K (v r) hvr) (Submodule.mem_iSup_of_mem
            (Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hvr⟩⟩, Finset.mem_attach _ _, rfl⟩))
            (by rw [submodule_mk]; exact Submodule.subset_span rfl))

private lemma map_linearEquiv_injective (e : V ≃ₗ[K] W) :
    Injective (Projectivization.map e.toLinearMap e.injective) := fun a b hab ↦ by
  rw [← a.mk_rep, ← b.mk_rep, map_mk, map_mk, mk_eq_mk_iff'] at hab
  obtain ⟨c, hc⟩ := hab; rw [← a.mk_rep, ← b.mk_rep, mk_eq_mk_iff']
  exact ⟨c, e.injective (by simpa [map_smul] using hc)⟩

/-- A linear equivalence transports `affineCone` via image. -/
theorem affineCone_image_map_linearEquiv (e : V ≃ₗ[K] W) (X : Set (ℙ K V)) :
    affineCone (Projectivization.map e.toLinearMap e.injective '' X) = e '' affineCone X := by
  ext w; constructor
  · rintro (rfl | ⟨hw, x, hx, hmap⟩)
    · exact ⟨0, zero_mem_affineCone X, map_zero e⟩
    · refine ⟨e.symm w, (mem_affineCone_iff_mk_mem (by simpa using hw)).mpr ?_,
        e.apply_symm_apply w⟩
      exact map_linearEquiv_injective e ((by rw [map_mk]; simp :
        Projectivization.map e.toLinearMap e.injective (mk K (e.symm w) (by simpa using hw)) =
          mk K w hw).trans hmap.symm) ▸ hx
  · rintro ⟨v, rfl | ⟨hv0, hxv⟩, rfl⟩
    · simp
    · exact (mem_affineCone_iff_mk_mem (by simpa using hv0)).mpr
        ⟨mk K v hv0, hxv, by rw [map_mk]; rfl⟩

/-- A linear equivalence commutes with `secantLocus`. -/
theorem secantLocus_image_map_linearEquiv (e : V ≃ₗ[K] W) (k : ℕ) (X : Set (ℙ K V)) :
    secantLocus k (Projectivization.map e.toLinearMap e.injective '' X) =
      Projectivization.map e.toLinearMap e.injective '' secantLocus k X := by
  apply affineCone_injective
  rw [affineCone_image_map_linearEquiv, affineCone_secantLocus_eq_range_sum,
    affineCone_secantLocus_eq_range_sum, affineCone_image_map_linearEquiv]
  ext w; constructor
  · rintro ⟨v, hv, rfl⟩; choose u hu heu using hv
    exact ⟨∑ r, u r, ⟨u, hu, rfl⟩, by rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ heu r⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨fun r ↦ e (u r), fun r ↦ ⟨u r, hu r, rfl⟩, map_sum e u _⟩

end AffineConeAndSecantLocus

/-! ### Projective Zariski closures, Krull dimension, secant varieties, and tangent spaces -/

section ProjectiveVarietiesAndSecants
variable {K ι : Type*} [Field K]

private lemma mem_zariskiClosure_of_poly {S T : Set (ι → K)} {p : ι → MvPolynomial ι K}
    {f : (ι → K) → (ι → K)} (hf : ∀ y i, aeval y (p i) = f y i)
    (hmap : ∀ y ∈ S, f y ∈ MvPolynomial.zariskiClosure K T)
    {v : ι → K} (hv : v ∈ MvPolynomial.zariskiClosure K S) :
    f v ∈ MvPolynomial.zariskiClosure K T := by
  have h := MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image p S ⟨v, hv, rfl⟩
  have hfeq : (fun y : ι → K ↦ fun i : ι ↦ aeval y (p i)) = f := _root_.funext fun y ↦
    _root_.funext (hf y)
  rw [hfeq] at h
  exact ((MvPolynomial.zariskiClosure K).closure_min (by rintro _ ⟨y, hy, rfl⟩; exact hmap y hy)
    ((MvPolynomial.zariskiClosure K).isClosed_closure T)) h

private lemma smul_mem_zariskiClosure_affineCone {X : Set (ℙ K (ι → K))} {v : ι → K}
    (c : K) (hv : v ∈ MvPolynomial.zariskiClosure K (affineCone X)) :
    c • v ∈ MvPolynomial.zariskiClosure K (affineCone X) :=
  mem_zariskiClosure_of_poly (p := fun i ↦ C c * MvPolynomial.X i) (f := (c • ·))
    (fun _ _ ↦ by simp) (fun _ hy ↦ (MvPolynomial.zariskiClosure K).le_closure _
      (smul_mem_affineCone c hy)) hv

/-- Projective Zariski closure of `X ⊆ ℙ K (ι → K)`. -/
def projZariskiClosure (X : Set (ℙ K (ι → K))) : Set (ℙ K (ι → K)) :=
  {x : ℙ K (ι → K) | x.rep ∈ MvPolynomial.zariskiClosure K (affineCone X)}

/-- Definitional unfolding of `Projectivization.projZariskiClosure`. -/
theorem projZariskiClosure_def (X : Set (ℙ K (ι → K))) :
    projZariskiClosure X = {x | x.rep ∈ MvPolynomial.zariskiClosure K (affineCone X)} := by rfl

/-- Membership in `projZariskiClosure X` is independent of the nonzero representative `v`. -/
theorem mk_mem_projZariskiClosure_iff {X : Set (ℙ K (ι → K))} {v : ι → K} (hv : v ≠ 0) :
    mk K v hv ∈ projZariskiClosure X ↔ v ∈ MvPolynomial.zariskiClosure K (affineCone X) := by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).mp (mk_rep (mk K v hv))
  have hc0 : c ≠ 0 := fun h ↦ (mk K v hv).rep_ne_zero (by rw [← hc, h, zero_smul])
  exact ⟨fun h ↦ (by rw [← hc, inv_smul_smul₀ hc0] : v = c⁻¹ • (mk K v hv).rep) ▸
      smul_mem_zariskiClosure_affineCone c⁻¹ h,
    fun h ↦ show (mk K v hv).rep ∈ _ from hc ▸ smul_mem_zariskiClosure_affineCone c h⟩

/-- `X ⊆ projZariskiClosure X`. -/
theorem subset_projZariskiClosure (X : Set (ℙ K (ι → K))) : X ⊆ projZariskiClosure X := fun _ hx ↦
  (MvPolynomial.zariskiClosure K).le_closure _ (rep_mem_affineCone_iff.mpr hx)

/-- `projZariskiClosure` is monotone. -/
theorem projZariskiClosure_mono {X Y : Set (ℙ K (ι → K))} (hXY : X ⊆ Y) :
    projZariskiClosure X ⊆ projZariskiClosure Y := fun _ hx ↦
  (MvPolynomial.zariskiClosure K).monotone (affineCone_mono hXY) hx

/-- The affine cone of `projZariskiClosure X` equals the affine Zariski closure
of `affineCone X`. -/
@[simp] theorem affineCone_projZariskiClosure (X : Set (ℙ K (ι → K))) :
    affineCone (projZariskiClosure X) = MvPolynomial.zariskiClosure K (affineCone X) := by
  ext v; by_cases hv : v = 0
  · subst hv; simp [(MvPolynomial.zariskiClosure K).le_closure _ (zero_mem_affineCone X)]
  · rw [mem_affineCone_iff_mk_mem hv, mk_mem_projZariskiClosure_iff hv]

/-- `projZariskiClosure` is idempotent. -/
@[simp] theorem projZariskiClosure_idem (X : Set (ℙ K (ι → K))) :
    projZariskiClosure (projZariskiClosure X) = projZariskiClosure X :=
  affineCone_injective (by simp)

/-- The vanishing ideal of `affineCone (projZariskiClosure X)` equals that of `affineCone X`. -/
theorem vanishingIdeal_affineCone_projZariskiClosure (X : Set (ℙ K (ι → K))) :
    MvPolynomial.vanishingIdeal K (affineCone (projZariskiClosure X)) =
      MvPolynomial.vanishingIdeal K (affineCone X) := by
  rw [affineCone_projZariskiClosure, MvPolynomial.vanishingIdeal_zariskiClosure]

/-- The projective Zariski closure of `∅` is `∅`. -/
@[simp] theorem projZariskiClosure_empty : projZariskiClosure (∅ : Set (ℙ K (ι → K))) = ∅ := by
  apply affineCone_injective; rw [affineCone_projZariskiClosure, affineCone_empty]
  refine le_antisymm (fun v hv ↦ ?_) ((MvPolynomial.zariskiClosure K).le_closure _)
  ext i; simpa using MvPolynomial.mem_zariskiClosure_iff.mp hv (MvPolynomial.X i) (by simp)

variable (K) in
/-- Affine cone Krull dimension `dim (K[X_ι] / I(C(X)))` as a natural number. -/
noncomputable def affineConeDim (X : Set (ℙ K (ι → K))) : ℕ :=
  ((ringKrullDim (MvPolynomial ι K ⧸ MvPolynomial.vanishingIdeal K (affineCone X))).unbotD 0).toNat

variable (K) in
/-- Projective dimension `affineConeDim K X - 1` of `X ⊆ ℙ K (ι → K)`. -/
noncomputable def projDim (X : Set (ℙ K (ι → K))) : ℕ := affineConeDim K X - 1

/-- Definitional unfolding of `Projectivization.affineConeDim`. -/
theorem affineConeDim_def (X : Set (ℙ K (ι → K))) : affineConeDim K X =
    ((ringKrullDim (MvPolynomial ι K ⧸
      MvPolynomial.vanishingIdeal K (affineCone X))).unbotD 0).toNat := by rfl

/-- Definitional unfolding of `Projectivization.projDim`. -/
theorem projDim_def (X : Set (ℙ K (ι → K))) : projDim K X = affineConeDim K X - 1 := by rfl

/-- `affineConeDim` is invariant under projective Zariski closure. -/
@[simp] theorem affineConeDim_projZariskiClosure (X : Set (ℙ K (ι → K))) :
    affineConeDim K (projZariskiClosure X) = affineConeDim K X := by
  rw [affineConeDim_def, affineConeDim_def, vanishingIdeal_affineCone_projZariskiClosure]

/-- `projDim` is invariant under projective Zariski closure. -/
@[simp] theorem projDim_projZariskiClosure (X : Set (ℙ K (ι → K))) :
    projDim K (projZariskiClosure X) = projDim K X := by simp [projDim_def]

/-- For finite `ι`, `ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K (affineCone X))` equals
`(affineConeDim K X : WithBot ℕ∞)` exactly (neither `⊥` nor `⊤`). -/
theorem ringKrullDim_quotient_vanishingIdeal_affineCone [Finite ι] (X : Set (ℙ K (ι → K))) :
    ringKrullDim (MvPolynomial ι K ⧸ MvPolynomial.vanishingIdeal K (affineCone X)) =
      (affineConeDim K X : WithBot ℕ∞) := by
  have : Fintype ι := Fintype.ofFinite ι
  let I := MvPolynomial.vanishingIdeal K (affineCone X)
  have : Nontrivial (MvPolynomial ι K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦ by
    simpa using MvPolynomial.mem_vanishingIdeal_iff.mp (h.symm ▸ Submodule.mem_top : (1 : _) ∈ I)
      0 (zero_mem_affineCone X)
  have : Algebra.FiniteType K (MvPolynomial ι K ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  have : FiniteRingKrullDim (MvPolynomial ι K ⧸ I) := TauCeti.finiteRingKrullDim_of_finiteType K _
  cases hd : ringKrullDim (MvPolynomial ι K ⧸ I) with
  | bot => exact (ringKrullDim_ne_bot (R := MvPolynomial ι K ⧸ I) hd).elim
  | coe a => cases a with
    | top => exact (ringKrullDim_ne_top (R := MvPolynomial ι K ⧸ I) hd).elim
    | coe n => simp [affineConeDim_def, I, hd]

/-- Over an infinite field `K`, every nonempty `X ⊆ ℙ K (ι → K)` has `1 ≤ affineConeDim K X`. -/
theorem one_le_affineConeDim_of_nonempty [Infinite K] [Finite ι] {X : Set (ℙ K (ι → K))}
    (hX : X.Nonempty) : 1 ≤ affineConeDim K X := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp x.rep_ne_zero; simp only [Pi.zero_apply] at hi₀
  let φ : MvPolynomial ι K →ₐ[K] MvPolynomial Unit K :=
    MvPolynomial.aeval fun i ↦ C (x.rep i) * MvPolynomial.X ()
  have hsurj : Surjective φ := fun P ↦
    ⟨aeval (fun _ : Unit ↦ C (x.rep i₀)⁻¹ * MvPolynomial.X i₀) P, by
      have hc := AlgHom.congr_fun
        (comp_aeval (fun _ : Unit ↦ C (x.rep i₀)⁻¹ * MvPolynomial.X i₀) φ) P
      rwa [AlgHom.comp_apply, show (fun _ : Unit ↦ φ (C (x.rep i₀)⁻¹ * MvPolynomial.X i₀)) =
          MvPolynomial.X from _root_.funext fun ⟨⟩ ↦ by
            simp [φ, MvPolynomial.algebraMap_eq, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hi₀],
        aeval_X_left] at hc⟩
  have hle : MvPolynomial.vanishingIdeal K (affineCone X) ≤ RingHom.ker φ.toRingHom := fun f hf ↦ by
    change φ f = 0; refine MvPolynomial.funext fun c ↦ ?_
    have h := AlgHom.congr_fun
      (comp_aeval (fun i : ι ↦ C (x.rep i) * MvPolynomial.X ()) (aeval c)) f
    have hfun : (fun i : ι ↦ x.rep i * c ()) = c () • x.rep := by ext i; simp [mul_comm]
    rw [map_zero, show eval c (φ f) = eval (c () • x.rep) f by
      simpa [φ, AlgHom.comp_apply, aeval_eq_eval, hfun] using h]
    exact MvPolynomial.mem_vanishingIdeal_iff.mp hf _
      (smul_mem_affineCone (c ()) (rep_mem_affineCone_iff.mpr hx))
  have hdim := ringKrullDim_le_of_surjective (Ideal.Quotient.lift _ φ.toRingHom hle)
    fun P ↦ by obtain ⟨f, rfl⟩ := hsurj P; exact ⟨Ideal.Quotient.mk _ f, rfl⟩
  rw [ringKrullDim_quotient_vanishingIdeal_affineCone,
    TauCeti.ringKrullDim_eq_toNat_trdeg K (MvPolynomial Unit K),
    MvPolynomial.trdeg_of_isDomain] at hdim
  simpa using hdim

/-- Over an infinite field, `projDim K X + 1 = affineConeDim K X` for nonempty `X`. -/
theorem projDim_add_one_eq_affineConeDim [Infinite K] [Finite ι] {X : Set (ℙ K (ι → K))}
    (hX : X.Nonempty) : projDim K X + 1 = affineConeDim K X :=
  Nat.sub_add_cancel (one_le_affineConeDim_of_nonempty hX)

/-- `affineConeDim K X ≤ Fintype.card ι`. -/
theorem affineConeDim_le_card [Fintype ι] (X : Set (ℙ K (ι → K))) :
    affineConeDim K X ≤ Fintype.card ι := by
  have h1 := ringKrullDim_quotient_le (MvPolynomial.vanishingIdeal K (affineCone X))
  rw [ringKrullDim_quotient_vanishingIdeal_affineCone,
    TauCeti.ringKrullDim_eq_toNat_trdeg K (MvPolynomial ι K),
    MvPolynomial.trdeg_of_isDomain] at h1
  simpa using h1

/-- `projDim K X ≤ Fintype.card ι - 1`. -/
theorem projDim_le_card_sub_one [Fintype ι] (X : Set (ℙ K (ι → K))) :
    projDim K X ≤ Fintype.card ι - 1 := Nat.sub_le_sub_right (affineConeDim_le_card X) 1

/-- `affineConeDim` is monotone in `X`. -/
theorem affineConeDim_mono [Finite ι] {X Y : Set (ℙ K (ι → K))} (hXY : X ⊆ Y) :
    affineConeDim K X ≤ affineConeDim K Y := by
  have hdim := ringKrullDim_le_of_surjective _
    (Ideal.Quotient.factor_surjective
      (MvPolynomial.vanishingIdeal_anti_mono (k := K) (affineCone_mono hXY)))
  rw [ringKrullDim_quotient_vanishingIdeal_affineCone,
    ringKrullDim_quotient_vanishingIdeal_affineCone] at hdim
  exact_mod_cast hdim

/-- `projDim` is monotone in `X`. -/
theorem projDim_mono [Finite ι] {X Y : Set (ℙ K (ι → K))} (hXY : X ⊆ Y) :
    projDim K X ≤ projDim K Y := Nat.sub_le_sub_right (affineConeDim_mono hXY) 1

/-- The affine cone dimension of `∅` is `0`. -/
@[simp] theorem affineConeDim_empty [Finite ι] :
    affineConeDim K (∅ : Set (ℙ K (ι → K))) = 0 := by
  have hker : MvPolynomial.vanishingIdeal K (affineCone (∅ : Set (ℙ K (ι → K)))) =
      RingHom.ker (aeval (0 : ι → K) : MvPolynomial ι K →ₐ[K] K).toRingHom := by
    ext f; simp [aeval_eq_eval]
  let eqv := (Ideal.quotientEquivAlgOfEq K hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := (aeval (0 : ι → K) : MvPolynomial ι K →ₐ[K] K))
      fun c ↦ ⟨C c, by simp⟩)
  have hdim : ringKrullDim (MvPolynomial ι K ⧸
      MvPolynomial.vanishingIdeal K (affineCone (∅ : Set (ℙ K (ι → K))))) = 0 := by
    rw [ringKrullDim_eq_of_ringEquiv eqv.toRingEquiv,
      ringKrullDim_eq_zero_of_isField (Field.toIsField K)]
  rw [ringKrullDim_quotient_vanishingIdeal_affineCone] at hdim
  exact_mod_cast hdim

/-- The projective dimension of `∅` is `0`. -/
@[simp] theorem projDim_empty [Finite ι] : projDim K (∅ : Set (ℙ K (ι → K))) = 0 := by
  simp [projDim_def]

/-- The `k`-th projective secant variety `σ_k(X) = projZariskiClosure (secantLocus k X)`. -/
def secantVariety (k : ℕ) (X : Set (ℙ K (ι → K))) : Set (ℙ K (ι → K)) :=
  projZariskiClosure (secantLocus k X)

/-- Definitional unfolding of `Projectivization.secantVariety`. -/
theorem secantVariety_def (k : ℕ) (X : Set (ℙ K (ι → K))) :
    secantVariety k X = projZariskiClosure (secantLocus k X) := by rfl

/-- The `0`-th secant variety is empty. -/
@[simp] theorem secantVariety_zero (X : Set (ℙ K (ι → K))) : secantVariety 0 X = ∅ := by
  simp [secantVariety_def]

/-- The `1`-st secant variety is `projZariskiClosure X`. -/
@[simp] theorem secantVariety_one (X : Set (ℙ K (ι → K))) :
    secantVariety 1 X = projZariskiClosure X := by simp [secantVariety_def]

/-- `secantVariety` is monotone in `k`. -/
theorem secantVariety_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (X : Set (ℙ K (ι → K))) :
    secantVariety k₁ X ⊆ secantVariety k₂ X := projZariskiClosure_mono (secantLocus_mono_left hk X)

/-- `secantVariety` is monotone in `X`. -/
theorem secantVariety_mono_right (k : ℕ) {X Y : Set (ℙ K (ι → K))} (hXY : X ⊆ Y) :
    secantVariety k X ⊆ secantVariety k Y := projZariskiClosure_mono (secantLocus_mono_right k hXY)

/-- For `1 ≤ k`, `X ⊆ secantVariety k X`. -/
theorem subset_secantVariety {k : ℕ} (hk : 1 ≤ k) (X : Set (ℙ K (ι → K))) :
    X ⊆ secantVariety k X :=
  (subset_projZariskiClosure X).trans ((secantVariety_one X) ▸ secantVariety_mono_left hk X)

/-- Expected dimension `min (k * d + k - 1) N` of `σ_k(X)` for `X^d ⊆ ℙ^N`. -/
def expectedSecantDim (N d k : ℕ) : ℕ := min (k * d + k - 1) N

/-- Definitional unfolding of `Projectivization.expectedSecantDim`. -/
theorem expectedSecantDim_def (N d k : ℕ) : expectedSecantDim N d k = min (k * d + k - 1) N := by
  rfl

variable (K) in
/-- `X` has expected `k`-secant dimension. -/
def HasExpectedSecantDim [Fintype ι] (k : ℕ) (X : Set (ℙ K (ι → K))) : Prop :=
  projDim K (secantVariety k X) = expectedSecantDim (Fintype.card ι - 1) (projDim K X) k

theorem hasExpectedSecantDim_def [Fintype ι] (k : ℕ) (X : Set (ℙ K (ι → K))) :
    HasExpectedSecantDim K k X ↔
      projDim K (secantVariety k X) = expectedSecantDim (Fintype.card ι - 1) (projDim K X) k := by
  rfl

variable (K) in
/-- `X` is `k`-secant defective. -/
def IsSecantDefective [Fintype ι] (k : ℕ) (X : Set (ℙ K (ι → K))) : Prop :=
  projDim K (secantVariety k X) < expectedSecantDim (Fintype.card ι - 1) (projDim K X) k

theorem isSecantDefective_def [Fintype ι] (k : ℕ) (X : Set (ℙ K (ι → K))) :
    IsSecantDefective K k X ↔
      projDim K (secantVariety k X) < expectedSecantDim (Fintype.card ι - 1) (projDim K X) k := by
  rfl

variable (K) in
/-- The `k`-secant defect `expectedSecantDim N (projDim X) k - projDim (secantVariety k X)`. -/
noncomputable def secantDefect [Fintype ι] (k : ℕ) (X : Set (ℙ K (ι → K))) : ℕ :=
  expectedSecantDim (Fintype.card ι - 1) (projDim K X) k - projDim K (secantVariety k X)

theorem secantDefect_def [Fintype ι] (k : ℕ) (X : Set (ℙ K (ι → K))) : secantDefect K k X =
    expectedSecantDim (Fintype.card ι - 1) (projDim K X) k - projDim K (secantVariety k X) := by
  rfl

variable (K) in
/-- `X` is defective if it is `k`-secant defective for some `k ≥ 1`. -/
def IsDefective [Fintype ι] (X : Set (ℙ K (ι → K))) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ IsSecantDefective K k X

theorem isDefective_def [Fintype ι] (X : Set (ℙ K (ι → K))) :
    IsDefective K X ↔ ∃ k : ℕ, 1 ≤ k ∧ IsSecantDefective K k X := by rfl

/-- No subset is `0`-secant defective. -/
theorem not_isSecantDefective_zero [Fintype ι] (X : Set (ℙ K (ι → K))) :
    ¬ IsSecantDefective K 0 X := by simp [IsSecantDefective, expectedSecantDim_def]

/-- No subset is `1`-secant defective. -/
theorem not_isSecantDefective_one [Fintype ι] (X : Set (ℙ K (ι → K))) :
    ¬ IsSecantDefective K 1 X := by
  simp [IsSecantDefective, expectedSecantDim_def, min_eq_left (projDim_le_card_sub_one X)]

/-- Affine cone Zariski tangent space of `X ⊆ ℙ K (ι → K)` at `x`. -/
noncomputable def affineTangentSpace [Fintype ι] (X : Set (ℙ K (ι → K))) (x : ℙ K (ι → K)) :
    Submodule K (ι → K) :=
  MvPolynomial.zariskiTangentSubspace
    (fun f : MvPolynomial.vanishingIdeal K (affineCone X) ↦ f.val) x.rep

/-- Definitional unfolding of `Projectivization.affineTangentSpace`. -/
theorem affineTangentSpace_def [Fintype ι] (X : Set (ℙ K (ι → K))) (x : ℙ K (ι → K)) :
    affineTangentSpace X x = MvPolynomial.zariskiTangentSubspace
      (fun f : MvPolynomial.vanishingIdeal K (affineCone X) ↦ f.val) x.rep := by rfl

/-- Membership characterization for `Projectivization.affineTangentSpace`. -/
theorem mem_affineTangentSpace_iff [Fintype ι] {X : Set (ℙ K (ι → K))} {x : ℙ K (ι → K)}
    {w : ι → K} :
    w ∈ affineTangentSpace X x ↔
      ∀ f ∈ MvPolynomial.vanishingIdeal K (affineCone X),
        ∑ i : ι, eval x.rep (pderiv i f) * w i = 0 := by
  rw [affineTangentSpace_def, MvPolynomial.mem_zariskiTangentSubspace_iff]
  simp only [_root_.funext_iff, mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Pi.zero_apply,
    Subtype.forall]

private lemma linearMap_apply_eq_sum {α β : Type*} [Fintype α] [DecidableEq α]
    (e : (α → K) →ₗ[K] (β → K)) (x : α → K) (i : β) :
    e x i = ∑ j : α, e (Pi.single j 1) i * x j := by
  conv_lhs => rw [show x = ∑ j : α, x j • Pi.single j (1 : K) by ext j; simp [Pi.single_apply]]
  simp [Finset.sum_apply, mul_comm]

private noncomputable def linearEquivAlgHom [Fintype ι] [DecidableEq ι]
    (e : (ι → K) →ₗ[K] (ι → K)) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  aeval fun i : ι ↦ ∑ j : ι, C (e (Pi.single j 1) i) * MvPolynomial.X j

private lemma eval_linearEquivAlgHom [Fintype ι] [DecidableEq ι] (e : (ι → K) →ₗ[K] (ι → K))
    (f : MvPolynomial ι K) (x : ι → K) : eval x (linearEquivAlgHom e f) = eval (e x) f := by
  have h := eval_aeval_eq_eval (fun i : ι ↦ ∑ j : ι, C (e (Pi.single j 1) i) * MvPolynomial.X j) f x
  change eval x (aeval _ f) = eval (e x) f; rw [h]
  exact congrArg (fun g ↦ eval g f) (by ext i; simp [linearMap_apply_eq_sum e x i])

private lemma sum_eval_pderiv_linearEquivAlgHom [Fintype ι] [DecidableEq ι]
    (e : (ι → K) →ₗ[K] (ι → K)) (f : MvPolynomial ι K) (v w : ι → K) :
    ∑ j : ι, eval v (pderiv j (linearEquivAlgHom e f)) * w j =
      ∑ i : ι, eval (e v) (pderiv i f) * e w i := by
  let p : ι → MvPolynomial ι K := fun i ↦ ∑ j : ι, C (e (Pi.single j 1) i) * MvPolynomial.X j
  have hp : (fun i ↦ eval v (p i)) = e v := by ext i; simp [p, linearMap_apply_eq_sum e v i]
  have hpd : ∀ i j, eval v (pderiv j (p i)) = e (Pi.single j 1) i := fun i j ↦ by
    simp [p, pderiv_X, Pi.single_apply]
  simp_rw [show linearEquivAlgHom e f = aeval p f from rfl, eval_pderiv_aeval_eq_sum, hp, hpd,
    Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [linearMap_apply_eq_sum e w i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma linearEquivAlgHom_comp [Fintype ι] [DecidableEq ι] (e₁ e₂ : (ι → K) →ₗ[K] (ι → K)) :
    (linearEquivAlgHom e₂).comp (linearEquivAlgHom e₁) = linearEquivAlgHom (e₁.comp e₂) := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp only [linearEquivAlgHom, AlgHom.comp_apply, aeval_X, map_sum, map_mul, aeval_C,
    MvPolynomial.algebraMap_eq, Finset.mul_sum, LinearMap.comp_apply]
  simp_rw [← mul_assoc]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, linearMap_apply_eq_sum e₁, map_sum (C : K →+* MvPolynomial ι K)]
  exact congrArg (· * MvPolynomial.X k) (Finset.sum_congr rfl fun _ _ ↦ (C_mul ..).symm)

private noncomputable def linearEquivAlgEquiv [Fintype ι] [DecidableEq ι]
    (e : (ι → K) ≃ₗ[K] (ι → K)) : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K := by
  refine AlgEquiv.ofAlgHom (linearEquivAlgHom e.toLinearMap) (linearEquivAlgHom e.symm.toLinearMap)
    ?_ ?_ <;> (rw [linearEquivAlgHom_comp]; ext i; simp [linearEquivAlgHom, Pi.single_apply])

private lemma mem_vanishingIdeal_linearEquivAlgHom_iff [Fintype ι] [DecidableEq ι]
    (e : (ι → K) ≃ₗ[K] (ι → K)) (X : Set (ℙ K (ι → K))) (f : MvPolynomial ι K) :
    linearEquivAlgHom e.toLinearMap f ∈ MvPolynomial.vanishingIdeal K (affineCone X) ↔
      f ∈ MvPolynomial.vanishingIdeal K
        (affineCone (Projectivization.map e.toLinearMap e.injective '' X)) := by
  rw [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.mem_vanishingIdeal_iff,
    affineCone_image_map_linearEquiv]
  exact ⟨by rintro h _ ⟨v, hv, rfl⟩; simpa [aeval_eq_eval, eval_linearEquivAlgHom] using h v hv,
    fun h v hv ↦ by simpa [aeval_eq_eval, eval_linearEquivAlgHom] using h (e v) ⟨v, hv, rfl⟩⟩

/-- `affineTangentSpace X x` is independent of the choice of nonzero representative `v` of `x`. -/
theorem affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq [Fintype ι]
    (X : Set (ℙ K (ι → K))) {x : ℙ K (ι → K)} {v : ι → K} (hv : v ≠ 0) (hmk : mk K v hv = x) :
    affineTangentSpace X x = MvPolynomial.zariskiTangentSubspace
      (fun f : MvPolynomial.vanishingIdeal K (affineCone X) ↦ f.val) v := by
  classical
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).mp (x.mk_rep.trans hmk.symm)
  have hc0 : c ≠ 0 := fun h ↦ x.rep_ne_zero (by rw [← hc, h, zero_smul])
  have hstep : ∀ {u₁ u₂ : ι → K} {a : K}, a ≠ 0 → a • u₁ = u₂ →
      MvPolynomial.zariskiTangentSubspace
        (fun f : MvPolynomial.vanishingIdeal K (affineCone X) ↦ f.val) u₁ ≤
      MvPolynomial.zariskiTangentSubspace
        (fun f : MvPolynomial.vanishingIdeal K (affineCone X) ↦ f.val) u₂ := by
    intro u₁ u₂ a ha hu w hw; have hw' := Submodule.smul_mem _ a⁻¹ hw
    rw [MvPolynomial.mem_zariskiTangentSubspace_iff] at hw' ⊢; ext ⟨f, hf⟩
    have hg : linearEquivAlgHom (a • LinearMap.id) f ∈
        MvPolynomial.vanishingIdeal K (affineCone X) := fun y hy ↦ by
      rw [aeval_eq_eval, eval_linearEquivAlgHom]
      exact MvPolynomial.mem_vanishingIdeal_iff.mp hf (a • y) (smul_mem_affineCone a hy)
    have hch := sum_eval_pderiv_linearEquivAlgHom (a • LinearMap.id) f u₁ (a⁻¹ • w)
    simp only [LinearMap.smul_apply, LinearMap.id_apply, hu, smul_inv_smul₀ ha] at hch
    simpa [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, ← hch] using congrFun hw' ⟨_, hg⟩
  exact le_antisymm (hstep (inv_ne_zero hc0) (by rw [← hc, inv_smul_smul₀ hc0])) (hstep hc0 hc)

/-- `affineTangentSpace` is invariant under projective Zariski closure. -/
@[simp] theorem affineTangentSpace_projZariskiClosure [Fintype ι] (X : Set (ℙ K (ι → K)))
    (x : ℙ K (ι → K)) : affineTangentSpace (projZariskiClosure X) x = affineTangentSpace X x := by
  ext w; simp [mem_affineTangentSpace_iff]

/-- Over an infinite field `K`, for `x ∈ projZariskiClosure X`, `x.rep ∈ affineTangentSpace X x`. -/
theorem rep_mem_affineTangentSpace [Infinite K] [Fintype ι] {X : Set (ℙ K (ι → K))}
    {x : ℙ K (ι → K)} (hx : x ∈ projZariskiClosure X) : x.rep ∈ affineTangentSpace X x := by
  have hzero : x.rep ∈ TauCeti.affineZeroLocus
      (fun f : MvPolynomial.vanishingIdeal K (affineCone X) ↦ f.val) := by
    rw [TauCeti.mem_affineZeroLocus]; rintro ⟨f, hf⟩
    rw [← MvPolynomial.vanishingIdeal_zariskiClosure] at hf
    exact MvPolynomial.mem_vanishingIdeal_iff.mp hf x.rep hx
  rw [affineTangentSpace_def,
    MvPolynomial.mem_zariskiTangentSubspace_iff_forall_dvd_X_sq_taylorLinePoly hzero]
  rintro ⟨f, hf⟩
  rw [show MvPolynomial.taylorLinePoly x.rep x.rep f = 0 from Polynomial.funext fun t ↦ by
    rw [Polynomial.eval_zero, MvPolynomial.eval_taylorLinePoly,
      show x.rep + t • x.rep = (1 + t) • x.rep by rw [add_smul, one_smul]]
    rw [← MvPolynomial.vanishingIdeal_zariskiClosure] at hf
    exact MvPolynomial.mem_vanishingIdeal_iff.mp hf _ (smul_mem_zariskiClosure_affineCone _ hx)]
  exact dvd_zero _

/-- The projective tangent space `𝕋_x X = (affineTangentSpace X x).projectivization`. -/
noncomputable def projTangentSpace [Fintype ι] (X : Set (ℙ K (ι → K))) (x : ℙ K (ι → K)) :
    Subspace K (ι → K) := (affineTangentSpace X x).projectivization

/-- Definitional unfolding of `Projectivization.projTangentSpace`. -/
theorem projTangentSpace_def [Fintype ι] (X : Set (ℙ K (ι → K))) (x : ℙ K (ι → K)) :
    projTangentSpace X x = (affineTangentSpace X x).projectivization := by rfl

/-- `x` is a smooth point of `X` if `x ∈ X` and
`finrank (affineTangentSpace X x) = affineConeDim K X`. -/
def IsSmoothPoint [Fintype ι] (X : Set (ℙ K (ι → K))) (x : ℙ K (ι → K)) : Prop :=
  x ∈ X ∧ Module.finrank K (affineTangentSpace X x) = affineConeDim K X

/-- Definitional unfolding of `Projectivization.IsSmoothPoint`. -/
theorem isSmoothPoint_def [Fintype ι] (X : Set (ℙ K (ι → K))) (x : ℙ K (ι → K)) :
    IsSmoothPoint X x ↔ x ∈ X ∧ Module.finrank K (affineTangentSpace X x) = affineConeDim K X :=
  Iff.rfl

/-- A linear equivalence commutes with `projZariskiClosure`. -/
theorem projZariskiClosure_image_map_linearEquiv [Finite ι] (e : (ι → K) ≃ₗ[K] (ι → K))
    (X : Set (ℙ K (ι → K))) :
    projZariskiClosure (Projectivization.map e.toLinearMap e.injective '' X) =
      Projectivization.map e.toLinearMap e.injective '' projZariskiClosure X :=
  affineCone_injective (by
    rw [affineCone_projZariskiClosure, affineCone_image_map_linearEquiv,
      affineCone_image_map_linearEquiv, affineCone_projZariskiClosure,
      MvPolynomial.zariskiClosure_image_linearEquiv])

/-- A linear equivalence commutes with `secantVariety`. -/
theorem secantVariety_image_map_linearEquiv [Finite ι] (e : (ι → K) ≃ₗ[K] (ι → K)) (k : ℕ)
    (X : Set (ℙ K (ι → K))) :
    secantVariety k (Projectivization.map e.toLinearMap e.injective '' X) =
      Projectivization.map e.toLinearMap e.injective '' secantVariety k X := by
  rw [secantVariety_def, secantLocus_image_map_linearEquiv,
    projZariskiClosure_image_map_linearEquiv, ← secantVariety_def]

/-- A linear equivalence preserves `affineConeDim`. -/
theorem affineConeDim_image_map_linearEquiv [Finite ι] (e : (ι → K) ≃ₗ[K] (ι → K))
    (X : Set (ℙ K (ι → K))) :
    affineConeDim K (Projectivization.map e.toLinearMap e.injective '' X) = affineConeDim K X := by
  classical
  have : Fintype ι := Fintype.ofFinite ι; let φ := linearEquivAlgEquiv e
  have hmap : MvPolynomial.vanishingIdeal K (affineCone X) =
      Ideal.map φ.toRingEquiv.toRingHom (MvPolynomial.vanishingIdeal K (affineCone
        (Projectivization.map e.toLinearMap e.injective '' X))) := by
    ext g; rw [Ideal.mem_map_iff_of_surjective φ.toRingEquiv.toRingHom φ.surjective]
    exact ⟨fun hg ↦ ⟨φ.symm g, (mem_vanishingIdeal_linearEquivAlgHom_iff e X _).mp
        (show φ (φ.symm g) ∈ _ from (φ.apply_symm_apply g).symm ▸ hg), φ.apply_symm_apply g⟩,
      fun ⟨f, hf, hfg⟩ ↦ hfg ▸ (mem_vanishingIdeal_linearEquivAlgHom_iff e X f).mpr hf⟩
  have hdim := ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ φ.toRingEquiv hmap)
  rw [ringKrullDim_quotient_vanishingIdeal_affineCone,
    ringKrullDim_quotient_vanishingIdeal_affineCone] at hdim
  exact_mod_cast hdim

/-- A linear equivalence preserves `projDim`. -/
theorem projDim_image_map_linearEquiv [Finite ι] (e : (ι → K) ≃ₗ[K] (ι → K))
    (X : Set (ℙ K (ι → K))) :
    projDim K (Projectivization.map e.toLinearMap e.injective '' X) = projDim K X := by
  simp [projDim_def, affineConeDim_image_map_linearEquiv]

/-- A linear equivalence transports `affineTangentSpace` by `Submodule.map e.toLinearMap`. -/
theorem affineTangentSpace_image_map_linearEquiv [Fintype ι] (e : (ι → K) ≃ₗ[K] (ι → K))
    (X : Set (ℙ K (ι → K))) (x : ℙ K (ι → K)) :
    affineTangentSpace (Projectivization.map e.toLinearMap e.injective '' X)
        (Projectivization.map e.toLinearMap e.injective x) =
      (affineTangentSpace X x).map e.toLinearMap := by
  classical
  have hev : e.toLinearMap x.rep ≠ 0 := by simpa using x.rep_ne_zero
  rw [affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq _ hev
    (by conv_rhs => rw [← x.mk_rep, map_mk])]
  ext u; rw [MvPolynomial.mem_zariskiTangentSubspace_iff, Submodule.mem_map]; constructor
  · intro hu; refine ⟨e.symm u, mem_affineTangentSpace_iff.mpr fun g hg ↦ ?_, e.apply_symm_apply u⟩
    let f := linearEquivAlgHom e.symm.toLinearMap g
    have hfg : linearEquivAlgHom e.toLinearMap f = g := (linearEquivAlgEquiv e).apply_symm_apply g
    have hch := sum_eval_pderiv_linearEquivAlgHom e.toLinearMap f x.rep (e.symm u)
    rw [hfg, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hch
    simpa [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, hch] using
      congrFun hu ⟨f, (mem_vanishingIdeal_linearEquivAlgHom_iff e X f).mp (hfg.symm ▸ hg)⟩
  · rintro ⟨w, hw, rfl⟩; ext ⟨f, hf⟩
    have hch := sum_eval_pderiv_linearEquivAlgHom e.toLinearMap f x.rep w
    simp only [LinearEquiv.coe_toLinearMap] at hch
    simpa [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, ← hch] using
      mem_affineTangentSpace_iff.mp hw _ ((mem_vanishingIdeal_linearEquivAlgHom_iff e X f).mpr hf)

/-- A linear equivalence preserves `IsSmoothPoint`. -/
theorem isSmoothPoint_image_map_linearEquiv [Fintype ι] (e : (ι → K) ≃ₗ[K] (ι → K))
    (X : Set (ℙ K (ι → K))) (x : ℙ K (ι → K)) :
    IsSmoothPoint (Projectivization.map e.toLinearMap e.injective '' X)
        (Projectivization.map e.toLinearMap e.injective x) ↔ IsSmoothPoint X x := by
  rw [IsSmoothPoint, IsSmoothPoint, (map_linearEquiv_injective e).mem_set_image,
    affineTangentSpace_image_map_linearEquiv, affineConeDim_image_map_linearEquiv,
    LinearEquiv.finrank_map_eq]

end ProjectiveVarietiesAndSecants

/-! ### Terracini's lemma, non-defectivity, Chiantini--Ciliberto criterion, and witnesses -/

section TerraciniAndCriteria
variable {K σ ι : Type*} [Field K]

private lemma zariskiClosure_add_subset (A B : Set (ι → K)) :
    {z | ∃ a ∈ MvPolynomial.zariskiClosure K A, ∃ b ∈ MvPolynomial.zariskiClosure K B, z = a + b} ⊆
      MvPolynomial.zariskiClosure K {z | ∃ a ∈ A, ∃ b ∈ B, z = a + b} := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  let T : Set (ι → K) := {z | ∃ a ∈ A, ∃ b ∈ B, z = a + b}
  have h1 : ∀ x ∈ A, x + b ∈ MvPolynomial.zariskiClosure K T := fun x hx ↦
    mem_zariskiClosure_of_poly (T := T) (p := fun i ↦ C (x i) + MvPolynomial.X i) (f := (x + ·))
      (fun _ _ ↦ by simp) (fun y hy ↦ (MvPolynomial.zariskiClosure K).le_closure _
        ⟨x, hx, y, hy, rfl⟩) hb
  exact mem_zariskiClosure_of_poly (T := T) (p := fun i ↦ MvPolynomial.X i + C (b i))
    (f := (· + b)) (fun _ _ ↦ by simp) h1 ha

private lemma sum_zariskiClosure_subset (k : ℕ) (S : Set (ι → K)) :
    {w | ∃ v : Fin k → ι → K, (∀ r, v r ∈ MvPolynomial.zariskiClosure K S) ∧ w = ∑ r, v r} ⊆
      MvPolynomial.zariskiClosure K {w | ∃ v : Fin k → ι → K, (∀ r, v r ∈ S) ∧ w = ∑ r, v r} := by
  induction k with
  | zero =>
    rintro _ ⟨_, _, rfl⟩
    exact (MvPolynomial.zariskiClosure K).le_closure _ ⟨Fin.elim0, fun r ↦ r.elim0, by simp⟩
  | succ k ih =>
    rintro _ ⟨v, hv, rfl⟩; rw [Fin.sum_univ_castSucc]
    refine (MvPolynomial.zariskiClosure K).monotone ?_ (zariskiClosure_add_subset _ S
      ⟨_, ih ⟨fun r ↦ v r.castSucc, fun r ↦ hv r.castSucc, rfl⟩, _, hv (Fin.last k), rfl⟩)
    rintro _ ⟨_, ⟨u, hu, rfl⟩, b, hb, rfl⟩
    exact ⟨Fin.snoc u b, fun r ↦ Fin.lastCases (by simpa using hb) (fun i ↦ by simpa using hu i) r,
      by rw [Fin.sum_univ_castSucc]; simp⟩

/-- `secantVariety k` is invariant under replacing `X` by `projZariskiClosure X`. -/
@[simp] theorem secantVariety_projZariskiClosure (k : ℕ) (X : Set (ℙ K (ι → K))) :
    secantVariety k (projZariskiClosure X) = secantVariety k X := by
  refine subset_antisymm ?_ (secantVariety_mono_right k (subset_projZariskiClosure X))
  intro x (hx : x.rep ∈ MvPolynomial.zariskiClosure K (affineCone _))
  rw [affineCone_secantLocus_eq_range_sum, affineCone_projZariskiClosure] at hx
  change x.rep ∈ MvPolynomial.zariskiClosure K (affineCone (secantLocus k X))
  rw [affineCone_secantLocus_eq_range_sum]
  simpa using (MvPolynomial.zariskiClosure K).monotone (sum_zariskiClosure_subset (K := K) k _) hx

/-- Affine cone tangent subspace associated to a polynomial parametrization `ψ` at `u : σ → K`,
spanned by `eval u (ψ ·)` and the columns of `TauCeti.jacobiMatrixAt ψ u`. -/
noncomputable def paramAffineTangentSubspace [Fintype σ] (ψ : ι → MvPolynomial σ K) (u : σ → K) :
    Submodule K (ι → K) :=
  Submodule.span K {fun i ↦ eval u (ψ i)} ⊔ LinearMap.range (TauCeti.jacobiMatrixAt ψ u).mulVecLin

/-- Definitional unfolding of `Projectivization.paramAffineTangentSubspace`. -/
theorem paramAffineTangentSubspace_def [Fintype σ] (ψ : ι → MvPolynomial σ K) (u : σ → K) :
    paramAffineTangentSubspace ψ u = Submodule.span K {fun i ↦ eval u (ψ i)} ⊔
      LinearMap.range (TauCeti.jacobiMatrixAt ψ u).mulVecLin := by rfl

/-- `fun i ↦ eval u (ψ i)` lies in `paramAffineTangentSubspace ψ u`. -/
theorem eval_mem_paramAffineTangentSubspace [Fintype σ] (ψ : ι → MvPolynomial σ K) (u : σ → K) :
    (fun i ↦ eval u (ψ i)) ∈ paramAffineTangentSubspace ψ u :=
  Submodule.mem_sup_left (Submodule.subset_span rfl)

/-- The Jacobian column space at `u` lies in `paramAffineTangentSubspace ψ u`. -/
theorem range_jacobiMatrixAt_le_paramAffineTangentSubspace [Fintype σ]
    (ψ : ι → MvPolynomial σ K) (u : σ → K) :
    LinearMap.range (TauCeti.jacobiMatrixAt ψ u).mulVecLin ≤ paramAffineTangentSubspace ψ u :=
  le_sup_right

/-- The `k`-secant affine cone parametrization `(t, u) ↦ ∑ r, t r • ψ(u r)`. -/
def secantConeMap (k : ℕ) (ψ : ι → MvPolynomial σ K) (t : Fin k → K)
    (u : Fin k → σ → K) : ι → K := fun i ↦ ∑ r : Fin k, t r * eval (u r) (ψ i)

/-- Definitional unfolding of `Projectivization.secantConeMap`. -/
theorem secantConeMap_def (k : ℕ) (ψ : ι → MvPolynomial σ K) (t : Fin k → K)
    (u : Fin k → σ → K) :
    secantConeMap k ψ t u = fun i ↦ ∑ r : Fin k, t r * eval (u r) (ψ i) := by rfl

private noncomputable def secantConePoly (k : ℕ) (ψ : ι → MvPolynomial σ K) :
    ι → MvPolynomial (Fin k ⊕ (Fin k × σ)) K :=
  fun i ↦ ∑ r : Fin k, MvPolynomial.X (Sum.inl r) * rename (fun j ↦ Sum.inr (r, j)) (ψ i)

private lemma eval_secantConePoly (k : ℕ) (ψ : ι → MvPolynomial σ K) (t : Fin k → K)
    (u : Fin k → σ → K) (i : ι) :
    eval (Sum.elim t (Function.uncurry u)) (secantConePoly k ψ i) = secantConeMap k ψ t u i := by
  simp only [secantConePoly, secantConeMap, map_sum, map_mul, eval_X, Sum.elim_inl, eval_rename]
  rfl

private lemma polyImage_secantConePoly_eq (k : ℕ) (ψ : ι → MvPolynomial σ K) :
    MvPolynomial.polyImage (secantConePoly k ψ) =
      Set.range fun tu : (Fin k → K) × (Fin k → σ → K) ↦ secantConeMap k ψ tu.1 tu.2 := by
  ext y; rw [MvPolynomial.mem_polyImage_iff]; constructor
  · rintro ⟨x, rfl⟩; refine ⟨(fun r ↦ x (Sum.inl r), fun r j ↦ x (Sum.inr (r, j))), ?_⟩
    have hx : Sum.elim (fun r ↦ x (Sum.inl r))
        (Function.uncurry fun r j ↦ x (Sum.inr (r, j))) = x := by ext (r | ⟨r, j⟩) <;> rfl
    ext i; dsimp only; rw [← eval_secantConePoly, hx]
  · rintro ⟨⟨t, u⟩, rfl⟩
    exact ⟨Sum.elim t (Function.uncurry u), by ext i; exact eval_secantConePoly ..⟩

private lemma eval_pderiv_secantConePoly_inl (k : ℕ) (ψ : ι → MvPolynomial σ K) (t : Fin k → K)
    (u : Fin k → σ → K) (i : ι) (r₀ : Fin k) :
    eval (Sum.elim t (Function.uncurry u)) (pderiv (Sum.inl r₀) (secantConePoly k ψ i)) =
      eval (u r₀) (ψ i) := by
  classical
  have h0 : ∀ r : Fin k, pderiv (Sum.inl r₀)
      (rename (fun j : σ ↦ (Sum.inr (r, j) : Fin k ⊕ (Fin k × σ))) (ψ i)) = 0 := fun r ↦
    pderiv_rename_of_notMem_range (by rintro ⟨_, h⟩; cases h) _
  simp only [secantConePoly, map_sum, pderiv_mul, h0, mul_zero, pderiv_X]
  rw [Finset.sum_eq_single r₀ (fun r _ hne ↦ by
    simp [Pi.single_eq_of_ne (show (Sum.inl r : Fin k ⊕ (Fin k × σ)) ≠ Sum.inl r₀ from
      fun h ↦ hne (Sum.inl.inj h))]) (fun h ↦ (h (Finset.mem_univ r₀)).elim)]
  simp [eval_rename, Function.comp_def]

private lemma eval_pderiv_secantConePoly_inr (k : ℕ) (ψ : ι → MvPolynomial σ K) (t : Fin k → K)
    (u : Fin k → σ → K) (i : ι) (r₀ : Fin k) (j₀ : σ) :
    eval (Sum.elim t (Function.uncurry u)) (pderiv (Sum.inr (r₀, j₀)) (secantConePoly k ψ i)) =
      t r₀ * eval (u r₀) (pderiv j₀ (ψ i)) := by
  classical
  simp only [secantConePoly, map_sum, pderiv_mul, pderiv_X]
  rw [Finset.sum_eq_single r₀ (fun r _ hne ↦ by
    have hn : (Sum.inr (r₀, j₀) : Fin k ⊕ (Fin k × σ)) ∉ Set.range (fun j ↦ Sum.inr (r, j)) := by
      rintro ⟨_, h⟩; exact hne (Prod.mk.inj (Sum.inr.inj h)).1
    simp [pderiv_rename_of_notMem_range hn, Pi.single_eq_of_ne])
    (fun h ↦ (h (Finset.mem_univ r₀)).elim)]
  have hinj : Injective (fun j : σ ↦ (Sum.inr (r₀, j) : Fin k ⊕ (Fin k × σ))) :=
    fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
  rw [MvPolynomial.pderiv_rename hinj]
  simp [eval_rename, Function.comp_def, Pi.single_eq_of_ne]

private lemma range_jacobiMatrixAt_secantConePoly_le [Fintype σ] (k : ℕ)
    (ψ : ι → MvPolynomial σ K) (t : Fin k → K) (u : Fin k → σ → K) :
    LinearMap.range (TauCeti.jacobiMatrixAt (secantConePoly k ψ)
        (Sum.elim t (Function.uncurry u))).mulVecLin ≤
      ⨆ r : Fin k, paramAffineTangentSubspace ψ (u r) := by
  rintro _ ⟨w, rfl⟩
  rw [show (TauCeti.jacobiMatrixAt (secantConePoly k ψ) (Sum.elim t (Function.uncurry u))).mulVecLin
      w = ∑ r : Fin k, (w (Sum.inl r) • (fun i ↦ eval (u r) (ψ i)) +
        (TauCeti.jacobiMatrixAt ψ (u r)).mulVecLin (fun j ↦ t r * w (Sum.inr (r, j)))) by
    ext i; simp only [mulVecLin_apply, mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, eval_pderiv_secantConePoly_inl,
      eval_pderiv_secantConePoly_inr, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)]
  exact Submodule.sum_mem _ fun r _ ↦ Submodule.mem_iSup_of_mem r (Submodule.add_mem _
    (Submodule.smul_mem _ _ (eval_mem_paramAffineTangentSubspace ψ (u r)))
    (range_jacobiMatrixAt_le_paramAffineTangentSubspace ψ (u r) ⟨_, rfl⟩))

private lemma range_jacobiMatrixAt_secantConePoly_eq [Fintype σ] (k : ℕ)
    (ψ : ι → MvPolynomial σ K) {t : Fin k → K} (ht : ∀ r, t r ≠ 0) (u : Fin k → σ → K) :
    LinearMap.range (TauCeti.jacobiMatrixAt (secantConePoly k ψ)
        (Sum.elim t (Function.uncurry u))).mulVecLin =
      ⨆ r : Fin k, paramAffineTangentSubspace ψ (u r) := by
  classical
  refine le_antisymm (range_jacobiMatrixAt_secantConePoly_le k ψ t u) (iSup_le fun r ↦ ?_)
  rw [paramAffineTangentSubspace_def, sup_le_iff]; constructor
  · rw [Submodule.span_singleton_le_iff_mem]; refine ⟨Pi.single (Sum.inl r) 1, ?_⟩; ext i
    simp [mulVec, dotProduct, Pi.single_apply, eval_pderiv_secantConePoly_inl]
  · rintro _ ⟨v, rfl⟩
    refine ⟨Sum.elim 0 (fun p : Fin k × σ ↦ if p.1 = r then (t r)⁻¹ * v p.2 else 0), ?_⟩; ext i
    simp only [mulVecLin_apply, mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, eval_pderiv_secantConePoly_inr]
    rw [Finset.sum_eq_single r (fun _ _ hne ↦ by simp [hne]) (fun h ↦ (h (Finset.mem_univ r)).elim)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [↓reduceIte]; field_simp [ht r]

private lemma bddAbove_finrank_iSup_param [Fintype σ] [Finite ι] (ψ : ι → MvPolynomial σ K)
    (k : ℕ) : BddAbove {r : ℕ | ∃ u : Fin k → σ → K,
      Module.finrank K ↥(⨆ j : Fin k, paramAffineTangentSubspace ψ (u j)) = r} := by
  have : Fintype ι := Fintype.ofFinite ι
  exact ⟨Fintype.card ι, by
    rintro _ ⟨u, rfl⟩; simpa using Submodule.finrank_le (⨆ j, paramAffineTangentSubspace ψ (u j))⟩

private lemma finrank_iSup_le_sum {V α : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype α] (S : α → Submodule K V) :
    Module.finrank K ↥(⨆ a : α, S a) ≤ ∑ a : α, Module.finrank K (S a) := by
  classical
  have hfin : ∀ s : Finset α, Module.finrank K ↥(⨆ a ∈ s, S a) ≤ ∑ a ∈ s, Module.finrank K (S a) :=
    fun s ↦ Finset.induction_on s (by simp) fun a s ha ih ↦ by
      rw [Finset.sum_insert ha, show (⨆ b ∈ insert a s, S b) = S a ⊔ (⨆ b ∈ s, S b) by
        simp [Finset.mem_insert, iSup_or, iSup_sup_eq]]
      have := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ b ∈ s, S b); omega
  rw [show (⨆ a : α, S a) = ⨆ a ∈ Finset.univ, S a by simp]; exact hfin Finset.univ

private lemma finrank_iSup_eq_sum_of_iSupIndep {V α : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype α] {S : α → Submodule K V} (hind : iSupIndep S) :
    Module.finrank K ↥(⨆ a : α, S a) = ∑ a : α, Module.finrank K (S a) := by
  classical
  have hfin : ∀ s : Finset α, Module.finrank K ↥(⨆ a ∈ s, S a) = ∑ a ∈ s, Module.finrank K (S a) :=
    fun s ↦ Finset.induction_on s (by simp) fun a s ha ih ↦ by
      rw [Finset.sum_insert ha, show (⨆ b ∈ insert a s, S b) = S a ⊔ (⨆ b ∈ s, S b) by
        simp [Finset.mem_insert, iSup_or, iSup_sup_eq]]
      have hdisj : S a ⊓ (⨆ b ∈ s, S b) = ⊥ := disjoint_iff.mp (hind.disjoint_biSup ha)
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ b ∈ s, S b)
      rw [hdisj, finrank_bot, add_zero, ih] at hsup; exact hsup
  rw [show (⨆ a : α, S a) = ⨆ a ∈ Finset.univ, S a by simp]; exact hfin Finset.univ

/-- Linear-algebraic core of the Chiantini--Ciliberto defectivity bound: if `k` subspaces
`T j` of dimension `≤ d + 1` each meet a subspace `W` of dimension `≤ 2k - 1` in dimension `≥ 2`,
then `finrank (⨆ j, T j) ≤ k * d + k - 1`. -/
theorem finrank_iSup_le_of_finrank_inf_ge_two {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {k d : ℕ} (hk : 1 ≤ k) (T : Fin k → Submodule K V)
    (W : Submodule K V) (hT : ∀ j, Module.finrank K (T j) ≤ d + 1)
    (hW : Module.finrank K W ≤ 2 * k - 1) (hinf : ∀ j, 2 ≤ Module.finrank K ↥(T j ⊓ W)) :
    Module.finrank K ↥(⨆ j : Fin k, T j) ≤ k * d + k - 1 := by
  have hd : 1 ≤ d := by
    have := hinf ⟨0, hk⟩; have := hT ⟨0, hk⟩
    have : Module.finrank K ↥(T ⟨0, hk⟩ ⊓ W) ≤ Module.finrank K (T ⟨0, hk⟩) :=
      Submodule.finrank_mono inf_le_left
    omega
  set M := ⨆ j : Fin k, T j
  have hker_eq : ∀ U : Submodule K V,
      Module.finrank K (U.map W.mkQ) + Module.finrank K ↥(U ⊓ W) = Module.finrank K U := fun U ↦ by
    have hrk := LinearMap.finrank_range_add_finrank_ker (W.mkQ.domRestrict U)
    let e : LinearMap.ker (W.mkQ.domRestrict U) →ₗ[K] ↥(U ⊓ W) :=
      { toFun := fun x ↦ ⟨x.val.val, x.val.property,
          (Submodule.Quotient.mk_eq_zero W).mp x.property⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [show LinearMap.range (W.mkQ.domRestrict U) = U.map W.mkQ by ext y; simp [Submodule.mem_map],
      LinearEquiv.finrank_eq (LinearEquiv.ofBijective e
        ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ↥(U ⊓ W) ↦ z.val) h)),
         fun y ↦ ⟨⟨⟨y.val, y.property.1⟩,
             (Submodule.Quotient.mk_eq_zero W).mpr y.property.2⟩, rfl⟩⟩)] at hrk
    exact hrk
  have hq_le : Module.finrank K (M.map W.mkQ) ≤ k * (d - 1) := by
    rw [show M.map W.mkQ = ⨆ j : Fin k, (T j).map W.mkQ by simp [M, Submodule.map_iSup]]
    have hsum : ∑ j : Fin k, Module.finrank K ((T j).map W.mkQ) ≤ ∑ _ : Fin k, (d - 1) :=
      Finset.sum_le_sum fun j _ ↦ by
        have := hker_eq (T j); have := hT j; have := hinf j; omega
    exact (finrank_iSup_le_sum _).trans (hsum.trans (le_of_eq (by simp)))
  have hM_inf : Module.finrank K ↥(M ⊓ W) ≤ 2 * k - 1 :=
    (Submodule.finrank_mono inf_le_right).trans hW
  have hM := hker_eq M
  have hkd : k * (d - 1) + k = k * d := by rw [← mul_add_one, Nat.sub_add_cancel hd]
  omega

/-- If an injective linear map `L : (Fin (m + 1) → K) →ₗ[K] (ι → K)` (`1 ≤ m`) sends the affine
rational normal curve `s ↦ L (rationalNormalMonomials m ![1, s])` into
`affineCone (projZariskiClosure X)`, then at every `t : K`,
`2 ≤ finrank (affineTangentSpace X [L (m_m(1, t))] ⊓ range L)`. -/
theorem two_le_finrank_affineTangentSpace_inf_range_rnc [Infinite K] [Fintype ι]
    {X : Set (ℙ K (ι → K))} {m : ℕ} (hm : 1 ≤ m) {L : (Fin (m + 1) → K) →ₗ[K] (ι → K)}
    (hL : Injective L)
    (hsub : ∀ s : K, L (rationalNormalMonomials m ![1, s]) ∈ affineCone (projZariskiClosure X))
    (t : K) :
    let v := L (rationalNormalMonomials m ![1, t])
    have hv : v ≠ 0 := fun h ↦ by
      have h0 := hL (h.trans (map_zero L).symm); simpa using congrFun h0 0
    2 ≤ Module.finrank K ↥(affineTangentSpace X (mk K v hv) ⊓ LinearMap.range L) := by
  classical
  intro v hv
  let u₀ : Fin (m + 1) → K := rationalNormalMonomials m ![1, t]
  let u₁ : Fin (m + 1) → K := fun j ↦ (j.val : K) * t ^ (j.val - 1)
  have hv_tan : v ∈ affineTangentSpace X (mk K v hv) := by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).mp (mk_rep (mk K v hv))
    have hc0 : c ≠ 0 := fun h ↦ (mk K v hv).rep_ne_zero (by rw [← hc, h, zero_smul])
    simpa [← hc, inv_smul_smul₀ hc0] using Submodule.smul_mem _ c⁻¹
      (rep_mem_affineTangentSpace ((mem_affineCone_iff_mk_mem hv).mp (hsub t)))
  have hw_tan : L u₁ ∈ affineTangentSpace X (mk K v hv) := by
    rw [affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq _ hv rfl,
      MvPolynomial.mem_zariskiTangentSubspace_iff]; ext ⟨f, hf⟩
    let γ : ι → MvPolynomial Unit K := fun i ↦
      ∑ j : Fin (m + 1),
        C (L (Pi.single j 1) i) * (MvPolynomial.X () : MvPolynomial Unit K) ^ j.val
    have hγ_ev : ∀ s : K, (fun i ↦ eval (fun _ ↦ s) (γ i)) =
        L (rationalNormalMonomials m ![1, s]) := fun s ↦ by
      ext i; rw [linearMap_apply_eq_sum L]; simp [γ]
    have hγ_pd : ∀ i : ι, eval (fun _ ↦ t) (pderiv () (γ i)) = L u₁ i := fun i ↦ by
      rw [linearMap_apply_eq_sum L u₁ i]; simp [γ, u₁, Derivation.leibniz_pow]
    have ha0 : aeval γ f = 0 := MvPolynomial.funext fun s ↦ by
      rw [map_zero, eval_aeval_eq_eval, show (fun i ↦ eval s (γ i)) = _ from hγ_ev (s ())]
      exact MvPolynomial.mem_vanishingIdeal_iff.mp
        (vanishingIdeal_affineCone_projZariskiClosure X ▸ hf) _ (hsub (s ()))
    have hch := eval_pderiv_aeval_eq_sum γ f (fun _ ↦ t) ()
    rw [ha0, map_zero, map_zero, hγ_ev t] at hch
    simpa [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, v, hγ_pd] using hch.symm
  have hli : LinearIndependent K ![v, L u₁] := by
    have hli0 : LinearIndependent K ![u₀, u₁] := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
      have h0 : g 0 = 0 := by simpa [Fin.sum_univ_two, u₀, u₁] using congrFun hg 0
      have h1 : g 0 * t + g 1 = 0 := by
        simpa [Fin.sum_univ_two, u₀, u₁] using congrFun hg ⟨1, by omega⟩
      intro a; fin_cases a; exacts [h0, by simpa [h0] using h1]
    exact (by ext a i; fin_cases a <;> rfl : ![v, L u₁] = L ∘ ![u₀, u₁]) ▸
      hli0.map' L (LinearMap.ker_eq_bot.mpr hL)
  rw [show (2 : ℕ) = Module.finrank K ↥(Submodule.span K (Set.range ![v, L u₁])) by
    rw [finrank_span_eq_card hli, Fintype.card_fin]]
  exact Submodule.finrank_mono (Submodule.span_le.mpr <| by
    rintro _ ⟨a, rfl⟩; fin_cases a; exacts [⟨hv_tan, ⟨u₀, rfl⟩⟩, ⟨hw_tan, ⟨u₁, rfl⟩⟩])

section Parametrized
variable {X : Set (ℙ K (ι → K))} {ψ : ι → MvPolynomial σ K}
  (hparam : affineCone (projZariskiClosure X) = MvPolynomial.zariskiClosure K
    (Set.range fun tu : K × (σ → K) ↦ fun i ↦ tu.1 * eval tu.2 (ψ i)))
include hparam

/-- Secant cone closure formula: for a polynomial parametrization `ψ` of a Zariski-dense subset of
`X`, `affineCone (secantVariety k X)` is the Zariski closure of the image of `secantConeMap k ψ`. -/
theorem affineCone_secantVariety_eq_zariskiClosure_secantConeMap (k : ℕ) :
    affineCone (secantVariety k X) = MvPolynomial.zariskiClosure K
      (Set.range fun tu : (Fin k → K) × (Fin k → σ → K) ↦ secantConeMap k ψ tu.1 tu.2) := by
  rw [← secantVariety_projZariskiClosure, secantVariety_def, affineCone_projZariskiClosure,
    affineCone_secantLocus_eq_range_sum, hparam]
  let S : Set (ι → K) := Set.range fun tu : K × (σ → K) ↦ fun i ↦ tu.1 * eval tu.2 (ψ i)
  have hsub : {w | ∃ v : Fin k → ι → K, (∀ r, v r ∈ S) ∧ w = ∑ r, v r} =
      Set.range fun tu : (Fin k → K) × (Fin k → σ → K) ↦ secantConeMap k ψ tu.1 tu.2 := by
    ext w; constructor
    · rintro ⟨v, hv, rfl⟩; choose tu htu using hv
      exact ⟨(fun r ↦ (tu r).1, fun r ↦ (tu r).2), by
        ext i; simp only [secantConeMap, Finset.sum_apply]
        exact Finset.sum_congr rfl fun r _ ↦ congrFun (htu r) i⟩
    · rintro ⟨⟨t, u⟩, rfl⟩
      exact ⟨fun r i ↦ t r * eval (u r) (ψ i), fun r ↦ ⟨(t r, u r), rfl⟩,
        by ext i; simp [secantConeMap]⟩
  refine subset_antisymm ?_ ((MvPolynomial.zariskiClosure K).monotone ?_)
  · rw [← hsub]; exact (MvPolynomial.zariskiClosure K).closure_min
      (sum_zariskiClosure_subset (K := K) k S) ((MvPolynomial.zariskiClosure K).isClosed_closure _)
  · rw [← hsub]; rintro w ⟨v, hv, rfl⟩
    exact ⟨v, fun r ↦ (MvPolynomial.zariskiClosure K).le_closure _ (hv r), rfl⟩

private lemma vanishingIdeal_affineCone_secantVariety (k : ℕ) :
    MvPolynomial.vanishingIdeal K (affineCone (secantVariety k X)) =
      MvPolynomial.vanishingIdeal K (MvPolynomial.polyImage (secantConePoly k ψ)) := by
  rw [affineCone_secantVariety_eq_zariskiClosure_secantConeMap hparam,
    MvPolynomial.vanishingIdeal_zariskiClosure, polyImage_secantConePoly_eq]

private lemma affineConeDim_secantVariety_eq_maxJacobianRank [CharZero K] [Finite σ] [Finite ι]
    (k : ℕ) : affineConeDim K (secantVariety k X) = maxJacobianRank (secantConePoly k ψ) := by
  have h1 := ringKrullDim_quotient_vanishingIdeal_affineCone (K := K) (secantVariety k X)
  rw [vanishingIdeal_affineCone_secantVariety hparam,
    ringKrullDim_quotient_vanishingIdeal_polyImage_eq_maxJacobianRank] at h1
  exact_mod_cast h1.symm

/-- **Terracini's Lemma (Affine Cone Dimension Form)**: over a field of characteristic zero,
`affineConeDim K (secantVariety k X)` equals the maximum dimension of
`⨆ j : Fin k, paramAffineTangentSubspace ψ (u j)` over `u : Fin k → σ → K`. -/
theorem terracini_affineConeDim_eq_sSup [CharZero K] [Fintype σ] [Finite ι] (k : ℕ) :
    affineConeDim K (secantVariety k X) = sSup {r : ℕ | ∃ u : Fin k → σ → K,
      Module.finrank K ↥(⨆ j : Fin k, paramAffineTangentSubspace ψ (u j)) = r} := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [affineConeDim_secantVariety_eq_maxJacobianRank hparam]
  refine le_antisymm ?_ (csSup_le ⟨_, ⟨fun _ _ ↦ 0, rfl⟩⟩ ?_)
  · obtain ⟨x, hx⟩ := exists_rank_jacobiMatrixAt_eq_maxJacobianRank (secantConePoly k ψ)
    let t : Fin k → K := fun r ↦ x (Sum.inl r)
    let u : Fin k → σ → K := fun r j ↦ x (Sum.inr (r, j))
    rw [← hx, ← show Sum.elim t (Function.uncurry u) = x by ext (r | ⟨r, j⟩) <;> rfl,
      ← Matrix.finrank_range_mulVecLin]
    exact (Submodule.finrank_mono (range_jacobiMatrixAt_secantConePoly_le k ψ t u)).trans
      (le_csSup (bddAbove_finrank_iSup_param ψ k) ⟨u, rfl⟩)
  · rintro _ ⟨u, rfl⟩
    rw [← range_jacobiMatrixAt_secantConePoly_eq k ψ (t := fun _ ↦ 1) (fun _ ↦ one_ne_zero) u,
      Matrix.finrank_range_mulVecLin]
    exact rank_jacobiMatrixAt_le_maxJacobianRank (secantConePoly k ψ) _

/-- **Terracini's Lemma (Projective Dimension Form)**: over a field of characteristic zero,
`projDim K (secantVariety k X)` equals the maximum dimension of
`⨆ j : Fin k, paramAffineTangentSubspace ψ (u j)` minus `1`. -/
theorem terracini_projDim_eq_sSup [CharZero K] [Fintype σ] [Finite ι] (k : ℕ) :
    projDim K (secantVariety k X) = sSup {r : ℕ | ∃ u : Fin k → σ → K,
      Module.finrank K ↥(⨆ j : Fin k, paramAffineTangentSubspace ψ (u j)) = r} - 1 := by
  rw [projDim_def, terracini_affineConeDim_eq_sSup hparam]

/-- **Terracini Tangent Containment**: for nonzero weights `t`, the span of the parameterized cone
tangent spaces at `u 0, …, u (k - 1)` lies in `affineTangentSpace (secantVariety k X)`. -/
theorem iSup_paramAffineTangentSubspace_le_affineTangentSpace [Infinite K] [Fintype σ] [Fintype ι]
    {k : ℕ} {t : Fin k → K} (ht : ∀ r, t r ≠ 0) (u : Fin k → σ → K)
    (hz : secantConeMap k ψ t u ≠ 0) :
    ⨆ j : Fin k, paramAffineTangentSubspace ψ (u j) ≤
      affineTangentSpace (secantVariety k X) (mk K (secantConeMap k ψ t u) hz) := by
  rw [affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq _ hz rfl,
    ← range_jacobiMatrixAt_secantConePoly_eq k ψ ht u]
  intro w hw
  have hw' := range_jacobiMatrixAt_le_zariskiTangentSubspace_vanishingIdeal
    (secantConePoly k ψ) (Sum.elim t (Function.uncurry u)) hw
  rw [LinearMap.mem_ker] at hw'
  rw [MvPolynomial.mem_zariskiTangentSubspace_iff]
  ext ⟨f, hf⟩
  have hev : (fun i ↦ eval (Sum.elim t (Function.uncurry u)) (secantConePoly k ψ i)) =
      secantConeMap k ψ t u := by ext i; exact eval_secantConePoly ..
  simpa [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, hev] using
    congrFun hw' ⟨f, vanishingIdeal_affineCone_secantVariety hparam k ▸ hf⟩

/-- At a smooth point `[secantConeMap k ψ t u]` of `secantVariety k X` where `u` attains
`affineConeDim K (secantVariety k X)`, the tangent containment in Terracini's lemma is equality. -/
theorem iSup_paramAffineTangentSubspace_eq_affineTangentSpace_of_isSmoothPoint [Infinite K]
    [Fintype σ] [Fintype ι] {k : ℕ} {t : Fin k → K} (ht : ∀ r, t r ≠ 0) {u : Fin k → σ → K}
    (hz : secantConeMap k ψ t u ≠ 0)
    (hsmooth : IsSmoothPoint (secantVariety k X) (mk K (secantConeMap k ψ t u) hz))
    (hmax : Module.finrank K ↥(⨆ j : Fin k, paramAffineTangentSubspace ψ (u j)) =
      affineConeDim K (secantVariety k X)) :
    ⨆ j : Fin k, paramAffineTangentSubspace ψ (u j) =
      affineTangentSpace (secantVariety k X) (mk K (secantConeMap k ψ t u) hz) :=
  Submodule.eq_of_le_of_finrank_eq
    (iSup_paramAffineTangentSubspace_le_affineTangentSpace hparam ht u hz)
    (hmax.trans hsmooth.2.symm)

/-- For `k = 1`, `paramAffineTangentSubspace ψ u ≤ affineTangentSpace X [ψ(u)]`. -/
theorem paramAffineTangentSubspace_le_affineTangentSpace [Infinite K] [Fintype σ] [Fintype ι]
    {u : σ → K} (hu : (fun i ↦ eval u (ψ i)) ≠ 0) :
    paramAffineTangentSubspace ψ u ≤ affineTangentSpace X (mk K (fun i ↦ eval u (ψ i)) hu) := by
  have heq : secantConeMap 1 ψ (fun _ ↦ 1) (fun _ ↦ u) = fun i ↦ eval u (ψ i) := by
    ext i; simp [secantConeMap]
  simpa [heq] using iSup_paramAffineTangentSubspace_le_affineTangentSpace hparam (k := 1)
    (t := fun _ ↦ 1) (fun _ ↦ one_ne_zero) (fun _ ↦ u) (heq.symm ▸ hu)

private lemma finrank_paramAffineTangentSubspace_le_affineConeDim [CharZero K] [Fintype σ]
    [Finite ι] (u : σ → K) :
    Module.finrank K ↥(paramAffineTangentSubspace ψ u) ≤ affineConeDim K X := by
  have : Fintype ι := Fintype.ofFinite ι; have h1 := terracini_affineConeDim_eq_sSup hparam 1
  simp only [secantVariety_one, affineConeDim_projZariskiClosure] at h1
  rw [h1]; refine le_csSup (bddAbove_finrank_iSup_param ψ 1) ⟨fun _ ↦ u, ?_⟩
  have h : (⨆ _ : Fin 1, paramAffineTangentSubspace ψ u) = paramAffineTangentSubspace ψ u :=
    ciSup_unique
  rw [h]

/-- **Expected Secant Dimension Upper Bound**: for any `k` and nonempty `X` admitting a dense
polynomial parametrization `ψ`,
`projDim K (secantVariety k X) ≤ expectedSecantDim (|ι| - 1) (projDim K X) k`. -/
theorem projDim_secantVariety_le_expectedSecantDim [CharZero K] [Finite σ] [Fintype ι]
    (k : ℕ) (hX : X.Nonempty) :
    projDim K (secantVariety k X) ≤ expectedSecantDim (Fintype.card ι - 1) (projDim K X) k := by
  have : Fintype σ := Fintype.ofFinite σ
  rw [expectedSecantDim_def, le_min_iff]; refine ⟨?_, projDim_le_card_sub_one _⟩
  rw [terracini_projDim_eq_sSup hparam]
  refine Nat.sub_le_sub_right (csSup_le (⟨_, ⟨fun _ _ ↦ 0, rfl⟩⟩ :
    {r : ℕ | ∃ u : Fin k → σ → K,
      Module.finrank K ↥(⨆ j : Fin k, paramAffineTangentSubspace ψ (u j)) = r}.Nonempty) ?_) 1
  rintro _ ⟨u, rfl⟩
  refine (finrank_iSup_le_sum _).trans ((Finset.sum_le_sum fun j _ ↦
    finrank_paramAffineTangentSubspace_le_affineConeDim hparam (u j)).trans (le_of_eq <| by
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, ← projDim_add_one_eq_affineConeDim hX]
    ring))

/-- **Non-Defectivity Criterion (Independent Tangent Spaces)**: if `paramAffineTangentSubspace ψ`
at `u 0, …, u (k - 1)` are independent of maximal dimension `projDim K X + 1`, then
`HasExpectedSecantDim K k X`. -/
theorem hasExpectedSecantDim_of_iSupIndep_paramAffineTangentSubspace [CharZero K] [Fintype σ]
    [Fintype ι] {k : ℕ} (hX : X.Nonempty) (u : Fin k → σ → K)
    (hind : iSupIndep fun j : Fin k ↦ paramAffineTangentSubspace ψ (u j))
    (hdim : ∀ j : Fin k, Module.finrank K ↥(paramAffineTangentSubspace ψ (u j)) = projDim K X + 1) :
    HasExpectedSecantDim K k X := by
  refine le_antisymm (projDim_secantVariety_le_expectedSecantDim hparam k hX) ?_
  have hle : k * projDim K X + k ≤ affineConeDim K (secantVariety k X) := by
    rw [terracini_affineConeDim_eq_sSup hparam]
    refine le_csSup (bddAbove_finrank_iSup_param ψ k) ⟨u, ?_⟩
    rw [finrank_iSup_eq_sum_of_iSupIndep hind, Finset.sum_congr rfl fun j _ ↦ hdim j,
      Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
  rw [expectedSecantDim_def]; exact (min_le_left _ _).trans (Nat.sub_le_sub_right hle 1)

/-- **Non-Defectivity Criterion (Spanning Ambient Space)**: if `⨆ j, paramAffineTangentSubspace ψ
(u j) = ⊤`, then `HasExpectedSecantDim K k X`. -/
theorem hasExpectedSecantDim_of_iSup_paramAffineTangentSubspace_eq_top [CharZero K] [Fintype σ]
    [Fintype ι] {k : ℕ} (hX : X.Nonempty) (u : Fin k → σ → K)
    (htop : ⨆ j : Fin k, paramAffineTangentSubspace ψ (u j) = ⊤) :
    HasExpectedSecantDim K k X := by
  refine le_antisymm (projDim_secantVariety_le_expectedSecantDim hparam k hX) ?_
  have hle : Fintype.card ι ≤ affineConeDim K (secantVariety k X) := by
    rw [terracini_affineConeDim_eq_sSup hparam]
    exact le_csSup (bddAbove_finrank_iSup_param ψ k)
      ⟨u, by rw [htop, finrank_top, Module.finrank_pi]⟩
  rw [expectedSecantDim_def]; exact (min_le_right _ _).trans (Nat.sub_le_sub_right hle 1)

private lemma paramAffineTangentSubspace_eq_affineTangentSpace_of_isSmooth [Infinite K] [Fintype σ]
    [Fintype ι] {u : σ → K} (hu : (fun i ↦ eval u (ψ i)) ≠ 0)
    (hsmooth : IsSmoothPoint (projZariskiClosure X) (mk K (fun i ↦ eval u (ψ i)) hu))
    (himm : Module.finrank K ↥(paramAffineTangentSubspace ψ u) = affineConeDim K X) :
    paramAffineTangentSubspace ψ u = affineTangentSpace X (mk K (fun i ↦ eval u (ψ i)) hu) :=
  Submodule.eq_of_le_of_finrank_eq (paramAffineTangentSubspace_le_affineTangentSpace hparam hu)
    (by have h := hsmooth.2; rw [affineTangentSpace_projZariskiClosure,
      affineConeDim_projZariskiClosure] at h; exact himm.trans h.symm)

/-- Chart-free non-defectivity criterion from independent `affineTangentSpace`s at smooth points
where the parametrization is immersive. -/
theorem hasExpectedSecantDim_of_iSupIndep_affineTangentSpace [CharZero K] [Fintype σ] [Fintype ι]
    {k : ℕ} (hX : X.Nonempty) (u : Fin k → σ → K)
    (hu : ∀ j, (fun i ↦ eval (u j) (ψ i)) ≠ 0)
    (hsmooth : ∀ j, IsSmoothPoint (projZariskiClosure X) (mk K (fun i ↦ eval (u j) (ψ i)) (hu j)))
    (himm : ∀ j, Module.finrank K ↥(paramAffineTangentSubspace ψ (u j)) = affineConeDim K X)
    (hind : iSupIndep fun j : Fin k ↦
      affineTangentSpace X (mk K (fun i ↦ eval (u j) (ψ i)) (hu j))) :
    HasExpectedSecantDim K k X := by
  have heq := fun j ↦ paramAffineTangentSubspace_eq_affineTangentSpace_of_isSmooth hparam
    (hu j) (hsmooth j) (himm j)
  exact hasExpectedSecantDim_of_iSupIndep_paramAffineTangentSubspace hparam hX u
    (by simpa [heq] using hind) (fun j ↦ by rw [himm j, projDim_add_one_eq_affineConeDim hX])

/-- Chart-free non-defectivity criterion from spanning `affineTangentSpace`s at smooth points
where the parametrization is immersive. -/
theorem hasExpectedSecantDim_of_iSup_affineTangentSpace_eq_top [CharZero K] [Fintype σ] [Fintype ι]
    {k : ℕ} (hX : X.Nonempty) (u : Fin k → σ → K)
    (hu : ∀ j, (fun i ↦ eval (u j) (ψ i)) ≠ 0)
    (hsmooth : ∀ j, IsSmoothPoint (projZariskiClosure X) (mk K (fun i ↦ eval (u j) (ψ i)) (hu j)))
    (himm : ∀ j, Module.finrank K ↥(paramAffineTangentSubspace ψ (u j)) = affineConeDim K X)
    (htop : ⨆ j : Fin k, affineTangentSpace X (mk K (fun i ↦ eval (u j) (ψ i)) (hu j)) = ⊤) :
    HasExpectedSecantDim K k X := by
  have heq := fun j ↦ paramAffineTangentSubspace_eq_affineTangentSpace_of_isSmooth hparam
    (hu j) (hsmooth j) (himm j)
  exact hasExpectedSecantDim_of_iSup_paramAffineTangentSubspace_eq_top hparam hX u
    (by simpa [heq] using htop)

private lemma exists_eval_ne_zero_finrank_iSup_param_eq_affineConeDim [CharZero K] [Fintype σ]
    [Finite ι] {k : ℕ} {h : MvPolynomial (Fin k × σ) K} (hh : h ≠ 0) :
    ∃ u : Fin k → σ → K, eval (Function.uncurry u) h ≠ 0 ∧
      Module.finrank K ↥(⨆ j : Fin k, paramAffineTangentSubspace ψ (u j)) =
        affineConeDim K (secantVariety k X) := by
  obtain ⟨g, hg, hgrank⟩ := exists_ne_zero_rank_jacobiMatrixAt_eq_maxJacobianRank
    (secantConePoly k ψ)
  let P : MvPolynomial (Fin k ⊕ (Fin k × σ)) K :=
    g * (∏ r : Fin k, MvPolynomial.X (Sum.inl r)) * rename Sum.inr h
  have hP0 : P ≠ 0 := mul_ne_zero
    (mul_ne_zero hg (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_ne_zero _))
    (fun h0 ↦ hh (rename_injective Sum.inr Sum.inr_injective (h0.trans (map_zero _).symm)))
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, eval x₀ P ≠ 0 := by
    by_contra hall; push Not at hall
    exact hP0 (MvPolynomial.funext fun x ↦ by simpa using hall x)
  simp only [P, map_mul, map_prod, eval_X, eval_rename] at hx₀
  let t : Fin k → K := fun r ↦ x₀ (Sum.inl r)
  let u : Fin k → σ → K := fun r j ↦ x₀ (Sum.inr (r, j))
  have ht : ∀ r, t r ≠ 0 := fun r ↦ Finset.prod_ne_zero_iff.mp
    (right_ne_zero_of_mul (left_ne_zero_of_mul hx₀)) r (Finset.mem_univ r)
  refine ⟨u, (by ext ⟨r, j⟩; rfl : Function.uncurry u = x₀ ∘ Sum.inr).symm ▸
    right_ne_zero_of_mul hx₀, ?_⟩
  rw [affineConeDim_secantVariety_eq_maxJacobianRank hparam,
    ← hgrank x₀ (left_ne_zero_of_mul (left_ne_zero_of_mul hx₀)),
    ← show Sum.elim t (Function.uncurry u) = x₀ by ext (r | ⟨r, j⟩) <;> rfl]
  rw [← Matrix.finrank_range_mulVecLin, range_jacobiMatrixAt_secantConePoly_eq k ψ ht u]

/-- **Open-Orbit Terracini Upper Bound**: if `h : MvPolynomial (Fin k × σ) K` is nonzero and
`finrank (⨆ j, paramAffineTangentSubspace ψ (u j)) ≤ r` whenever `eval (uncurry u) h ≠ 0`, then
`affineConeDim K (secantVariety k X) ≤ r`. -/
theorem affineConeDim_secantVariety_le_of_forall_eval_ne_zero [CharZero K] [Fintype σ] [Finite ι]
    {k r : ℕ} {h : MvPolynomial (Fin k × σ) K} (hh : h ≠ 0)
    (hle : ∀ u : Fin k → σ → K, eval (Function.uncurry u) h ≠ 0 →
      Module.finrank K ↥(⨆ j : Fin k, paramAffineTangentSubspace ψ (u j)) ≤ r) :
    affineConeDim K (secantVariety k X) ≤ r := by
  obtain ⟨u, hu, heq⟩ := exists_eval_ne_zero_finrank_iSup_param_eq_affineConeDim hparam hh
  exact heq ▸ hle u hu

/-- **Open-Orbit Terracini Cone Dimension Formula**: if `h : MvPolynomial (Fin k × σ) K` is nonzero
and `finrank (⨆ j, paramAffineTangentSubspace ψ (u j)) = r` whenever `eval (uncurry u) h ≠ 0`, then
`affineConeDim K (secantVariety k X) = r`. -/
theorem affineConeDim_secantVariety_eq_of_forall_eval_ne_zero [CharZero K] [Fintype σ] [Finite ι]
    {k r : ℕ} {h : MvPolynomial (Fin k × σ) K} (hh : h ≠ 0)
    (heq : ∀ u : Fin k → σ → K, eval (Function.uncurry u) h ≠ 0 →
      Module.finrank K ↥(⨆ j : Fin k, paramAffineTangentSubspace ψ (u j)) = r) :
    affineConeDim K (secantVariety k X) = r := by
  obtain ⟨u, hu, hdim⟩ := exists_eval_ne_zero_finrank_iSup_param_eq_affineConeDim hparam hh
  exact hdim.symm.trans (heq u hu)

/-- **Open-Orbit Terracini Projective Dimension Formula**: if `h : MvPolynomial (Fin k × σ) K` is
nonzero and `finrank (⨆ j, paramAffineTangentSubspace ψ (u j)) = r` whenever
`eval (uncurry u) h ≠ 0`, then `projDim K (secantVariety k X) = r - 1`. -/
theorem projDim_secantVariety_eq_of_forall_eval_ne_zero [CharZero K] [Fintype σ] [Finite ι]
    {k r : ℕ} {h : MvPolynomial (Fin k × σ) K} (hh : h ≠ 0)
    (heq : ∀ u : Fin k → σ → K, eval (Function.uncurry u) h ≠ 0 →
      Module.finrank K ↥(⨆ j : Fin k, paramAffineTangentSubspace ψ (u j)) = r) :
    projDim K (secantVariety k X) = r - 1 := by
  rw [projDim_def, affineConeDim_secantVariety_eq_of_forall_eval_ne_zero hparam hh heq]

/-- **Chiantini--Ciliberto Defectivity Criterion (Zariski-Open Form)**: if `k * d + k ≤ |ι|` and
every `u` in `{u | eval u h ≠ 0}` (`h ≠ 0`) admits a subspace `W` of dimension `≤ 2k - 1` meeting
each `paramAffineTangentSubspace ψ (u j)` in dimension `≥ 2`, then `X` is `k`-secant defective. -/
theorem isSecantDefective_of_ne_zero_forall_exists_subspace_inf_ge_two [CharZero K] [Fintype σ]
    [Fintype ι] {k : ℕ} (hk : 1 ≤ k) (hX : X.Nonempty)
    (hbound : k * projDim K X + k ≤ Fintype.card ι) {h : MvPolynomial (Fin k × σ) K} (hh : h ≠ 0)
    (hW : ∀ u : Fin k → σ → K, eval (Function.uncurry u) h ≠ 0 →
      ∃ W : Submodule K (ι → K), Module.finrank K W ≤ 2 * k - 1 ∧
        ∀ j : Fin k, 2 ≤ Module.finrank K ↥(paramAffineTangentSubspace ψ (u j) ⊓ W)) :
    IsSecantDefective K k X := by
  have hcone_le : affineConeDim K (secantVariety k X) ≤ k * projDim K X + k - 1 :=
    affineConeDim_secantVariety_le_of_forall_eval_ne_zero hparam hh fun u hu ↦ by
      obtain ⟨W, hWdim, hWinf⟩ := hW u hu
      exact finrank_iSup_le_of_finrank_inf_ge_two hk (fun j ↦ paramAffineTangentSubspace ψ (u j)) W
        (fun j ↦ (finrank_paramAffineTangentSubspace_le_affineConeDim hparam (u j)).trans
          (projDim_add_one_eq_affineConeDim hX).symm.le) hWdim hWinf
  have hadd := projDim_add_one_eq_affineConeDim (hX.mono (subset_secantVariety hk X))
  rw [IsSecantDefective, expectedSecantDim_def]; omega

/-- **Chiantini--Ciliberto Defectivity Criterion (Universal Form)**: if `k * d + k ≤ |ι|` and
every `k`-tuple `u` admits a subspace `W` of dimension `≤ 2k - 1` meeting each
`paramAffineTangentSubspace ψ (u j)` in dimension `≥ 2`, then `X` is `k`-secant defective. -/
theorem isSecantDefective_of_forall_exists_subspace_inf_ge_two [CharZero K] [Fintype σ] [Fintype ι]
    {k : ℕ} (hk : 1 ≤ k) (hX : X.Nonempty) (hbound : k * projDim K X + k ≤ Fintype.card ι)
    (hW : ∀ u : Fin k → σ → K, ∃ W : Submodule K (ι → K), Module.finrank K W ≤ 2 * k - 1 ∧
      ∀ j : Fin k, 2 ≤ Module.finrank K ↥(paramAffineTangentSubspace ψ (u j) ⊓ W)) :
    IsSecantDefective K k X :=
  isSecantDefective_of_ne_zero_forall_exists_subspace_inf_ge_two hparam hk hX hbound
    (h := 1) one_ne_zero (fun u _ ↦ hW u)

end Parametrized
end TerraciniAndCriteria

section Witnesses

/-- Non-defective witness over `ℚ`: the rational normal conic `C₂ ⊆ ℙ²(ℚ)` has expected
`2`-secant dimension (its secant variety fills `ℙ²(ℚ)`). -/
theorem hasExpectedSecantDim_rationalNormalConic_rat :
    HasExpectedSecantDim ℚ 2 (Set.range (rationalNormalCurve ℚ 2)) := by
  let ψ : Fin 3 → MvPolynomial Unit ℚ := ![1, MvPolynomial.X (), MvPolynomial.X () ^ 2]
  have hparam : affineCone (projZariskiClosure (Set.range (rationalNormalCurve ℚ 2))) =
      MvPolynomial.zariskiClosure ℚ
        (Set.range fun tu : ℚ × (Unit → ℚ) ↦ fun i ↦ tu.1 * eval tu.2 (ψ i)) := by
    rw [affineCone_projZariskiClosure]
    refine subset_antisymm ((MvPolynomial.zariskiClosure ℚ).closure_min ?_
      ((MvPolynomial.zariskiClosure ℚ).isClosed_closure _))
      ((MvPolynomial.zariskiClosure ℚ).monotone ?_)
    · rintro v (rfl | ⟨hv, p, hp⟩)
      · exact (MvPolynomial.zariskiClosure ℚ).le_closure _
          ⟨(0, 0), by ext i; fin_cases i <;> simp [ψ]⟩
      · induction p using Projectivization.ind with | h ab hab =>
        rw [rationalNormalCurve_mk, mk_eq_mk_iff'] at hp; obtain ⟨a, ha⟩ := hp
        have ha_ne : a ≠ 0 := fun h ↦
          rationalNormalMonomials_ne_zero 2 hab (by simpa [h] using ha.symm)
        have hv_eq : ∀ i, v i = a⁻¹ * rationalNormalMonomials 2 ab i := fun i ↦ by
          simpa [inv_mul_cancel_left₀ ha_ne] using congrArg (a⁻¹ * ·) (congrFun ha i)
        by_cases ha0 : ab 0 = 0
        · rw [MvPolynomial.mem_zariskiClosure_iff]; intro f hf
          let qv : Fin 3 → Polynomial ℚ := ![Polynomial.C (a⁻¹ * ab 1 ^ 2) * Polynomial.X ^ 2,
            Polynomial.C (a⁻¹ * ab 1 ^ 2) * Polynomial.X, Polynomial.C (a⁻¹ * ab 1 ^ 2)]
          have hevq : ∀ x : ℚ, Polynomial.eval x (MvPolynomial.aeval qv f) =
              eval (fun i : Fin 3 ↦ Polynomial.eval x (qv i)) f := fun x ↦ by
            simpa [AlgHom.comp_apply, aeval_eq_eval, Polynomial.coe_aeval_eq_eval] using
              AlgHom.congr_fun (comp_aeval qv (Polynomial.aeval x)) f
          have hq0 : MvPolynomial.aeval qv f = 0 := Polynomial.eq_zero_of_infinite_isRoot _
            ((Set.finite_singleton (0 : ℚ)).infinite_compl.mono fun x hx ↦ by
              have hx0 : x ≠ 0 := hx
              rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hevq]
              exact (show (fun i : Fin 3 ↦ Polynomial.eval x (qv i)) =
                fun i ↦ (a⁻¹ * ab 1 ^ 2 * x ^ 2) * eval (fun _ ↦ x⁻¹) (ψ i) by
                  ext i; fin_cases i <;> simp [qv, ψ] <;> field_simp [hx0]) ▸
                hf _ ⟨(a⁻¹ * ab 1 ^ 2 * x ^ 2, fun _ ↦ x⁻¹), rfl⟩)
          simpa [aeval_eq_eval, hq0, show v = fun i : Fin 3 ↦ Polynomial.eval 0 (qv i) by
            ext i; rw [hv_eq i]; fin_cases i <;> simp [qv, ha0]] using (hevq 0).symm
        · refine (MvPolynomial.zariskiClosure ℚ).le_closure _
            ⟨(a⁻¹ * ab 0 ^ 2, fun _ ↦ ab 1 / ab 0), ?_⟩
          ext i; rw [hv_eq i]; fin_cases i <;> simp [ψ] <;> field_simp [ha0]
    · rintro _ ⟨⟨t, s⟩, rfl⟩; dsimp only
      rw [show (fun i : Fin 3 ↦ t * eval s (ψ i)) = t • rationalNormalMonomials 2 ![1, s ()] by
        ext i; fin_cases i <;> simp [ψ]]
      exact smul_mem_affineCone t ((mem_affineCone_iff_mk_mem (rationalNormalMonomials_ne_zero 2
        (by intro h; simpa using congrFun h 0))).mpr ⟨mk ℚ ![1, s ()]
          (by intro h; simpa using congrFun h 0), rationalNormalCurve_mk ℚ 2 _ _⟩)
  refine hasExpectedSecantDim_of_iSup_paramAffineTangentSubspace_eq_top hparam
    ⟨rationalNormalCurve ℚ 2 (mk ℚ ![1, 0] (by intro h; simpa using congrFun h 0)), ⟨_, rfl⟩⟩
    ![fun _ ↦ (0 : ℚ), fun _ ↦ (1 : ℚ)] (eq_top_iff.mpr fun v _ ↦ ?_)
  let S := ⨆ j : Fin 2, paramAffineTangentSubspace ψ (![fun _ ↦ (0 : ℚ), fun _ ↦ (1 : ℚ)] j)
  have hv0 : (![1, 0, 0] : Fin 3 → ℚ) ∈ S := Submodule.mem_iSup_of_mem 0
    ((by ext i; fin_cases i <;> simp [ψ] : (![1, 0, 0] : Fin 3 → ℚ) = fun i ↦ eval 0 (ψ i)) ▸
      eval_mem_paramAffineTangentSubspace ψ 0)
  have hv1 : (![0, 1, 0] : Fin 3 → ℚ) ∈ S := Submodule.mem_iSup_of_mem 0
    (range_jacobiMatrixAt_le_paramAffineTangentSubspace ψ 0
      ⟨fun _ ↦ 1, by ext i; fin_cases i <;> simp [ψ, mulVec, dotProduct, pderiv_X]⟩)
  have hv2 : (![1, 1, 1] : Fin 3 → ℚ) ∈ S := Submodule.mem_iSup_of_mem 1
    ((by ext i; fin_cases i <;> simp [ψ] :
      (![1, 1, 1] : Fin 3 → ℚ) = fun i ↦ eval (fun _ ↦ 1) (ψ i)) ▸
      eval_mem_paramAffineTangentSubspace ψ (fun _ ↦ 1))
  rw [show v = (v 0 - v 2) • ![1, 0, 0] + (v 1 - v 2) • ![0, 1, 0] + v 2 • ![1, 1, 1] by
    ext i; fin_cases i <;> simp]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hv0)
    (Submodule.smul_mem _ _ hv1)) (Submodule.smul_mem _ _ hv2)

/-- Defective witness over `ℚ`: the affine chart of the quadratic Veronese surface
`ν₂(ℙ²) ⊆ ℙ⁵(ℚ)` is `2`-secant defective (`projDim X ≥ 2`, expected `2`-secant dimension `5`,
actual `projDim (secantVariety 2 X) ≤ 4`). -/
theorem isSecantDefective_veroneseSurface_rat :
    let ψ : Fin 6 → MvPolynomial (Fin 2) ℚ :=
      ![1, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 ^ 2,
        MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2]
    let X : Set (ℙ ℚ (Fin 6 → ℚ)) := Set.range fun u : Fin 2 → ℚ ↦
      mk ℚ (fun i ↦ eval u (ψ i)) (by intro h; simpa [ψ] using congrFun h 0)
    IsSecantDefective ℚ 2 X := by
  intro ψ X
  have hne : ∀ u : Fin 2 → ℚ, (fun i ↦ eval u (ψ i)) ≠ 0 := fun u h ↦ by
    simpa [ψ] using congrFun h 0
  have hparam : affineCone (projZariskiClosure X) = MvPolynomial.zariskiClosure ℚ
      (Set.range fun tu : ℚ × (Fin 2 → ℚ) ↦ fun i ↦ tu.1 * eval tu.2 (ψ i)) := by
    rw [affineCone_projZariskiClosure]; congr 1; ext v; constructor
    · rintro (rfl | ⟨_, u, hu⟩)
      · exact ⟨(0, 0), by ext i; simp⟩
      · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℚ _ _ _ _).mp hu
        have hc0 : c ≠ 0 := fun h ↦ hne u (by simpa [h] using hc.symm)
        refine ⟨(c⁻¹, u), ?_⟩; ext i
        simpa [inv_mul_cancel_left₀ hc0] using congrArg (c⁻¹ * ·) (congrFun hc i).symm
    · rintro ⟨⟨t, u⟩, rfl⟩
      exact smul_mem_affineCone t ((mem_affineCone_iff_mk_mem (hne u)).mpr ⟨u, rfl⟩)
  have hdim_ge : 3 ≤ affineConeDim ℚ X := by
    let g0 : Fin 3 → Fin 6 → ℚ := ![fun i ↦ eval (0 : Fin 2 → ℚ) (ψ i),
      fun i ↦ eval (0 : Fin 2 → ℚ) (pderiv 0 (ψ i)), fun i ↦ eval (0 : Fin 2 → ℚ) (pderiv 1 (ψ i))]
    have hli : LinearIndependent ℚ g0 := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
      have h0 := congrFun hg 0; have h1 := congrFun hg 1; have h2 := congrFun hg 2
      simp [g0, ψ, Fin.sum_univ_three, pderiv_X] at h0 h1 h2; intro a; fin_cases a <;> assumption
    have hle : Submodule.span ℚ (Set.range g0) ≤ paramAffineTangentSubspace ψ 0 :=
      Submodule.span_le.mpr <| by
        rintro _ ⟨a, rfl⟩; fin_cases a
        · exact eval_mem_paramAffineTangentSubspace ψ 0
        · exact range_jacobiMatrixAt_le_paramAffineTangentSubspace ψ 0
            ⟨![1, 0], by ext i; simp [g0, mulVec, dotProduct, Fin.sum_univ_two]⟩
        · exact range_jacobiMatrixAt_le_paramAffineTangentSubspace ψ 0
            ⟨![0, 1], by ext i; simp [g0, mulVec, dotProduct, Fin.sum_univ_two]⟩
    rw [show (3 : ℕ) = Module.finrank ℚ ↥(Submodule.span ℚ (Set.range g0)) by
      rw [finrank_span_eq_card hli, Fintype.card_fin]]
    exact (Submodule.finrank_mono hle).trans
      (finrank_paramAffineTangentSubspace_le_affineConeDim hparam 0)
  have hsec_le : affineConeDim ℚ (secantVariety 2 X) ≤ 5 := by
    rw [terracini_affineConeDim_eq_sSup hparam 2]
    refine csSup_le ⟨_, ⟨fun _ _ ↦ 0, rfl⟩⟩ ?_; rintro _ ⟨u, rfl⟩
    let gens : Fin 5 → Fin 6 → ℚ :=
      ![fun i ↦ eval (u 0) (ψ i), fun i ↦ eval (u 0) (pderiv 0 (ψ i)),
        fun i ↦ eval (u 0) (pderiv 1 (ψ i)), fun i ↦ eval (u 1) (pderiv 0 (ψ i)),
        fun i ↦ eval (u 1) (pderiv 1 (ψ i))]
    have hmem : ∀ k : Fin 5, gens k ∈ Submodule.span ℚ (Set.range gens) :=
      fun k ↦ Submodule.subset_span ⟨k, rfl⟩
    have hjac : ∀ (v : Fin 2 → ℚ) (a b : Fin 5), (fun i ↦ eval v (pderiv 0 (ψ i))) = gens a →
        (fun i ↦ eval v (pderiv 1 (ψ i))) = gens b →
        LinearMap.range (TauCeti.jacobiMatrixAt ψ v).mulVecLin ≤
          Submodule.span ℚ (Set.range gens) := fun v a b ha hb _ ⟨w, hw⟩ ↦ hw ▸ by
      rw [show (TauCeti.jacobiMatrixAt ψ v).mulVecLin w = w 0 • gens a + w 1 • gens b by
        ext i; simp [← ha, ← hb, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem a)) (Submodule.smul_mem _ _ (hmem b))
    have hle : ⨆ j : Fin 2, paramAffineTangentSubspace ψ (u j) ≤
        Submodule.span ℚ (Set.range gens) := iSup_le fun j ↦ by
      rw [paramAffineTangentSubspace_def, sup_le_iff, Submodule.span_singleton_le_iff_mem]
      fin_cases j
      · exact ⟨hmem 0, hjac (u 0) 1 2 rfl rfl⟩
      · refine ⟨?_, hjac (u 1) 3 4 rfl rfl⟩; change (fun i ↦ eval (u 1) (ψ i)) ∈ _
        rw [show (fun i ↦ eval (u 1) (ψ i)) = gens 0 + ((u 1 0 - u 0 0) / 2) • (gens 1 + gens 3) +
            ((u 1 1 - u 0 1) / 2) • (gens 2 + gens 4) by
          ext i; fin_cases i <;> simp [gens, ψ, pderiv_X] <;> ring]
        exact Submodule.add_mem _ (Submodule.add_mem _ (hmem 0)
          (Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem 1) (hmem 3))))
          (Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem 2) (hmem 4)))
    exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans
      (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)))
  rw [IsSecantDefective, expectedSecantDim_def, projDim_def, projDim_def]
  simp only [Fintype.card_fin]; omega

end Witnesses

end Projectivization

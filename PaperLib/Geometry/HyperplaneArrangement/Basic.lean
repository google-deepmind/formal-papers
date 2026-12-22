/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.DecomposableArrangements.Flats

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Central and Affine Hyperplane Arrangements: Foundations and Intersection Lattice

Foundational theory of central and affine hyperplane arrangements over an arbitrary field `K`
(and semirings/rings where natural), modeled directly without proxy structures: central
arrangements as `A : Finset (ℙ K (Module.Dual K V))` via `PaperLib.(hyperplane Projectivization)`,
and indexed affine arrangements as `A : ι → (V →ₗ[K] K) × K` (matching `Face.lean` when `K = ℝ`).

Because `A` is finite, `V ⧸ center A` is automatically finite-dimensional over `K`, yielding rank
monotonicity, product rank additivity, and semimodularity of `Flat A` without `[Module.Finite K V]`.

## Main declarations

- **Center, rank, essentiality, transport**: `center`, `rank`, `IsEssentialCentral`, `mapDual`,
  `mapCentral`, `instModuleFiniteQuotientCenter`.
- **Operations & product**: `localize`, `restrictPoint`, `restrictCentral`, `mapHyperplaneEquiv`,
  `essentializePoint`, `essentialize`, `inlDual`, `inrDual`, `prodCentral`,
  `exists_linearEquiv_prod_essentialize`.
- **Intersection lattice**: `flatFinset`, `Flat`, `Flat.subspace`, `instFintypeFlat`,
  `instPartialOrderFlat`, `instBoundedOrderFlat`, `instLatticeFlat`, `Flat.ofHyperplane`,
  `Flat.rank`, `Flat.rank_lt_of_lt`, `Flat.rank_sup_add_rank_inf_le`, `Flat.localize_inf`,
  `flatOrderIsoMapCentral`.
- **Affine, coning, braid**: `IsNonzeroAffine`, `coneForm`, `infHyperplane`, `cone`,
  `snocLinearEquiv`, `coneCoord`, `braidForm`, `braidCentral`, `braidAffine`.
- **Witnesses**: `coordPlaneZero`, `coordPlaneOne`, `coordPlanesCentral`,
  `not_isEssentialCentral_empty`, `not_isEssentialCentral_singleton_coordPlaneZero`,
  `isEssentialCentral_coordPlanesCentral`, `not_isNonzeroAffine_zero`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open PaperLib.Projectivization (hyperplane hyperplane_def hyperplane_mk
  hyperplane_injective mem_hyperplane_iff_rep finrank_quotient_hyperplane
  localizedArrangement mem_localizedArrangement_iff mem_localizedArrangement_iff_hyperplane)

/-! ### 1. Center, rank, essentiality, and coordinate-free transport -/

section CenterRank
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma subsingleton_quotient_top : Subsingleton (V ⧸ (⊤ : Submodule K V)) :=
  ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ (Submodule.Quotient.eq _).mpr trivial⟩

private lemma mem_map_mkQ_iff_of_le {S T : Submodule K V} (h : S ≤ T) {v : V} :
    S.mkQ v ∈ T.map S.mkQ ↔ v ∈ T := by
  refine ⟨fun hv ↦ ?_, Submodule.mem_map_of_mem⟩
  obtain ⟨u, hu, huv⟩ := Submodule.mem_map.mp hv
  simpa [add_sub_cancel] using Submodule.add_mem T hu (h ((Submodule.Quotient.eq S).mp huv.symm))

/-- The center (intersection of all hyperplanes) of a finite central hyperplane arrangement `A`. -/
def center (A : Finset (ℙ K (Dual K V))) : Submodule K V := ⨅ H ∈ A, (hyperplane H)

lemma center_def (A : Finset (ℙ K (Dual K V))) : center A = ⨅ H ∈ A, (hyperplane H) := by rfl
section
variable {A B : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
@[simp, grind =] theorem mem_center_iff {v : V} : v ∈ center A ↔ ∀ H ∈ A, v ∈ (hyperplane H) := by
  simp [center_def]

theorem le_center_iff {X : Submodule K V} : X ≤ center A ↔ ∀ H ∈ A, X ≤ (hyperplane H) := by
  simp [center_def]

theorem center_le_hyperplane (hH : H ∈ A) : center A ≤ (hyperplane H) :=
  le_center_iff.mp le_rfl H hH

theorem center_mono (h : A ⊆ B) : center B ≤ center A :=
  fun _ hv ↦ mem_center_iff.mpr fun H hH ↦ mem_center_iff.mp hv H (h hH)
end
@[simp] theorem center_empty : center (∅ : Finset (ℙ K (Dual K V))) = ⊤ := by ext v; simp

@[simp] theorem center_singleton (H : ℙ K (Dual K V)) : center {H} = (hyperplane H) := by
  ext v; simp

theorem center_insert [DecidableEq (ℙ K (Dual K V))] (H : ℙ K (Dual K V))
    (A : Finset (ℙ K (Dual K V))) :
    center (insert H A) = (hyperplane H) ⊓ center A := by ext v; simp

theorem center_union [DecidableEq (ℙ K (Dual K V))] (A B : Finset (ℙ K (Dual K V))) :
    center (A ∪ B) = center A ⊓ center B := by ext v; simp [or_imp, forall_and]

private lemma finite_quotient_hyperplane (H : ℙ K (Dual K V)) :
    Module.Finite K (V ⧸ (hyperplane H)) :=
  FiniteDimensional.of_finrank_eq_succ (finrank_quotient_hyperplane H)

private noncomputable def embedInsertQuot [DecidableEq (ℙ K (Dual K V))] (H : ℙ K (Dual K V))
    (A : Finset (ℙ K (Dual K V))) :
    V ⧸ center (insert H A) →ₗ[K] (V ⧸ (hyperplane H)) × (V ⧸ center A) :=
  (center (insert H A)).liftQ ((hyperplane H).mkQ.prod (center A).mkQ)
    (by rw [center_insert, LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ])

private lemma embedInsertQuot_injective [DecidableEq (ℙ K (Dual K V))] (H : ℙ K (Dual K V))
    (A : Finset (ℙ K (Dual K V))) : Function.Injective (embedInsertQuot H A) :=
  LinearMap.ker_eq_bot.mp (by rw [embedInsertQuot, Submodule.ker_liftQ, LinearMap.ker_prod,
    Submodule.ker_mkQ, Submodule.ker_mkQ, ← center_insert, Submodule.mkQ_map_self])

/-- `V ⧸ center A` is automatically finite-dimensional over `K` for any finite arrangement `A`. -/
instance instModuleFiniteQuotientCenter (A : Finset (ℙ K (Dual K V))) :
    Module.Finite K (V ⧸ center A) := by
  classical induction A using Finset.induction_on with
  | empty => rw [center_empty]; have := subsingleton_quotient_top (K := K) (V := V); infer_instance
  | @insert H A _ ih =>
    have := finite_quotient_hyperplane H
    exact Module.Finite.of_injective (embedInsertQuot H A) (embedInsertQuot_injective H A)

/-- The rank of a finite central hyperplane arrangement `A`, `finrank K (V ⧸ center A)`. -/
noncomputable def rank (A : Finset (ℙ K (Dual K V))) : ℕ := finrank K (V ⧸ center A)

lemma rank_def (A : Finset (ℙ K (Dual K V))) : rank A = finrank K (V ⧸ center A) := by rfl

@[simp] theorem rank_empty : rank (∅ : Finset (ℙ K (Dual K V))) = 0 := by
  rw [rank_def, center_empty]; have := subsingleton_quotient_top (K := K) (V := V)
  exact Module.finrank_zero_of_subsingleton

@[simp] theorem rank_singleton (H : ℙ K (Dual K V)) : rank {H} = 1 := by
  rw [rank_def, center_singleton]; exact (finrank_quotient_hyperplane H)

/-- Rank is monotone under inclusion of central arrangements (no finite-dimensionality needed). -/
theorem rank_mono {A B : Finset (ℙ K (Dual K V))} (h : A ⊆ B) : rank A ≤ rank B := by
  rw [rank_def, rank_def]
  exact LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective (center_mono h))
section
variable (A : Finset (ℙ K (Dual K V)))
/-- The rank of a finite central arrangement never exceeds its number of hyperplanes. -/
theorem rank_le_card : rank A ≤ A.card := by
  classical induction A using Finset.induction_on with
  | empty => simp
  | @insert H A hHA ih =>
    have := finite_quotient_hyperplane H
    have hle := LinearMap.finrank_le_finrank_of_injective (embedInsertQuot_injective H A)
    rw [Module.finrank_prod, (finrank_quotient_hyperplane H)] at hle
    rw [rank_def, Finset.card_insert_of_notMem hHA]; rw [rank_def] at ih; omega

/-- For a finite-dimensional ambient space `V`, `rank A + dim (center A) = dim V`. -/
theorem rank_add_finrank_center [Module.Finite K V] :
    rank A + finrank K (center A) = finrank K V := Submodule.finrank_quotient_add_finrank (center A)

/-- In a finite-dimensional space `V`, `rank A ≤ finrank K V`. -/
theorem rank_le_finrank [Module.Finite K V] : rank A ≤ finrank K V := by
  have := rank_add_finrank_center A; omega

/-- Predicate that a finite central hyperplane arrangement `A` is essential (`center A = ⊥`). -/
def IsEssentialCentral : Prop := center A = ⊥

@[simp, grind =] lemma isEssentialCentral_def : IsEssentialCentral A ↔ center A = ⊥ := by rfl

/-- In a finite-dimensional space `V`, `A` is essential iff `rank A = finrank K V`. -/
theorem isEssentialCentral_iff_rank_eq [Module.Finite K V] :
    IsEssentialCentral A ↔ rank A = finrank K V := by
  have := rank_add_finrank_center A; rw [isEssentialCentral_def, ← Submodule.finrank_eq_zero]; omega
end
end CenterRank

section Transport
variable {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

/-- Transport of dual projective points along `e : V ≃ₗ[K] W` via `e.symm.dualMap`, so that
`hyperplane (mapDual e H) = (hyperplane H).map e.toLinearMap`. -/
def mapDual (e : V ≃ₗ[K] W) : ℙ K (Dual K V) ≃ ℙ K (Dual K W) where
  toFun := Projectivization.map e.symm.dualMap.toLinearMap e.symm.dualMap.injective
  invFun := Projectivization.map e.dualMap.toLinearMap e.dualMap.injective
  left_inv H := by
    induction H using Projectivization.ind with | h α hα =>
    change Projectivization.mk K (e.dualMap (e.symm.dualMap α)) _ = Projectivization.mk K α hα
    congr 1; ext v; simp [LinearEquiv.dualMap_apply]
  right_inv H := by
    induction H using Projectivization.ind with | h β hβ =>
    change Projectivization.mk K (e.symm.dualMap (e.dualMap β)) _ = Projectivization.mk K β hβ
    congr 1; ext w; simp [LinearEquiv.dualMap_apply]

@[simp, grind =] theorem mapDual_mk (e : V ≃ₗ[K] W) {α : Dual K V} (hα : α ≠ 0) :
    mapDual e (Projectivization.mk K α hα) =
      Projectivization.mk K (e.symm.dualMap α) (e.symm.dualMap.map_ne_zero_iff.mpr hα) := by rfl

@[simp, grind =] theorem hyperplane_mapDual (e : V ≃ₗ[K] W) (H : ℙ K (Dual K V)) :
    (hyperplane (mapDual e H)) = (hyperplane H).map e.toLinearMap := by
  induction H using Projectivization.ind with | h α hα =>
  ext w; rw [mapDual_mk, hyperplane_mk, hyperplane_mk, LinearMap.mem_ker,
    LinearEquiv.dualMap_apply, Submodule.mem_map_equiv]; rfl

@[simp] theorem mapDual_refl : mapDual (LinearEquiv.refl K V) = Equiv.refl _ := by
  ext H; exact hyperplane_injective (by simp)

theorem mapDual_trans (e₁ : V ≃ₗ[K] W) (e₂ : W ≃ₗ[K] U) :
    mapDual (e₁.trans e₂) = (mapDual e₁).trans (mapDual e₂) := by
  ext H; apply hyperplane_injective
  simp only [Equiv.trans_apply, hyperplane_mapDual, ← Submodule.map_comp]; rfl

@[simp] theorem mapDual_symm (e : V ≃ₗ[K] W) : (mapDual e).symm = mapDual e.symm := by rfl

/-- Coordinate-free pushforward of a finite central arrangement along `e : V ≃ₗ[K] W`. -/
def mapCentral (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) : Finset (ℙ K (Dual K W)) :=
  A.map (mapDual e).toEmbedding

lemma mapCentral_def (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) :
    mapCentral e A = A.map (mapDual e).toEmbedding := by rfl

@[simp, grind =] theorem mem_mapCentral_iff (e : V ≃ₗ[K] W) {A : Finset (ℙ K (Dual K V))}
    {H' : ℙ K (Dual K W)} : H' ∈ mapCentral e A ↔ mapDual e.symm H' ∈ A := by
  simp [mapCentral_def, ← mapDual_symm]

theorem mem_mapCentral_iff_exists (e : V ≃ₗ[K] W) {A : Finset (ℙ K (Dual K V))}
    {H' : ℙ K (Dual K W)} : H' ∈ mapCentral e A ↔ ∃ H ∈ A, mapDual e H = H' := by
  rw [mapCentral_def, Finset.mem_map]; rfl
variable (e : V ≃ₗ[K] W) (A B : Finset (ℙ K (Dual K V)))
@[simp] theorem card_mapCentral : (mapCentral e A).card = A.card := Finset.card_map _

@[simp] theorem mapCentral_empty :
    mapCentral e (∅ : Finset (ℙ K (Dual K V))) = ∅ := by simp [mapCentral_def]

theorem mapCentral_insert [DecidableEq (ℙ K (Dual K V))] [DecidableEq (ℙ K (Dual K W))]
    (H : ℙ K (Dual K V)) : mapCentral e (insert H A) = insert (mapDual e H) (mapCentral e A) := by
  ext H'; simp [mapCentral_def]

theorem mapCentral_union [DecidableEq (ℙ K (Dual K V))] [DecidableEq (ℙ K (Dual K W))] :
    mapCentral e (A ∪ B) = mapCentral e A ∪ mapCentral e B := by ext H'; simp

theorem mapCentral_erase [DecidableEq (ℙ K (Dual K V))] [DecidableEq (ℙ K (Dual K W))]
    (H : ℙ K (Dual K V)) : mapCentral e (A.erase H) = (mapCentral e A).erase (mapDual e H) := by
  ext H'; simp only [Finset.mem_erase, mem_mapCentral_iff, ← mapDual_symm, ne_eq,
    Equiv.symm_apply_eq]

@[simp] theorem mapCentral_refl : mapCentral (LinearEquiv.refl K V) A = A := by ext H; simp

theorem mapCentral_trans (e₁ : V ≃ₗ[K] W) (e₂ : W ≃ₗ[K] U) :
    mapCentral (e₁.trans e₂) A = mapCentral e₂ (mapCentral e₁ A) := by ext H; simp [mapDual_trans]

@[simp] theorem mapCentral_symm_mapCentral : mapCentral e.symm (mapCentral e A) = A := by
  ext H; simp [← mapDual_symm]

/-- Linear equivalences transport the center of a central arrangement by `Submodule.map`. -/
@[simp, grind =] theorem center_mapCentral :
    center (mapCentral e A) = (center A).map e.toLinearMap := by
  ext w; simp only [mem_center_iff, Submodule.mem_map_equiv]
  refine ⟨fun hw H hH ↦ ?_, fun hv H' hH' ↦ ?_⟩
  · have h := hw (mapDual e H) ((mem_mapCentral_iff_exists e).mpr ⟨H, hH, rfl⟩)
    rwa [hyperplane_mapDual, Submodule.mem_map_equiv] at h
  · obtain ⟨H, hH, rfl⟩ := (mem_mapCentral_iff_exists e).mp hH'
    rw [hyperplane_mapDual, Submodule.mem_map_equiv]; exact hv H hH

/-- The rank of a central arrangement is invariant under linear equivalence. -/
@[simp] theorem rank_mapCentral : rank (mapCentral e A) = rank A := by
  rw [rank_def, rank_def, center_mapCentral]
  exact (Submodule.Quotient.equiv (center A) ((center A).map e.toLinearMap) e rfl).finrank_eq.symm

/-- Essentiality of a central arrangement is invariant under linear equivalence. -/
theorem isEssentialCentral_mapCentral_iff :
    IsEssentialCentral (mapCentral e A) ↔ IsEssentialCentral A := by
  rw [isEssentialCentral_def, isEssentialCentral_def, center_mapCentral,
    ← Submodule.map_bot e.toLinearMap]
  exact (Submodule.map_injective_of_injective e.injective).eq_iff
end Transport

/-! ### 2. Localization, restriction, essentialization, and product -/

section Operations
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The localization `A_X = {H ∈ A | X ≤ (hyperplane H)}` of `A` at a subspace `X ≤ V`. -/
noncomputable def localize (A : Finset (ℙ K (Dual K V))) (X : Submodule K V) :
    Finset (ℙ K (Dual K V)) := by classical exact A.filter fun H ↦ X ≤ (hyperplane H)

@[simp, grind =] theorem mem_localize_iff {A : Finset (ℙ K (Dual K V))} {X : Submodule K V}
    {H : ℙ K (Dual K V)} : H ∈ localize A X ↔ H ∈ A ∧ X ≤ (hyperplane H) := by simp [localize]

section
variable (A : Finset (ℙ K (Dual K V)))
lemma localize_def (X : Submodule K V) [DecidablePred fun H : ℙ K (Dual K V) ↦ X ≤ (hyperplane H)] :
    localize A X = A.filter fun H ↦ X ≤ (hyperplane H) := by ext H; simp [localize]

@[simp] theorem localize_empty (X : Submodule K V) :
    localize (∅ : Finset (ℙ K (Dual K V))) X = ∅ := by ext H; simp

theorem localize_subset (X : Submodule K V) : localize A X ⊆ A := fun _ hH ↦
  (mem_localize_iff.mp hH).1

@[simp] theorem localize_bot : localize A ⊥ = A := by ext H; simp

@[simp] theorem localize_top : localize A ⊤ = ∅ := by
  ext H; simp only [mem_localize_iff, Finset.notMem_empty, iff_false, not_and]; intro _ htop
  have h1 := (finrank_quotient_hyperplane H); rw [top_unique htop] at h1
  have := subsingleton_quotient_top (K := K) (V := V)
  rw [Module.finrank_zero_of_subsingleton] at h1; omega

theorem localize_antitone {X Y : Submodule K V} (h : X ≤ Y) : localize A Y ⊆ localize A X :=
  fun _ hH ↦ mem_localize_iff.mpr ⟨(mem_localize_iff.mp hH).1, h.trans (mem_localize_iff.mp hH).2⟩

theorem le_center_localize (X : Submodule K V) : X ≤ center (localize A X) :=
  le_center_iff.mpr fun _ hH ↦ (mem_localize_iff.mp hH).2

theorem localize_eq_self_iff (X : Submodule K V) : localize A X = A ↔ X ≤ center A := by
  rw [Finset.ext_iff, le_center_iff]; simp only [mem_localize_iff, and_iff_left_iff_imp]

/-- Bridge to `PaperLib.localizedArrangement A X.dualAnnihilator`. -/
theorem localize_eq_localizedArrangement_dualAnnihilator (X : Submodule K V) :
    localize A X = localizedArrangement A X.dualAnnihilator := by
  ext H; rw [mem_localize_iff, mem_localizedArrangement_iff,
    hyperplane_def, Submodule.le_dualAnnihilator_iff_le_dualCoannihilator]

/-- Dual bridge: `localize A W.dualCoannihilator = localizedArrangement A W`. -/
theorem localize_dualCoannihilator_eq_localizedArrangement (W : Submodule K (Dual K V))
    [Module.Finite K W] :
    localize A W.dualCoannihilator = localizedArrangement A W := by
  ext H; rw [mem_localize_iff, mem_localizedArrangement_iff_hyperplane]
end
/-- Linear equivalences commute with localization. -/
theorem localize_mapCentral (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) (X : Submodule K V) :
    localize (mapCentral e A) (X.map e.toLinearMap) = mapCentral e (localize A X) := by
  ext H'; rw [mem_localize_iff, mem_mapCentral_iff, mem_mapCentral_iff, mem_localize_iff]
  refine and_congr_right fun _ ↦ ?_
  have hH : H' = mapDual e (mapDual e.symm H') := by simp [← mapDual_symm]
  conv_lhs => rw [hH, hyperplane_mapDual]
  exact Submodule.map_le_map_iff_of_injective e.injective _ _

private lemma restrict_rep_ne_zero {H H' : ℙ K (Dual K V)} (hne : H' ≠ H) :
    H'.rep.comp (hyperplane H).subtype ≠ 0 := by
  intro hzero
  have hle : (hyperplane H) ≤ (hyperplane H') := fun v hv ↦
    mem_hyperplane_iff_rep.mpr (by simpa using LinearMap.congr_fun hzero ⟨v, hv⟩)
  have := finite_quotient_hyperplane H; have := finite_quotient_hyperplane H'
  have hinj : Function.Injective (Submodule.factor hle) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((finrank_quotient_hyperplane H).trans (finrank_quotient_hyperplane H').symm)).mpr
      (Submodule.factor_surjective hle)
  exact hne (hyperplane_injective (le_antisymm hle fun v hv ↦
    (Submodule.Quotient.mk_eq_zero _).mp (hinj (by
      simpa using (Submodule.Quotient.mk_eq_zero _).mpr hv))).symm)

/-- Restriction of `H' ≠ H` to `(hyperplane H)`, restricting `H'.rep` along `subtype`. -/
noncomputable def restrictPoint {H H' : ℙ K (Dual K V)} (hne : H' ≠ H) :
    ℙ K (Dual K ↥(hyperplane H)) :=
  Projectivization.mk K (H'.rep.comp (hyperplane H).subtype) (restrict_rep_ne_zero hne)

@[simp, grind =] theorem hyperplane_restrictPoint {H H' : ℙ K (Dual K V)} (hne : H' ≠ H) :
    (hyperplane (restrictPoint hne)) = (hyperplane H').comap (hyperplane H).subtype := by
  ext ⟨v, hv⟩; rw [restrictPoint, hyperplane_mk, LinearMap.mem_ker, LinearMap.comp_apply,
    Submodule.coe_subtype, Submodule.mem_comap, mem_hyperplane_iff_rep]; rfl

/-- Restriction `A^H` of a central arrangement `A` to the hyperplane `(hyperplane H)`. -/
noncomputable def restrictCentral (A : Finset (ℙ K (Dual K V))) (H : ℙ K (Dual K V)) :
    Finset (ℙ K (Dual K ↥(hyperplane H))) := by
  classical exact (A.erase H).attach.image fun x ↦ restrictPoint (Finset.ne_of_mem_erase x.property)

@[simp, grind =] theorem mem_restrictCentral_iff {A : Finset (ℙ K (Dual K V))}
    {H : ℙ K (Dual K V)} {K' : ℙ K (Dual K ↥(hyperplane H))} :
    K' ∈ restrictCentral A H ↔ ∃ H' ∈ A, ∃ (hne : H' ≠ H), restrictPoint hne = K' := by
  classical
  simp only [restrictCentral, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_erase]
  exact ⟨fun ⟨H', ⟨hn, hA⟩, h⟩ ↦ ⟨H', hA, hn, h⟩, fun ⟨H', hA, hn, h⟩ ↦ ⟨H', ⟨hn, hA⟩, h⟩⟩

theorem card_restrictCentral_le_sub_one {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hH : H ∈ A) : (restrictCentral A H).card ≤ A.card - 1 := by
  classical
  exact Finset.card_image_le.trans (by rw [Finset.card_attach, Finset.card_erase_of_mem hH])
section
variable (A : Finset (ℙ K (Dual K V))) (H : ℙ K (Dual K V))
lemma restrictCentral_def [DecidableEq (ℙ K (Dual K V))]
    [DecidableEq (ℙ K (Dual K ↥(hyperplane H)))] : restrictCentral A H =
    (A.erase H).attach.image fun x ↦ restrictPoint (Finset.ne_of_mem_erase x.property) := by
  classical ext K'; simp [restrictCentral]

@[simp] theorem restrictCentral_empty :
    restrictCentral (∅ : Finset (ℙ K (Dual K V))) H = ∅ := by ext K'; simp

theorem card_restrictCentral_le : (restrictCentral A H).card ≤ A.card := by
  classical
  exact (Finset.card_image_le.trans (by rw [Finset.card_attach])).trans Finset.card_erase_le

/-- The center of `restrictCentral A H` is `(center A).comap (hyperplane H).subtype`. -/
theorem center_restrictCentral :
    center (restrictCentral A H) = (center A).comap (hyperplane H).subtype := by
  ext ⟨v, hv⟩; rw [mem_center_iff, Submodule.mem_comap, Submodule.coe_subtype, mem_center_iff]
  refine ⟨fun h H' hH' ↦ ?_, fun h K' hK' ↦ ?_⟩
  · by_cases hne : H' = H
    · exact hne ▸ hv
    · simpa [hyperplane_restrictPoint] using
        h (restrictPoint hne) (mem_restrictCentral_iff.mpr ⟨H', hH', hne, rfl⟩)
  · obtain ⟨H', hH', hne, rfl⟩ := mem_restrictCentral_iff.mp hK'
    simpa [hyperplane_restrictPoint] using h H' hH'
end
/-- Linear equivalence `↥(hyperplane H) ≃ₗ[K] ↥(hyperplane (mapDual e H))` induced by `e`. -/
def mapHyperplaneEquiv (e : V ≃ₗ[K] W) (H : ℙ K (Dual K V)) :
    ↥(hyperplane H) ≃ₗ[K] ↥(hyperplane (mapDual e H)) where
  toFun v := ⟨e v.val, (hyperplane_mapDual e H).symm ▸ Submodule.mem_map_of_mem v.property⟩
  invFun w := ⟨e.symm w.val,
    (Submodule.mem_map_equiv (hyperplane H)).mp ((hyperplane_mapDual e H) ▸ w.property)⟩
  map_add' _ _ := Subtype.ext (map_add e _ _)
  map_smul' c _ := Subtype.ext (map_smul e c _)
  left_inv v := Subtype.ext (e.symm_apply_apply v.val)
  right_inv w := Subtype.ext (e.apply_symm_apply w.val)

@[simp, grind =] theorem mapHyperplaneEquiv_apply (e : V ≃ₗ[K] W) (H : ℙ K (Dual K V))
    (v : ↥(hyperplane H)) :
    ((mapHyperplaneEquiv e H v : ↥(hyperplane (mapDual e H))) : W) = e v.val := by
  rfl

@[simp, grind =] theorem mapHyperplaneEquiv_symm_apply (e : V ≃ₗ[K] W) (H : ℙ K (Dual K V))
    (w : ↥(hyperplane (mapDual e H))) :
    (((mapHyperplaneEquiv e H).symm w : ↥(hyperplane H)) : V) = e.symm w.val := by rfl

private lemma mapDual_restrictPoint (e : V ≃ₗ[K] W) {H J : ℙ K (Dual K V)} (hne : J ≠ H) :
    mapDual (mapHyperplaneEquiv e H) (restrictPoint hne) =
      restrictPoint (show mapDual e J ≠ mapDual e H from (mapDual e).injective.ne hne) := by
  apply hyperplane_injective; ext w
  rw [hyperplane_mapDual (mapHyperplaneEquiv e H), Submodule.mem_map_equiv]
  simp only [hyperplane_restrictPoint, Submodule.mem_comap, Submodule.coe_subtype,
    mapHyperplaneEquiv_symm_apply, hyperplane_mapDual, Submodule.mem_map_equiv]

/-- Coordinate-free transport commutes with restriction to a hyperplane. -/
theorem restrictCentral_mapCentral (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V)))
    (H : ℙ K (Dual K V)) : restrictCentral (mapCentral e A) (mapDual e H) =
      mapCentral (mapHyperplaneEquiv e H) (restrictCentral A H) := by
  ext K'; rw [mem_restrictCentral_iff, mem_mapCentral_iff_exists]; constructor
  · rintro ⟨J', hJ', hne', rfl⟩; obtain ⟨J, hJ, rfl⟩ := (mem_mapCentral_iff_exists e).mp hJ'
    have hne : J ≠ H := fun heq ↦ hne' (heq ▸ rfl)
    exact ⟨restrictPoint hne, mem_restrictCentral_iff.mpr ⟨J, hJ, hne, rfl⟩,
      mapDual_restrictPoint e hne⟩
  · rintro ⟨K, hK, rfl⟩; obtain ⟨J, hJ, hne, rfl⟩ := mem_restrictCentral_iff.mp hK
    exact ⟨mapDual e J, (mem_mapCentral_iff_exists e).mpr ⟨J, hJ, rfl⟩,
      (mapDual e).injective.ne hne, (mapDual_restrictPoint e hne).symm⟩

private lemma center_le_ker_rep {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)} (hH : H ∈ A) :
    center A ≤ LinearMap.ker H.rep := fun _ hv ↦
  mem_hyperplane_iff_rep.mp (center_le_hyperplane hH hv)

private lemma liftQ_rep_ne_zero (A : Finset (ℙ K (Dual K V))) {H : ℙ K (Dual K V)} (hH : H ∈ A) :
    (center A).liftQ H.rep (center_le_ker_rep hH) ≠ 0 := fun hzero ↦ by
  apply H.rep_ne_zero; ext v; simpa using LinearMap.congr_fun hzero (Submodule.Quotient.mk v)

section Essentialize
variable (A : Finset (ℙ K (Dual K V)))
/-- Projection of `H ∈ A` to the essential quotient `V ⧸ center A`. -/
noncomputable def essentializePoint {H : ℙ K (Dual K V)} (hH : H ∈ A) :
    ℙ K (Dual K (V ⧸ center A)) :=
  Projectivization.mk K ((center A).liftQ H.rep (center_le_ker_rep hH)) (liftQ_rep_ne_zero A hH)

@[simp, grind =] theorem hyperplane_essentializePoint {H : ℙ K (Dual K V)} (hH : H ∈ A) :
    (hyperplane (essentializePoint A hH)) = (hyperplane H).map (center A).mkQ := by
  ext q; induction q using Submodule.Quotient.induction_on with | H v =>
  change Submodule.Quotient.mk v ∈ (hyperplane (essentializePoint A hH)) ↔
    (center A).mkQ v ∈ (hyperplane H).map (center A).mkQ
  rw [essentializePoint, hyperplane_mk, LinearMap.mem_ker, Submodule.liftQ_apply,
    ← mem_hyperplane_iff_rep, mem_map_mkQ_iff_of_le (center_le_hyperplane hH)]

theorem essentializePoint_injective {H₁ H₂ : ℙ K (Dual K V)} (h₁ : H₁ ∈ A) (h₂ : H₂ ∈ A)
    (heq : essentializePoint A h₁ = essentializePoint A h₂) : H₁ = H₂ := by
  apply hyperplane_injective
  have hmap : (hyperplane H₁).map (center A).mkQ = (hyperplane H₂).map (center A).mkQ := by
    rw [← hyperplane_essentializePoint A h₁, ← hyperplane_essentializePoint A h₂, heq]
  ext v; rw [← mem_map_mkQ_iff_of_le (center_le_hyperplane h₁),
    ← mem_map_mkQ_iff_of_le (center_le_hyperplane h₂), hmap]

/-- Essentialization `ess(A)` of a central arrangement `A` in `V ⧸ center A`. -/
noncomputable def essentialize : Finset (ℙ K (Dual K (V ⧸ center A))) := by
  classical exact A.attach.image fun x ↦ essentializePoint A x.property

lemma essentialize_def [DecidableEq (ℙ K (Dual K (V ⧸ center A)))] :
    essentialize A = A.attach.image fun x ↦ essentializePoint A x.property := by
  classical ext H'; simp [essentialize]

@[simp] theorem card_essentialize : (essentialize A).card = A.card := by
  classical
  have hinj : Function.Injective (fun x : {x // x ∈ A} ↦ essentializePoint A x.property) :=
    fun x y h ↦ Subtype.ext (essentializePoint_injective A x.property y.property h)
  rw [essentialize, Finset.card_image_of_injective _ hinj, Finset.card_attach]
end Essentialize
@[simp, grind =] theorem mem_essentialize_iff {A : Finset (ℙ K (Dual K V))}
    {H' : ℙ K (Dual K (V ⧸ center A))} :
    H' ∈ essentialize A ↔ ∃ H, ∃ (hH : H ∈ A), essentializePoint A hH = H' := by
  classical simp [essentialize]
section
variable (A : Finset (ℙ K (Dual K V)))
/-- The essentialization `essentialize A` is always an essential central arrangement. -/
theorem isEssentialCentral_essentialize : IsEssentialCentral (essentialize A) := by
  rw [isEssentialCentral_def]; ext q; simp only [mem_center_iff, Submodule.mem_bot]
  induction q using Submodule.Quotient.induction_on with | H v =>
  refine ⟨fun h ↦ (Submodule.Quotient.mk_eq_zero (center A)).mpr (mem_center_iff.mpr fun H hH ↦
      (mem_map_mkQ_iff_of_le (center_le_hyperplane hH)).mp ?_),
    fun hv _ _ ↦ hv ▸ Submodule.zero_mem _⟩
  simpa [hyperplane_essentializePoint] using
    h (essentializePoint A hH) (mem_essentialize_iff.mpr ⟨H, hH, rfl⟩)

@[simp] theorem rank_essentialize : rank (essentialize A) = rank A := by
  rw [rank_def, rank_def, (isEssentialCentral_def _).mp (isEssentialCentral_essentialize A)]
  exact (Submodule.quotEquivOfEqBot (⊥ : Submodule K (V ⧸ center A)) rfl).finrank_eq
end
end Operations

section Product
variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂]

/-- Pullback of a dual projective point from `V₁` to `V₁ × V₂` along `LinearMap.fst`. -/
def inlDual : ℙ K (Dual K V₁) → ℙ K (Dual K (V₁ × V₂)) :=
  Projectivization.map (LinearMap.fst K V₁ V₂).dualMap
    (LinearMap.dualMap_injective_of_surjective Prod.fst_surjective)

/-- Pullback of a dual projective point from `V₂` to `V₁ × V₂` along `LinearMap.snd`. -/
def inrDual : ℙ K (Dual K V₂) → ℙ K (Dual K (V₁ × V₂)) :=
  Projectivization.map (LinearMap.snd K V₁ V₂).dualMap
    (LinearMap.dualMap_injective_of_surjective Prod.snd_surjective)

theorem inlDual_injective : Function.Injective (inlDual (K := K) (V₁ := V₁) (V₂ := V₂)) :=
  Projectivization.map_injective _ _

theorem inrDual_injective : Function.Injective (inrDual (K := K) (V₁ := V₁) (V₂ := V₂)) :=
  Projectivization.map_injective _ _

@[simp, grind =] theorem hyperplane_inlDual (H₁ : ℙ K (Dual K V₁)) :
    (hyperplane (inlDual (V₂ := V₂) H₁)) = (hyperplane H₁).prod ⊤ := by
  induction H₁ using Projectivization.ind with | h α hα =>
  ext ⟨v₁, v₂⟩
  change (v₁, v₂) ∈ (hyperplane (Projectivization.mk K ((LinearMap.fst K V₁ V₂).dualMap α) _)) ↔ _
  rw [hyperplane_mk, hyperplane_mk, Submodule.mem_prod]; simp [LinearMap.dualMap_apply]

@[simp, grind =] theorem hyperplane_inrDual (H₂ : ℙ K (Dual K V₂)) :
    (hyperplane (inrDual (V₁ := V₁) H₂)) = (⊤ : Submodule K V₁).prod (hyperplane H₂) := by
  induction H₂ using Projectivization.ind with | h β hβ =>
  ext ⟨v₁, v₂⟩
  change (v₁, v₂) ∈ (hyperplane (Projectivization.mk K ((LinearMap.snd K V₁ V₂).dualMap β) _)) ↔ _
  rw [hyperplane_mk, hyperplane_mk, Submodule.mem_prod]; simp [LinearMap.dualMap_apply]

theorem inlDual_ne_inrDual (H₁ : ℙ K (Dual K V₁)) (H₂ : ℙ K (Dual K V₂)) :
    inlDual H₁ ≠ inrDual H₂ := by
  intro heq; have hplane := congrArg hyperplane heq
  rw [hyperplane_inlDual, hyperplane_inrDual] at hplane
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : V₁, H₁.rep v₁ ≠ 0 := by
    by_contra h; push Not at h; exact H₁.rep_ne_zero (LinearMap.ext h)
  have hmem : (v₁, (0 : V₂)) ∈ (⊤ : Submodule K V₁).prod (hyperplane H₂) :=
    Submodule.mem_prod.mpr ⟨trivial, Submodule.zero_mem _⟩
  rw [← hplane, Submodule.mem_prod] at hmem; exact hv₁ (mem_hyperplane_iff_rep.mp hmem.1)

variable (A₁ : Finset (ℙ K (Dual K V₁))) (A₂ : Finset (ℙ K (Dual K V₂)))
theorem disjoint_map_inlDual_inrDual :
    Disjoint (A₁.map ⟨inlDual, inlDual_injective⟩) (A₂.map ⟨inrDual, inrDual_injective⟩) := by
  rw [Finset.disjoint_left]; intro H h₁ h₂
  obtain ⟨H₁, -, rfl⟩ := Finset.mem_map.mp h₁; obtain ⟨H₂, -, heq⟩ := Finset.mem_map.mp h₂
  exact inlDual_ne_inrDual H₁ H₂ heq.symm

/-- Direct product `A₁ × A₂` of two central hyperplane arrangements in `V₁ × V₂`. -/
def prodCentral : Finset (ℙ K (Dual K (V₁ × V₂))) :=
  (A₁.map ⟨inlDual, inlDual_injective⟩).disjUnion
    (A₂.map ⟨inrDual, inrDual_injective⟩) (disjoint_map_inlDual_inrDual A₁ A₂)

lemma prodCentral_def : prodCentral A₁ A₂ = (A₁.map ⟨inlDual, inlDual_injective⟩).disjUnion
    (A₂.map ⟨inrDual, inrDual_injective⟩) (disjoint_map_inlDual_inrDual A₁ A₂) := by rfl

@[simp] theorem card_prodCentral : (prodCentral A₁ A₂).card = A₁.card + A₂.card := by
  simp [prodCentral_def]

@[simp, grind =] theorem mem_prodCentral_iff {A₁ : Finset (ℙ K (Dual K V₁))}
    {A₂ : Finset (ℙ K (Dual K V₂))} {H : ℙ K (Dual K (V₁ × V₂))} :
    H ∈ prodCentral A₁ A₂ ↔ (∃ H₁ ∈ A₁, inlDual H₁ = H) ∨ (∃ H₂ ∈ A₂, inrDual H₂ = H) := by
  simp [prodCentral_def]

@[simp] theorem center_prodCentral :
    center (prodCentral A₁ A₂) = (center A₁).prod (center A₂) := by
  ext ⟨v₁, v₂⟩; rw [mem_center_iff, Submodule.mem_prod, mem_center_iff, mem_center_iff]
  refine ⟨fun h ↦ ⟨fun H₁ h₁ ↦ ?_, fun H₂ h₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ H hH ↦ ?_⟩
  · simpa [hyperplane_inlDual] using h (inlDual H₁) (mem_prodCentral_iff.mpr (Or.inl ⟨H₁, h₁, rfl⟩))
  · simpa [hyperplane_inrDual] using h (inrDual H₂) (mem_prodCentral_iff.mpr (Or.inr ⟨H₂, h₂, rfl⟩))
  · rcases mem_prodCentral_iff.mp hH with ⟨H₁, hH₁, rfl⟩ | ⟨H₂, hH₂, rfl⟩
    · rw [hyperplane_inlDual, Submodule.mem_prod]; exact ⟨h₁ H₁ hH₁, trivial⟩
    · rw [hyperplane_inrDual, Submodule.mem_prod]; exact ⟨trivial, h₂ H₂ hH₂⟩

/-- Rank is additive on direct products of central arrangements. -/
@[simp] theorem rank_prodCentral : rank (prodCentral A₁ A₂) = rank A₁ + rank A₂ := by
  rw [rank_def, rank_def, rank_def, center_prodCentral]
  let f := LinearMap.prodMap (center A₁).mkQ (center A₂).mkQ
  have hker : LinearMap.ker f = (center A₁).prod (center A₂) := by
    ext ⟨v₁, v₂⟩; simp [f, Submodule.mem_prod]
  let g := ((center A₁).prod (center A₂)).liftQ f hker.ge
  have hbij : Function.Bijective g :=
    ⟨LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]),
      fun ⟨q₁, q₂⟩ ↦ by
        obtain ⟨v₁, rfl⟩ := Submodule.mkQ_surjective (center A₁) q₁
        obtain ⟨v₂, rfl⟩ := Submodule.mkQ_surjective (center A₂) q₂
        exact ⟨Submodule.Quotient.mk (v₁, v₂), rfl⟩⟩
  rw [(LinearEquiv.ofBijective g hbij).finrank_eq, Module.finrank_prod]

/-- Every central arrangement splits off its center as a direct product with `∅` on `center A`. -/
theorem exists_linearEquiv_prod_essentialize {V : Type*} [AddCommGroup V] [Module K V]
    (A : Finset (ℙ K (Dual K V))) : ∃ e : V ≃ₗ[K] ((V ⧸ center A) × ↥(center A)),
      mapCentral e A = prodCentral (essentialize A) ∅ := by
  obtain ⟨q, hq⟩ := (center A).exists_isCompl
  let e : V ≃ₗ[K] ((V ⧸ center A) × ↥(center A)) :=
    (((Submodule.quotientEquivOfIsCompl (center A) q hq).prodCongr (LinearEquiv.refl K _)).trans
      (Submodule.prodEquivOfIsCompl q (center A) hq.symm)).symm
  have hmkQ : ∀ p : (V ⧸ center A) × ↥(center A), (center A).mkQ (e.symm p) = p.1 := by
    rintro ⟨x, c⟩
    change (center A).mkQ ((Submodule.quotientEquivOfIsCompl (center A) q hq x : V) + c.val) = x
    rw [map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero (center A)).mpr c.property, add_zero]
    exact Submodule.mk_quotientEquivOfIsCompl_apply hq x
  have hpt : ∀ {H : ℙ K (Dual K V)} (hH : H ∈ A),
      mapDual e H = inlDual (essentializePoint A hH) := fun {H} hH ↦ by
    apply hyperplane_injective; ext ⟨x, c⟩
    rw [hyperplane_mapDual, hyperplane_inlDual, hyperplane_essentializePoint, Submodule.mem_prod,
      Submodule.mem_map_equiv]
    refine ⟨fun hv ↦ ⟨?_, trivial⟩, fun ⟨hx, _⟩ ↦ ?_⟩
    · simpa [hmkQ (x, c)] using Submodule.mem_map_of_mem (f := (center A).mkQ) hv
    · obtain ⟨v, hv, hvx⟩ := Submodule.mem_map.mp hx
      have hdiff : e.symm (x, c) - v ∈ center A :=
        (Submodule.Quotient.eq (center A)).mp ((hmkQ (x, c)).trans hvx.symm)
      simpa [add_sub_cancel] using Submodule.add_mem _ hv (center_le_hyperplane hH hdiff)
  refine ⟨e, ?_⟩; ext H'; rw [mem_mapCentral_iff_exists, mem_prodCentral_iff]
  simp only [Finset.notMem_empty, false_and, exists_false, or_false, mem_essentialize_iff]
  exact ⟨fun ⟨H, hH, h⟩ ↦ ⟨essentializePoint A hH, ⟨H, hH, rfl⟩, (hpt hH).symm.trans h⟩,
    fun ⟨_, ⟨H, hH, rfl⟩, h⟩ ↦ ⟨H, hH, (hpt hH).trans h⟩⟩
end Product

/-! ### 3. Intersection lattice `Flat A` -/

section FlatLattice
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The finite set of all flats (intersections of subsets of `A`) of a central arrangement `A`. -/
noncomputable def flatFinset (A : Finset (ℙ K (Dual K V))) : Finset (Submodule K V) := by
  classical exact A.powerset.image fun S ↦ ⨅ H ∈ S, (hyperplane H)

@[simp, grind =] theorem mem_flatFinset_iff {A : Finset (ℙ K (Dual K V))} {X : Submodule K V} :
    X ∈ flatFinset A ↔ ∃ S ⊆ A, center S = X := by classical simp [flatFinset, center_def]

/-- A subspace `X ≤ V` is a flat of `A` iff it is the center of its localization. -/
theorem mem_flatFinset_iff_center_localize {A : Finset (ℙ K (Dual K V))} {X : Submodule K V} :
    X ∈ flatFinset A ↔ center (localize A X) = X := by
  rw [mem_flatFinset_iff]
  refine ⟨fun ⟨S, hSA, hSX⟩ ↦ hSX ▸ le_antisymm
    (center_mono fun H hH ↦ mem_localize_iff.mpr ⟨hSA hH, center_le_hyperplane hH⟩)
    (le_center_localize A (center S)), fun h ↦ ⟨localize A X, localize_subset A X, h⟩⟩

theorem hyperplane_mem_flatFinset {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hH : H ∈ A) : (hyperplane H) ∈ flatFinset A :=
  mem_flatFinset_iff.mpr ⟨{H}, Finset.singleton_subset_iff.mpr hH, center_singleton H⟩

theorem inf_mem_flatFinset {A : Finset (ℙ K (Dual K V))} {X Y : Submodule K V}
    (hX : X ∈ flatFinset A) (hY : Y ∈ flatFinset A) : X ⊓ Y ∈ flatFinset A := by
  classical
  obtain ⟨S, hS, rfl⟩ := mem_flatFinset_iff.mp hX; obtain ⟨T, hT, rfl⟩ := mem_flatFinset_iff.mp hY
  exact mem_flatFinset_iff.mpr ⟨S ∪ T, Finset.union_subset hS hT, center_union S T⟩

theorem center_le_of_mem_flatFinset {A : Finset (ℙ K (Dual K V))} {X : Submodule K V}
    (hX : X ∈ flatFinset A) : center A ≤ X :=
  let ⟨_, hS, hSX⟩ := mem_flatFinset_iff.mp hX; hSX ▸ center_mono hS
section
variable (A : Finset (ℙ K (Dual K V)))
lemma flatFinset_def [DecidableEq (Submodule K V)] :
    flatFinset A = A.powerset.image fun S ↦ ⨅ H ∈ S, (hyperplane H) := by
  classical ext X; simp [flatFinset]

theorem top_mem_flatFinset : (⊤ : Submodule K V) ∈ flatFinset A :=
  mem_flatFinset_iff.mpr ⟨∅, Finset.empty_subset A, center_empty⟩

theorem center_mem_flatFinset : center A ∈ flatFinset A :=
  mem_flatFinset_iff.mpr ⟨A, Finset.Subset.rfl, rfl⟩

theorem center_localize_mem_flatFinset (X : Submodule K V) :
    center (localize A X) ∈ flatFinset A :=
  mem_flatFinset_iff.mpr ⟨localize A X, localize_subset A X, rfl⟩

/-- The intersection lattice `L(A)` of a central arrangement `A`, ordered by reverse inclusion
(`X ≤ Y ↔ Y.subspace ≤ X.subspace`). -/
@[expose] def Flat : Type _ := {X : (Submodule K V)ᵒᵈ // OrderDual.ofDual X ∈ flatFinset A}
end
variable {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
/-- The underlying linear subspace of a flat `X : Flat A`. -/
@[expose] def Flat.subspace (X : Flat A) : Submodule K V := OrderDual.ofDual X.val

lemma Flat.subspace_def (X : Flat A) : X.subspace = OrderDual.ofDual X.val := rfl

@[ext] theorem Flat.ext {X Y : Flat A} (h : X.subspace = Y.subspace) : X = Y :=
  Subtype.ext (OrderDual.ofDual_inj.mp h)

theorem Flat.subspace_injective (A : Finset (ℙ K (Dual K V))) :
    Function.Injective (Flat.subspace (A := A)) := fun _ _ h ↦ Flat.ext h

theorem Flat.subspace_mem_flatFinset (X : Flat A) : X.subspace ∈ flatFinset A := X.property

/-- Every flat is the center of its localization. -/
theorem center_localize_flat (X : Flat A) : center (localize A X.subspace) = X.subspace :=
  mem_flatFinset_iff_center_localize.mp X.property

theorem Flat.center_le_subspace (X : Flat A) : center A ≤ X.subspace :=
  center_le_of_mem_flatFinset X.property

/-- Every finite central hyperplane arrangement has finitely many flats. -/
noncomputable instance instFintypeFlat (A : Finset (ℙ K (Dual K V))) : Fintype (Flat A) :=
  Fintype.ofEquiv {X : Submodule K V // X ∈ flatFinset A}
    { toFun := fun X ↦ ⟨OrderDual.toDual X.val, X.property⟩, invFun :=
      fun X ↦ ⟨X.subspace, X.property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Reverse-inclusion partial order on `Flat A`. -/
instance instPartialOrderFlat (A : Finset (ℙ K (Dual K V))) : PartialOrder (Flat A) :=
  Subtype.partialOrder _

@[simp, grind =] theorem Flat.le_iff {X Y : Flat A} : X ≤ Y ↔ Y.subspace ≤ X.subspace := by rfl

@[simp, grind =] theorem Flat.lt_iff {X Y : Flat A} : X < Y ↔ Y.subspace < X.subspace := by rfl

section FlatInstances
variable (A : Finset (ℙ K (Dual K V)))
/-- Bounded-order structure on `Flat A` (`⊥` is `⊤`, `⊤` is `center A`). -/
instance instBoundedOrderFlat : BoundedOrder (Flat A) where
  bot := ⟨OrderDual.toDual ⊤, top_mem_flatFinset A⟩
  bot_le _ := Flat.le_iff.mpr le_top
  top := ⟨OrderDual.toDual (center A), center_mem_flatFinset A⟩
  le_top X := Flat.le_iff.mpr X.center_le_subspace

@[simp, grind =] theorem Flat.subspace_bot : (⊥ : Flat A).subspace = ⊤ := by rfl

@[simp, grind =] theorem Flat.subspace_top : (⊤ : Flat A).subspace = center A := by rfl

/-- Lattice structure on `Flat A`: join is `X.subspace ⊓ Y.subspace`, and meet is
`center (localize A (X.subspace ⊔ Y.subspace))`. -/
noncomputable instance instLatticeFlat : Lattice (Flat A) :=
  { instPartialOrderFlat A with
    sup := fun X Y ↦ ⟨OrderDual.toDual (X.subspace ⊓ Y.subspace),
      inf_mem_flatFinset X.property Y.property⟩
    le_sup_left := fun _ _ ↦ Flat.le_iff.mpr inf_le_left
    le_sup_right := fun _ _ ↦ Flat.le_iff.mpr inf_le_right
    sup_le := fun _ _ _ hX hY ↦ Flat.le_iff.mpr (le_inf (Flat.le_iff.mp hX) (Flat.le_iff.mp hY))
    inf := fun X Y ↦ ⟨OrderDual.toDual (center (localize A (X.subspace ⊔ Y.subspace))),
      center_localize_mem_flatFinset A _⟩
    inf_le_left := fun X Y ↦
      Flat.le_iff.mpr (le_sup_left.trans (le_center_localize A (X.subspace ⊔ Y.subspace)))
    inf_le_right := fun X Y ↦
      Flat.le_iff.mpr (le_sup_right.trans (le_center_localize A (X.subspace ⊔ Y.subspace)))
    le_inf := fun Z _ _ hZX hZY ↦ Flat.le_iff.mpr <|
      (center_mono (localize_antitone A
        (sup_le (Flat.le_iff.mp hZX) (Flat.le_iff.mp hZY)))).trans_eq (center_localize_flat Z) }

/-- The atom of `Flat A` determined by a hyperplane `H ∈ A`. -/
def Flat.ofHyperplane {H : ℙ K (Dual K V)} (hH : H ∈ A) : Flat A :=
  ⟨OrderDual.toDual (hyperplane H), hyperplane_mem_flatFinset hH⟩

@[simp, grind =] theorem Flat.subspace_ofHyperplane (hH : H ∈ A) :
    (Flat.ofHyperplane A hH).subspace = (hyperplane H) := by rfl
end FlatInstances

@[simp, grind =] theorem Flat.subspace_sup (X Y : Flat A) :
    (X ⊔ Y).subspace = X.subspace ⊓ Y.subspace := by rfl

@[simp, grind =] theorem Flat.subspace_inf (X Y : Flat A) :
    (X ⊓ Y).subspace = center (localize A (X.subspace ⊔ Y.subspace)) := by rfl

/-- Every quotient `V ⧸ X.subspace` by a flat `X : Flat A` is finite-dimensional over `K`. -/
instance instModuleFiniteQuotientFlat (X : Flat A) : Module.Finite K (V ⧸ X.subspace) :=
  Module.Finite.of_surjective (Submodule.factor X.center_le_subspace)
    (Submodule.factor_surjective X.center_le_subspace)

/-- The rank (codimension) of a flat `X : Flat A`, `finrank K (V ⧸ X.subspace)`. -/
noncomputable def Flat.rank (X : Flat A) : ℕ := finrank K (V ⧸ X.subspace)

lemma Flat.rank_def (X : Flat A) : X.rank = finrank K (V ⧸ X.subspace) := by rfl
section
variable (A : Finset (ℙ K (Dual K V)))
@[simp] theorem Flat.rank_bot : (⊥ : Flat A).rank = 0 := by
  rw [Flat.rank_def, Flat.subspace_bot]; have := subsingleton_quotient_top (K := K) (V := V)
  exact Module.finrank_zero_of_subsingleton

@[simp] theorem Flat.rank_top : (⊤ : Flat A).rank = HyperplaneArrangement.rank A := by rfl

@[simp] theorem Flat.rank_ofHyperplane (hH : H ∈ A) : (Flat.ofHyperplane A hH).rank = 1 := by
  rw [Flat.rank_def, Flat.subspace_ofHyperplane]; exact (finrank_quotient_hyperplane H)
end
private lemma flat_rank_add_finrank_map (X : Flat A) :
    X.rank + finrank K (X.subspace.map (center A).mkQ) = rank A := by
  have heq : X.rank = finrank K ((V ⧸ center A) ⧸ (X.subspace.map (center A).mkQ)) :=
    (Submodule.quotientQuotientEquivQuotient (center A) X.subspace
      X.center_le_subspace).finrank_eq.symm
  rw [heq, rank_def]; exact Submodule.finrank_quotient_add_finrank (X.subspace.map (center A).mkQ)

theorem Flat.rank_mono {X Y : Flat A} (h : X ≤ Y) : X.rank ≤ Y.rank := by
  rw [Flat.rank_def, Flat.rank_def]
  exact LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective (Flat.le_iff.mp h))

/-- Strictly larger flats in `Flat A` have strictly larger rank. -/
theorem Flat.rank_lt_of_lt {X Y : Flat A} (h : X < Y) : X.rank < Y.rank := by
  have hlt_map : Y.subspace.map (center A).mkQ < X.subspace.map (center A).mkQ := by
    refine lt_of_le_of_ne (Submodule.map_mono (Flat.le_iff.mp h.le)) fun heq ↦
      h.ne (Flat.ext (Submodule.ext fun v ↦ ?_))
    rw [← mem_map_mkQ_iff_of_le X.center_le_subspace,
      ← mem_map_mkQ_iff_of_le Y.center_le_subspace, heq]
  have := Submodule.finrank_lt_finrank_of_lt hlt_map
  have := flat_rank_add_finrank_map X; have := flat_rank_add_finrank_map Y; omega

/-- Upper semimodularity of `Flat A`: `(X ⊔ Y).rank + (X ⊓ Y).rank ≤ X.rank + Y.rank`. -/
theorem Flat.rank_sup_add_rank_inf_le (X Y : Flat A) :
    (X ⊔ Y).rank + (X ⊓ Y).rank ≤ X.rank + Y.rank := by
  let pX := X.subspace.map (center A).mkQ; let pY := Y.subspace.map (center A).mkQ
  have hinf_eq : (X ⊔ Y).subspace.map (center A).mkQ = pX ⊓ pY := by
    ext q; induction q using Submodule.Quotient.induction_on with | H v =>
    change (center A).mkQ v ∈ (X ⊔ Y).subspace.map (center A).mkQ ↔
      (center A).mkQ v ∈ pX ∧ (center A).mkQ v ∈ pY
    rw [mem_map_mkQ_iff_of_le (X ⊔ Y).center_le_subspace,
      mem_map_mkQ_iff_of_le X.center_le_subspace, mem_map_mkQ_iff_of_le Y.center_le_subspace,
      Flat.subspace_sup, Submodule.mem_inf]
  have hsup_le : pX ⊔ pY ≤ (X ⊓ Y).subspace.map (center A).mkQ := by
    rw [← Submodule.map_sup, Flat.subspace_inf]
    exact Submodule.map_mono (le_center_localize A (X.subspace ⊔ Y.subspace))
  have := Submodule.finrank_sup_add_finrank_inf_eq pX pY; have := Submodule.finrank_mono hsup_le
  have : X.rank + finrank K pX = HyperplaneArrangement.rank A := flat_rank_add_finrank_map X
  have : Y.rank + finrank K pY = HyperplaneArrangement.rank A := flat_rank_add_finrank_map Y
  have : (X ⊔ Y).rank + finrank K ↥(pX ⊓ pY) = HyperplaneArrangement.rank A := by
    rw [← hinf_eq]; exact flat_rank_add_finrank_map (X ⊔ Y)
  have := flat_rank_add_finrank_map (X ⊓ Y); omega

/-- Localizing `A` at the meet `X ⊓ Y` intersects the localizations at `X` and `Y`. -/
theorem Flat.localize_inf [DecidableEq (ℙ K (Dual K V))] (X Y : Flat A) :
    localize A (X ⊓ Y).subspace = localize A X.subspace ∩ localize A Y.subspace := by
  ext H
  rw [mem_localize_iff, Finset.mem_inter, mem_localize_iff, mem_localize_iff, Flat.subspace_inf]
  refine ⟨fun ⟨hA, hle⟩ ↦ ?_, fun ⟨⟨hA, hX⟩, ⟨_, hY⟩⟩ ↦
    ⟨hA, center_le_hyperplane (mem_localize_iff.mpr ⟨hA, sup_le hX hY⟩)⟩⟩
  have hXY := (le_center_localize A (X.subspace ⊔ Y.subspace)).trans hle
  exact ⟨⟨hA, le_sup_left.trans hXY⟩, ⟨hA, le_sup_right.trans hXY⟩⟩

private lemma map_mem_flatFinset (e : V ≃ₗ[K] W) {X : Submodule K V} (hX : X ∈ flatFinset A) :
    X.map e.toLinearMap ∈ flatFinset (mapCentral e A) := by
  obtain ⟨S, hS, rfl⟩ := mem_flatFinset_iff.mp hX
  refine mem_flatFinset_iff.mpr ⟨mapCentral e S, fun H' hH' ↦ ?_, center_mapCentral e S⟩
  obtain ⟨H, hH, rfl⟩ := (mem_mapCentral_iff_exists e).mp hH'
  exact (mem_mapCentral_iff_exists e).mpr ⟨H, hS hH, rfl⟩

/-- Order isomorphism between the intersection lattices of `A` and `mapCentral e A`. -/
def flatOrderIsoMapCentral (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) :
    Flat A ≃o Flat (mapCentral e A) where
  toFun X := ⟨OrderDual.toDual (X.subspace.map e.toLinearMap), map_mem_flatFinset e X.property⟩
  invFun Y := ⟨OrderDual.toDual (Y.subspace.map e.symm.toLinearMap), by
    simpa [mapCentral_symm_mapCentral] using map_mem_flatFinset e.symm Y.subspace_mem_flatFinset⟩
  left_inv X := Flat.ext (by
    change (X.subspace.map e.toLinearMap).map e.symm.toLinearMap = X.subspace; ext v; simp)
  right_inv Y := Flat.ext (by
    change (Y.subspace.map e.symm.toLinearMap).map e.toLinearMap = Y.subspace; ext w; simp)
  map_rel_iff' := fun {X₁ X₂} ↦
    Submodule.map_le_map_iff_of_injective e.injective X₂.subspace X₁.subspace
section
variable (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V)))
@[simp, grind =] theorem subspace_flatOrderIsoMapCentral (X : Flat A) :
    (flatOrderIsoMapCentral e A X).subspace = X.subspace.map e.toLinearMap := by rfl

@[simp, grind =] theorem subspace_flatOrderIsoMapCentral_symm (Y : Flat (mapCentral e A)) :
    ((flatOrderIsoMapCentral e A).symm Y).subspace = Y.subspace.map e.symm.toLinearMap := by rfl
end
private lemma map_mkQ_mem_flatFinset_essentialize {A : Finset (ℙ K (Dual K V))}
    {X : Submodule K V} (hX : X ∈ flatFinset A) :
    X.map (center A).mkQ ∈ flatFinset (essentialize A) := by
  classical
  obtain ⟨S, hSA, rfl⟩ := mem_flatFinset_iff.mp hX
  let S' := S.attach.image fun x ↦ essentializePoint A (hSA x.property)
  refine mem_flatFinset_iff.mpr ⟨S', fun H' hH' ↦
    let ⟨x, _, hx⟩ :=
      Finset.mem_image.mp hH'; mem_essentialize_iff.mpr ⟨x.val, hSA x.property, hx⟩, ?_⟩
  ext q; induction q using Submodule.Quotient.induction_on with | H v =>
  change (center A).mkQ v ∈ center S' ↔ (center A).mkQ v ∈ (center S).map (center A).mkQ
  rw [mem_center_iff, mem_map_mkQ_iff_of_le (center_mono hSA), mem_center_iff]
  refine ⟨fun h H hHS ↦ ?_, fun h H' hH' ↦ ?_⟩
  · have hv := h _ (Finset.mem_image.mpr ⟨⟨H, hHS⟩, Finset.mem_attach _ _, rfl⟩)
    rwa [hyperplane_essentializePoint,
      mem_map_mkQ_iff_of_le (center_le_hyperplane (hSA hHS))] at hv
  · obtain ⟨⟨H, hHS⟩, -, rfl⟩ := Finset.mem_image.mp hH'
    rw [hyperplane_essentializePoint, mem_map_mkQ_iff_of_le (center_le_hyperplane (hSA hHS))]
    exact h H hHS

private lemma comap_mkQ_mem_flatFinset {A : Finset (ℙ K (Dual K V))}
    {Y : Submodule K (V ⧸ center A)} (hY : Y ∈ flatFinset (essentialize A)) :
    Y.comap (center A).mkQ ∈ flatFinset A := by
  classical
  obtain ⟨T, hT, rfl⟩ := mem_flatFinset_iff.mp hY
  let S := (A.attach.filter fun x ↦ essentializePoint A x.property ∈ T).image Subtype.val
  refine mem_flatFinset_iff.mpr ⟨S, fun H hH ↦
    let ⟨x, _, hx⟩ := Finset.mem_image.mp hH
    hx ▸ x.property, ?_⟩
  ext v; rw [mem_center_iff, Submodule.mem_comap, mem_center_iff]
  refine ⟨fun h H' hH' ↦ ?_, fun h H hHS ↦ ?_⟩
  · obtain ⟨H, hHA, rfl⟩ := mem_essentialize_iff.mp (hT hH')
    rw [hyperplane_essentializePoint, mem_map_mkQ_iff_of_le (center_le_hyperplane hHA)]
    exact h H (Finset.mem_image.mpr ⟨⟨H, hHA⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hH'⟩, rfl⟩)
  · obtain ⟨⟨H', hHA⟩, hx, rfl⟩ := Finset.mem_image.mp hHS
    have hv := h _ (Finset.mem_filter.mp hx).2
    rwa [hyperplane_essentializePoint, mem_map_mkQ_iff_of_le (center_le_hyperplane hHA)] at hv

/-- Order isomorphism between `Flat A` and `Flat (essentialize A)` induced by `(center A).mkQ`. -/
noncomputable def flatOrderIsoEssentialize (A : Finset (ℙ K (Dual K V))) :
    Flat A ≃o Flat (essentialize A) where
  toFun X := ⟨OrderDual.toDual (X.subspace.map (center A).mkQ),
    map_mkQ_mem_flatFinset_essentialize X.property⟩
  invFun Y := ⟨OrderDual.toDual (Y.subspace.comap (center A).mkQ),
    comap_mkQ_mem_flatFinset Y.property⟩
  left_inv X := Flat.ext (Submodule.ext fun _ ↦
    mem_map_mkQ_iff_of_le (S := center A) (T := X.subspace) X.center_le_subspace)
  right_inv Y := Flat.ext (Submodule.map_comap_eq_self
    (by simp [LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective (center A))]))
  map_rel_iff' := fun {X₁ _} ↦ ⟨fun h _ hv ↦ (mem_map_mkQ_iff_of_le X₁.center_le_subspace).mp
    (h (Submodule.mem_map_of_mem hv)), Submodule.map_mono⟩

@[simp, grind =] theorem subspace_flatOrderIsoEssentialize (A : Finset (ℙ K (Dual K V)))
    (X : Flat A) : (flatOrderIsoEssentialize A X).subspace = X.subspace.map (center A).mkQ := by rfl

@[simp, grind =] theorem subspace_flatOrderIsoEssentialize_symm (A : Finset (ℙ K (Dual K V)))
    (Y : Flat (essentialize A)) :
    ((flatOrderIsoEssentialize A).symm Y).subspace = Y.subspace.comap (center A).mkQ := by rfl
end FlatLattice

/-! ### 4. Affine arrangements, coning, and coordinate braid arrangement -/

section Affine
variable {K V ι : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
/-- Predicate that every affine hyperplane `(f_i, c_i)` in `A` has a nonzero linear functional. -/
def IsNonzeroAffine (A : ι → (V →ₗ[K] K) × K) : Prop := ∀ i, (A i).1 ≠ 0

@[simp, grind =] lemma isNonzeroAffine_def (A : ι → (V →ₗ[K] K) × K) :
    IsNonzeroAffine A ↔ ∀ i, (A i).1 ≠ 0 := by rfl
end Affine

section ConeForm
variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
/-- Homogenizing linear form `(v, z) ↦ h.1 v - h.2 * z` on `V × K`. -/
def coneForm (h : (V →ₗ[K] K) × K) : Dual K (V × K) :=
  h.1.comp (LinearMap.fst K V K) - h.2 • LinearMap.snd K V K

lemma coneForm_def (h : (V →ₗ[K] K) × K) :
    coneForm h = h.1.comp (LinearMap.fst K V K) - h.2 • LinearMap.snd K V K := by rfl

@[simp, grind =] theorem coneForm_apply (h : (V →ₗ[K] K) × K) (v : V) (z : K) :
    coneForm h (v, z) = h.1 v - h.2 * z := by simp [coneForm_def]

theorem coneForm_ne_zero {h : (V →ₗ[K] K) × K} (hh : h.1 ≠ 0) : coneForm h ≠ 0 := fun hzero ↦
  hh (LinearMap.ext fun v ↦ by simpa using LinearMap.congr_fun hzero (v, 0))
end ConeForm

section Cone
private lemma snd_ne_zero (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    (LinearMap.snd K V K : Dual K (V × K)) ≠ 0 := fun h ↦ by
  have := LinearMap.congr_fun h (0, 1); simp at this

/-- The hyperplane at infinity `{(v, z) ∈ V × K | z = 0}` in `ℙ K (Dual K (V × K))`. -/
def infHyperplane (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : ℙ K (Dual K (V × K)) :=
  Projectivization.mk K (LinearMap.snd K V K) (snd_ne_zero K V)

@[simp, grind =] theorem hyperplane_infHyperplane (K V : Type*) [Field K] [AddCommGroup V]
    [Module K V] : (hyperplane (infHyperplane K V)) = LinearMap.ker (LinearMap.snd K V K) :=
  hyperplane_mk (snd_ne_zero K V)
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
@[grind =] theorem mem_infHyperplane_iff (p : V × K) :
    p ∈ (hyperplane (infHyperplane K V)) ↔ p.2 = 0 := by simp [hyperplane_infHyperplane]

theorem mk_coneForm_ne_infHyperplane {h : (V →ₗ[K] K) × K} (hh : h.1 ≠ 0) :
    Projectivization.mk K (coneForm h) (coneForm_ne_zero hh) ≠ infHyperplane K V := by
  intro heq; obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
  exact hh (LinearMap.ext fun v ↦ by simpa using (LinearMap.congr_fun hc (v, 0)).symm)
variable [Fintype ι]
/-- The cone `cA` of an indexed affine hyperplane arrangement `A` in `V × K`. -/
noncomputable def cone (A : ι → (V →ₗ[K] K) × K) : Finset (ℙ K (Dual K (V × K))) := by
  classical exact insert (infHyperplane K V) (Finset.univ.image fun i : {i : ι // (A i).1 ≠ 0} ↦
    Projectivization.mk K (coneForm (A i.val)) (coneForm_ne_zero i.property))

@[simp, grind =] theorem mem_cone_iff {A : ι → (V →ₗ[K] K) × K} {H : ℙ K (Dual K (V × K))} :
    H ∈ cone A ↔ H = infHyperplane K V ∨ ∃ i : ι, ∃ (hi : (A i).1 ≠ 0),
      Projectivization.mk K (coneForm (A i)) (coneForm_ne_zero hi) = H := by
  classical simp [cone, Subtype.exists]
variable (A : ι → (V →ₗ[K] K) × K)
lemma cone_def [DecidableEq (ℙ K (Dual K (V × K)))] [DecidablePred fun i : ι ↦ (A i).1 ≠ 0] :
    cone A = insert (infHyperplane K V) (Finset.univ.image fun i : {i : ι // (A i).1 ≠ 0} ↦
      Projectivization.mk K (coneForm (A i.val)) (coneForm_ne_zero i.property)) := by
  classical ext H; simp [cone]

theorem infHyperplane_mem_cone : infHyperplane K V ∈ cone A := mem_cone_iff.mpr (Or.inl rfl)

@[simp] theorem cone_isEmpty [IsEmpty ι] : cone A = {infHyperplane K V} := by ext H; simp

theorem card_cone_le : (cone A).card ≤ Fintype.card ι + 1 := by
  classical
  rw [cone_def A]
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    (Finset.card_image_le.trans (by rw [Finset.card_univ]; exact Fintype.card_subtype_le _)) 1)
end Cone

/-- Linear equivalence `((Fin ℓ → K) × K) ≃ₗ[K] (Fin (ℓ + 1) → K)` given by `Fin.snoc`. -/
def snocLinearEquiv (K : Type*) [Semiring K] (ℓ : ℕ) :
    ((Fin ℓ → K) × K) ≃ₗ[K] (Fin (ℓ + 1) → K) where
  toFun p := Fin.snoc p.1 p.2
  invFun x := (Fin.init x, x (Fin.last ℓ))
  map_add' p q := funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
  map_smul' c p := funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
  left_inv p := by ext <;> simp [Fin.init_snoc, Fin.snoc_last]
  right_inv x := Fin.snoc_init_self x

@[simp, grind =] theorem snocLinearEquiv_apply (K : Type*) [Semiring K] (ℓ : ℕ)
    (p : (Fin ℓ → K) × K) : snocLinearEquiv K ℓ p = Fin.snoc p.1 p.2 := by rfl

@[simp, grind =] theorem snocLinearEquiv_symm_apply (K : Type*) [Semiring K] (ℓ : ℕ)
    (x : Fin (ℓ + 1) → K) : (snocLinearEquiv K ℓ).symm x = (Fin.init x, x (Fin.last ℓ)) := by rfl

section ConeCoord
variable {K ι : Type*} [Field K] [Fintype ι] {ℓ : ℕ} (A : ι → ((Fin ℓ → K) →ₗ[K] K) × K)
/-- Coordinate realization of `cone A` in `Fin (ℓ + 1) → K` via `snocLinearEquiv`. -/
noncomputable def coneCoord : Finset (ℙ K (Dual K (Fin (ℓ + 1) → K))) :=
  mapCentral (snocLinearEquiv K ℓ) (cone A)

lemma coneCoord_def : coneCoord A = mapCentral (snocLinearEquiv K ℓ) (cone A) := by rfl

@[simp] theorem card_coneCoord : (coneCoord A).card = (cone A).card := card_mapCentral _ _

@[simp] theorem rank_coneCoord : rank (coneCoord A) = rank (cone A) := rank_mapCentral _ _
end ConeCoord

/-! ### Coordinate braid arrangement -/

section BraidRing
variable (K : Type*) [Ring K]
/-- The coordinate difference linear form `x ↦ x i - x j` on `Fin ℓ → K`. -/
def braidForm {ℓ : ℕ} (i j : Fin ℓ) : Dual K (Fin ℓ → K) :=
  LinearMap.proj (R := K) (φ := fun _ : Fin ℓ ↦ K) i -
    LinearMap.proj (R := K) (φ := fun _ : Fin ℓ ↦ K) j

lemma braidForm_def {ℓ : ℕ} (i j : Fin ℓ) :
    braidForm K i j = LinearMap.proj (R := K) (φ := fun _ : Fin ℓ ↦ K) i -
      LinearMap.proj (R := K) (φ := fun _ : Fin ℓ ↦ K) j := by rfl

@[simp, grind =] theorem braidForm_apply {ℓ : ℕ} (i j : Fin ℓ) (x : Fin ℓ → K) :
    braidForm K i j x = x i - x j := by rfl

@[simp] theorem braidForm_self {ℓ : ℕ} (i : Fin ℓ) : braidForm K i i = 0 := by ext x; simp

theorem braidForm_swap {ℓ : ℕ} (i j : Fin ℓ) : braidForm K j i = -braidForm K i j := by ext x; simp

theorem braidForm_ne_zero [Nontrivial K] {ℓ : ℕ} {i j : Fin ℓ} (hij : i ≠ j) :
    braidForm K i j ≠ 0 := fun h ↦ by
  have hv := LinearMap.congr_fun h (Pi.single i (1 : K))
  simp [braidForm_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at hv

/-- Indexed affine braid arrangement in `Fin ℓ → K`, matching `braidArrangement` over `ℝ`. -/
def braidAffine (ℓ : ℕ) : {p : Fin ℓ × Fin ℓ // p.1 < p.2} → ((Fin ℓ → K) →ₗ[K] K) × K :=
  fun p ↦ (braidForm K p.val.1 p.val.2, 0)

lemma braidAffine_def (ℓ : ℕ) : braidAffine K ℓ = fun p ↦ (braidForm K p.val.1 p.val.2, 0) := by rfl

theorem isNonzeroAffine_braidAffine [Nontrivial K] (ℓ : ℕ) : IsNonzeroAffine (braidAffine K ℓ) :=
  fun p ↦ braidForm_ne_zero K p.property.ne
end BraidRing

section BraidField
variable (K : Type*) [Field K]
/-- The central braid arrangement `Cox(ℓ)` in `Fin ℓ → K` (`x_i - x_j = 0`, `i < j`). -/
noncomputable def braidCentral (ℓ : ℕ) : Finset (ℙ K (Dual K (Fin ℓ → K))) := by
  classical exact Finset.univ.image fun p : {p : Fin ℓ × Fin ℓ // p.1 < p.2} ↦
    Projectivization.mk K (braidForm K p.val.1 p.val.2) (braidForm_ne_zero K p.property.ne)

lemma braidCentral_def (ℓ : ℕ) [DecidableEq (ℙ K (Dual K (Fin ℓ → K)))] :
    braidCentral K ℓ = Finset.univ.image fun p : {p : Fin ℓ × Fin ℓ // p.1 < p.2} ↦
      Projectivization.mk K (braidForm K p.val.1 p.val.2) (braidForm_ne_zero K p.property.ne) := by
  classical ext H; simp [braidCentral]

@[simp, grind =] theorem mem_braidCentral_iff {ℓ : ℕ} {H : ℙ K (Dual K (Fin ℓ → K))} :
    H ∈ braidCentral K ℓ ↔ ∃ i j : Fin ℓ, ∃ (hij : i < j),
      Projectivization.mk K (braidForm K i j) (braidForm_ne_zero K hij.ne) = H := by
  classical simp [braidCentral, Subtype.exists, Prod.exists]

/-- The braid arrangement in `Fin ℓ → K` has cardinality `ℓ.choose 2` over any field `K`
(including characteristic `2`). -/
@[simp] theorem card_braidCentral (ℓ : ℕ) : (braidCentral K ℓ).card = ℓ.choose 2 := by
  classical
  have hinj : Function.Injective (fun p : {p : Fin ℓ × Fin ℓ // p.1 < p.2} ↦
      Projectivization.mk K (braidForm K p.val.1 p.val.2) (braidForm_ne_zero K p.property.ne)) := by
    rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨i', j'⟩, hij'⟩ heq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
    have hmem : ∀ k : Fin ℓ, braidForm K i j (Pi.single k 1) ≠ 0 → k = i' ∨ k = j' := by
      intro k hk; by_contra h; push Not at h
      have hv := LinearMap.congr_fun hc (Pi.single k 1)
      simp only [LinearMap.smul_apply, braidForm_apply, Pi.single_eq_of_ne h.1.symm,
        Pi.single_eq_of_ne h.2.symm, sub_self, smul_zero] at hv; exact hk hv.symm
    have hi := hmem i (by simp [Pi.single_eq_same, Pi.single_eq_of_ne hij.ne'])
    have hj := hmem j (by simp [Pi.single_eq_same, Pi.single_eq_of_ne hij.ne])
    apply Subtype.ext
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      first | rfl | exact (hij.ne rfl).elim | exact (lt_asymm hij hij').elim
  rw [braidCentral, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_subtype,
    Fintype.card_product_filter_lt, Fintype.card_fin]

theorem mem_center_braidCentral_iff {ℓ : ℕ} {x : Fin ℓ → K} :
    x ∈ center (braidCentral K ℓ) ↔ ∀ i j : Fin ℓ, x i = x j := by
  rw [mem_center_iff]
  refine ⟨fun h i j ↦ ?_, fun h H hH ↦ ?_⟩
  · have hlt : ∀ {a b : Fin ℓ}, a < b → x a = x b := fun {a b} hab ↦ by
      simpa [hyperplane_mk, sub_eq_zero] using h _ ((mem_braidCentral_iff K).mpr ⟨a, b, hab, rfl⟩)
    exact (lt_trichotomy i j).elim hlt fun h' ↦ h'.elim (congrArg x) fun hji ↦ (hlt hji).symm
  · obtain ⟨i, j, hij, rfl⟩ := (mem_braidCentral_iff K).mp hH; simp [hyperplane_mk, h i j]
end BraidField

/-! ### 5. Non-vacuity witnesses -/

section Witnesses
variable (K : Type*) [Field K]

private lemma proj_fin2_ne_zero (i : Fin 2) :
    (LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) i : Dual K (Fin 2 → K)) ≠ 0 := fun h ↦ by
  have := LinearMap.congr_fun h (Pi.single i (1 : K)); simp [Pi.single_eq_same] at this

private def coordPlane (i : Fin 2) : ℙ K (Dual K (Fin 2 → K)) :=
  Projectivization.mk K (LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) i) (proj_fin2_ne_zero K i)

/-- First coordinate hyperplane `x 0 = 0` in `Fin 2 → K`. -/
def coordPlaneZero : ℙ K (Dual K (Fin 2 → K)) := coordPlane K 0

/-- Second coordinate hyperplane `x 1 = 0` in `Fin 2 → K`. -/
def coordPlaneOne : ℙ K (Dual K (Fin 2 → K)) := coordPlane K 1

theorem coordPlaneZero_ne_coordPlaneOne : coordPlaneZero K ≠ coordPlaneOne K := by
  intro h; obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
  have hc0 : c = 0 := by
    simpa [Pi.single_eq_same, Pi.single_eq_of_ne] using
      LinearMap.congr_fun hc (Pi.single (1 : Fin 2) (1 : K))
  have h0 := LinearMap.congr_fun hc (Pi.single (0 : Fin 2) (1 : K))
  simp [hc0, Pi.single_eq_same] at h0

/-- The central arrangement of the two coordinate axes `{x₀ = 0, x₁ = 0}` in `Fin 2 → K`. -/
noncomputable def coordPlanesCentral : Finset (ℙ K (Dual K (Fin 2 → K))) := by
  classical exact {coordPlaneZero K, coordPlaneOne K}

/-- Negative witness: the empty arrangement in `Fin 2 → K` has rank `0` and is not essential. -/
theorem not_isEssentialCentral_empty :
    ¬ IsEssentialCentral (∅ : Finset (ℙ K (Dual K (Fin 2 → K)))) := by
  simp [isEssentialCentral_def]

/-- Negative witness: `{x₀ = 0}` in `Fin 2 → K` has rank `1` and is not essential. -/
theorem not_isEssentialCentral_singleton_coordPlaneZero :
    rank ({coordPlaneZero K} : Finset (ℙ K (Dual K (Fin 2 → K)))) = 1 ∧
      ¬ IsEssentialCentral ({coordPlaneZero K} : Finset (ℙ K (Dual K (Fin 2 → K)))) := by
  refine ⟨rank_singleton (coordPlaneZero K), fun h ↦ ?_⟩
  rw [isEssentialCentral_def, center_singleton] at h
  have hmem : (Pi.single (1 : Fin 2) (1 : K) : Fin 2 → K) ∈ (hyperplane (coordPlaneZero K)) := by
    simp [coordPlaneZero, coordPlane, hyperplane_mk]
  rw [h, Submodule.mem_bot] at hmem; simpa [Pi.single_eq_same] using congrFun hmem 1

/-- Positive witness: `coordPlanesCentral K` in `Fin 2 → K` has cardinality `2`. -/
theorem coordPlanesCentral_card : (coordPlanesCentral K).card = 2 := by
  classical exact Finset.card_pair (coordPlaneZero_ne_coordPlaneOne K)

/-- Positive witness: `coordPlanesCentral K` in `Fin 2 → K` is essential. -/
theorem isEssentialCentral_coordPlanesCentral : IsEssentialCentral (coordPlanesCentral K) := by
  classical rw [isEssentialCentral_def]; ext x
  simp only [mem_center_iff, Submodule.mem_bot, coordPlanesCentral, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun hx _ _ ↦ hx ▸ Submodule.zero_mem _⟩
  have h0 := h (coordPlaneZero K) (Or.inl rfl); have h1 := h (coordPlaneOne K) (Or.inr rfl)
  simp only [coordPlaneZero, coordPlaneOne, coordPlane, hyperplane_mk, LinearMap.mem_ker,
    LinearMap.proj_apply] at h0 h1
  ext i; fin_cases i <;> assumption

/-- Positive witness: `coordPlanesCentral K` in `Fin 2 → K` has rank `2`. -/
theorem rank_coordPlanesCentral : rank (coordPlanesCentral K) = 2 := by
  simpa [Module.finrank_fin_fun] using (isEssentialCentral_iff_rank_eq _).mp
    (isEssentialCentral_coordPlanesCentral K)

/-- Negative witness for `IsNonzeroAffine`: the zero linear functional on `Fin 2 → K`. -/
theorem not_isNonzeroAffine_zero :
    ¬ IsNonzeroAffine (fun _ : Fin 1 ↦ ((0 : (Fin 2 → K) →ₗ[K] K), (0 : K))) := by
  simp [isNonzeroAffine_def]
end Witnesses

end HyperplaneArrangement

module

public import PaperLib.LinearAlgebra.Projectivization.Quadric

/-!
# Partial Ovoids, Maximality, and Elliptic Quadric Ovoids $Q^-(3, K)$

This module develops partial ovoid theory on projective quadrics over arbitrary and finite fields,
building on `PaperLib.LinearAlgebra.Projectivization.Quadric`:

1. **Partial ovoids, maximality, and maximum size**:
   `Projectivization.IsPartialOvoid`, line-intersection characterization
   `Projectivization.isPartialOvoid_iff_lines`, `Projectivization.IsMaximalPartialOvoid`,
   `GO(Q)`-invariance `Projectivization.IsPartialOvoid.image_goProjMap` and
   `Projectivization.IsMaximalPartialOvoid.image_goProjMap`, subspace similitude transport
   `Projectivization.isPartialOvoid_projectivization_inter_of_isSimilitudeWith` and
   `Projectivization.ncard_projectivization_inter_of_isSimilitudeWith`, and maximum cardinality
   `Projectivization.maxPartialOvoidCard`.
2. **Elliptic quadrics $Q^-(3, K)$ as maximal ovoids**:
   `Projectivization.isPartialOvoid_projectiveQuadric_ellipticFourForm`,
   `Projectivization.isMaximalPartialOvoid_projectiveQuadric_ellipticFourForm`, and
   `Projectivization.ncard_projectiveQuadric_ellipticFourForm` showing that when
   `anisoBinaryForm α β` is anisotropic, `projectiveQuadric (ellipticFourForm α β)` is a maximal
   partial ovoid of cardinality `q ^ 2 + 1` in arbitrary characteristic.
3. **Concrete non-vacuity witnesses**:
   positive and negative witnesses for `IsPartialOvoid` and `IsMaximalPartialOvoid` over `ℚ`.

## Main declarations

- `Projectivization.IsPartialOvoid`, `Projectivization.isPartialOvoid_iff_lines`,
  `Projectivization.IsPartialOvoid.image_goProjMap`,
  `Projectivization.isPartialOvoid_projectivization_inter_of_isSimilitudeWith`,
  `Projectivization.ncard_projectivization_inter_of_isSimilitudeWith`,
  `Projectivization.IsMaximalPartialOvoid`,
  `Projectivization.isMaximalPartialOvoid_iff_forall_mem_exists_arePolarOrthogonal`,
  `Projectivization.IsMaximalPartialOvoid.image_goProjMap`,
  `Projectivization.maxPartialOvoidCard`,
  `Projectivization.le_maxPartialOvoidCard_of_isPartialOvoid`,
  `Projectivization.exists_isPartialOvoid_ncard_eq_maxPartialOvoidCard`.
- `Projectivization.isPartialOvoid_projectiveQuadric_ellipticFourForm`,
  `Projectivization.isMaximalPartialOvoid_projectiveQuadric_ellipticFourForm`,
  `Projectivization.ncard_projectiveQuadric_ellipticFourForm`.
- `Projectivization.exists_isPartialOvoid_and_not_isPartialOvoid_rat`,
  `Projectivization.exists_isMaximalPartialOvoid_and_not_isMaximalPartialOvoid_rat`.

## References

* Marta Messia, Ferdinando Zullo, *Non-additive symmetric rank-metric codes*, arXiv:2610.18061
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization Matrix
open Polynomial

namespace Projectivization

/-! ### 1. Partial ovoids, maximality, and maximum cardinality -/

section PartialOvoid

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A subset `O ⊆ ℙ K V` is a *partial ovoid* of `projectiveQuadric Q` if it is contained in the
quadric and no two distinct points of `O` are polar-orthogonal. -/
def IsPartialOvoid (Q : QuadraticForm K V) (O : Set (ℙ K V)) : Prop :=
  O ⊆ projectiveQuadric Q ∧ ∀ p ∈ O, ∀ r ∈ O, p ≠ r → ¬ ArePolarOrthogonal Q p r

/-- Definitional unfolding of `Projectivization.IsPartialOvoid`. -/
theorem isPartialOvoid_def (Q : QuadraticForm K V) (O : Set (ℙ K V)) :
    IsPartialOvoid Q O =
      (O ⊆ projectiveQuadric Q ∧ ∀ p ∈ O, ∀ r ∈ O, p ≠ r → ¬ ArePolarOrthogonal Q p r) := rfl

/-- Characterization of `Projectivization.IsPartialOvoid`. -/
@[grind =]
theorem isPartialOvoid_iff {Q : QuadraticForm K V} {O : Set (ℙ K V)} :
    IsPartialOvoid Q O ↔
      O ⊆ projectiveQuadric Q ∧ ∀ p ∈ O, ∀ r ∈ O, p ≠ r → ¬ ArePolarOrthogonal Q p r := Iff.rfl

/-- The empty set is a partial ovoid of every quadratic form. -/
@[simp]
theorem isPartialOvoid_empty (Q : QuadraticForm K V) : IsPartialOvoid Q ∅ :=
  ⟨Set.empty_subset _, fun _ hp ↦ hp.elim⟩

/-- A singleton `{p}` is a partial ovoid of `Q` if and only if `p ∈ projectiveQuadric Q`. -/
@[simp]
theorem isPartialOvoid_singleton_iff {Q : QuadraticForm K V} {p : ℙ K V} :
    IsPartialOvoid Q {p} ↔ p ∈ projectiveQuadric Q := by
  simp only [isPartialOvoid_iff, Set.singleton_subset_iff, Set.mem_singleton_iff,
    and_iff_left_iff_imp]
  rintro _ _ rfl _ rfl hne
  exact absurd rfl hne

/-- Every subset of a partial ovoid is a partial ovoid. -/
theorem IsPartialOvoid.mono {Q : QuadraticForm K V} {O O' : Set (ℙ K V)}
    (hO : IsPartialOvoid Q O) (hsub : O' ⊆ O) : IsPartialOvoid Q O' :=
  ⟨hsub.trans hO.1, fun p hp r hr hne ↦ hO.2 p (hsub hp) r (hsub hr) hne⟩

/-- Line-intersection characterization of partial ovoids: `O` is a partial ovoid of
`projectiveQuadric Q` if and only if `O ⊆ projectiveQuadric Q` and every projective line contained
in `projectiveQuadric Q` meets `O` in at most one point. -/
theorem isPartialOvoid_iff_lines {Q : QuadraticForm K V} {O : Set (ℙ K V)} :
    IsPartialOvoid Q O ↔ O ⊆ projectiveQuadric Q ∧
      ∀ L : Subspace K V, Module.finrank K L.submodule = 2 →
        (L : Set (ℙ K V)) ⊆ projectiveQuadric Q → ((L : Set (ℙ K V)) ∩ O).Subsingleton := by
  refine ⟨fun hO ↦ ⟨hO.1, fun L _ hLQ p hp r hr ↦ ?_⟩, fun ⟨hsub, hlines⟩ ↦ ⟨hsub, ?_⟩⟩
  · by_contra hne
    have hjoin : (joinLine p r : Set (ℙ K V)) ⊆ projectiveQuadric Q :=
      (SetLike.coe_subset_coe.mpr (joinLine_le_iff.mpr ⟨hp.1, hr.1⟩)).trans hLQ
    exact hO.2 p hp.2 r hr.2 hne
      ((joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal (hO.1 hp.2) (hO.1 hr.2)).mp hjoin)
  · intro p hp r hr hne hpol
    have hjoin : (joinLine p r : Set (ℙ K V)) ⊆ projectiveQuadric Q :=
      (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal (hsub hp) (hsub hr)).mpr hpol
    have hdim : Module.finrank K (joinLine p r).submodule = 2 :=
      finrank_submodule_joinLine_eq_two_iff.mpr hne
    exact hne (hlines (joinLine p r) hdim hjoin ⟨mem_joinLine_left p r, hp⟩
      ⟨mem_joinLine_right p r, hr⟩)

/-- A unit-multiplier linear-equivalence similitude transports partial ovoids. -/
theorem IsPartialOvoid.image_mapEquiv_of_isSimilitudeWith {W : Type*} [AddCommGroup W] [Module K W]
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W} {e : V ≃ₗ[K] W} {u : Kˣ}
    (he : QuadraticMap.IsSimilitudeWith Q₁ Q₂ (u : K) e.toLinearMap) {O : Set (ℙ K V)}
    (hO : IsPartialOvoid Q₁ O) : IsPartialOvoid Q₂ (mapEquiv e '' O) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (mapEquiv_mem_projectiveQuadric_iff_of_isSimilitudeWith he p).mpr (hO.1 hp)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨r, hr, rfl⟩ hne
    rw [arePolarOrthogonal_mapEquiv_iff_of_isSimilitudeWith he]
    exact hO.2 p hp r hr (fun h ↦ hne (congrArg (mapEquiv e) h))

/-- Every element of `GO(Q)` maps a partial ovoid to a partial ovoid. -/
theorem IsPartialOvoid.image_goProjMap {Q : QuadraticForm K V} {O : Set (ℙ K V)}
    (hO : IsPartialOvoid Q O) (g : QuadraticMap.generalOrthogonalGroup Q) :
    IsPartialOvoid Q (goProjMap g '' O) :=
  hO.image_mapEquiv_of_isSimilitudeWith g.property

/-- If `Q.restrict S` is similar via `e : S ≃ₗ[K] W` with unit multiplier `u : Kˣ` to a quadratic
form `Q'` whose entire projective quadric is a partial ovoid, then the section
`ℙ(S) ∩ projectiveQuadric Q` is a partial ovoid of `Q`. -/
theorem isPartialOvoid_projectivization_inter_of_isSimilitudeWith {W : Type*} [AddCommGroup W]
    [Module K W] {Q : QuadraticForm K V} {Q' : QuadraticForm K W} {S : Submodule K V}
    (e : S ≃ₗ[K] W) {u : Kˣ}
    (he : QuadraticMap.IsSimilitudeWith (Q.restrict S) Q' (u : K) e.toLinearMap)
    (hQ' : IsPartialOvoid Q' (projectiveQuadric Q')) :
    IsPartialOvoid Q ((S.projectivization : Set (ℙ K V)) ∩ projectiveQuadric Q) := by
  refine ⟨Set.inter_subset_right, fun p hp r hr hne hpol ↦ hne ?_⟩
  have hpS : p.rep ∈ S := (Submodule.mk_mem_projectivization_iff S p.rep_ne_zero).mp (by
    rw [p.mk_rep]; exact hp.1)
  have hrS : r.rep ∈ S := (Submodule.mk_mem_projectivization_iff S r.rep_ne_zero).mp (by
    rw [r.mk_rep]; exact hr.1)
  let ps : S := ⟨p.rep, hpS⟩
  let rs : S := ⟨r.rep, hrS⟩
  have hps0 : e ps ≠ 0 :=
    (map_ne_zero_iff e e.injective).mpr (fun h ↦ p.rep_ne_zero (congrArg Subtype.val h))
  have hrs0 : e rs ≠ 0 :=
    (map_ne_zero_iff e e.injective).mpr (fun h ↦ r.rep_ne_zero (congrArg Subtype.val h))
  have hQp : Q' (e ps) = 0 := by
    have h := he.apply_equiv ps
    simp only [QuadraticMap.restrict_apply, smul_eq_mul] at h
    rw [h, mem_projectiveQuadric_iff_rep.mp hp.2, mul_zero]
  have hQr : Q' (e rs) = 0 := by
    have h := he.apply_equiv rs
    simp only [QuadraticMap.restrict_apply, smul_eq_mul] at h
    rw [h, mem_projectiveQuadric_iff_rep.mp hr.2, mul_zero]
  have hpol' : QuadraticMap.polar Q' (e ps) (e rs) = 0 := by
    have h := he.polar_apply ps rs
    simp only [LinearEquiv.coe_toLinearMap, smul_eq_mul] at h
    have hres : QuadraticMap.polar (Q.restrict S) ps rs = QuadraticMap.polar Q p.rep r.rep := rfl
    rw [h, hres, arePolarOrthogonal_iff_rep.mp hpol, mul_zero]
  have heq : mk K (e ps) hps0 = mk K (e rs) hrs0 := by
    by_contra hne'
    exact hQ'.2 _ ((mk_mem_projectiveQuadric_iff hps0).mpr hQp) _
      ((mk_mem_projectiveQuadric_iff hrs0).mpr hQr) hne'
      ((arePolarOrthogonal_mk_iff hps0 hrs0).mpr hpol')
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff K _ _ _ _).mp heq
  rw [← p.mk_rep, ← r.mk_rep, mk_eq_mk_iff]
  refine ⟨c, ?_⟩
  have hcs : c • rs = ps := e.injective (by
    rw [Units.smul_def, map_smul, ← Units.smul_def, hc])
  exact congrArg Subtype.val hcs

/-- If `Q.restrict S` is similar via `e : S ≃ₗ[K] W` with unit multiplier `u : Kˣ` to `Q'`, then
`ℙ(S) ∩ projectiveQuadric Q` has the same cardinality as `projectiveQuadric Q'`. -/
theorem ncard_projectivization_inter_of_isSimilitudeWith {W : Type*} [AddCommGroup W] [Module K W]
    {Q : QuadraticForm K V} {Q' : QuadraticForm K W} {S : Submodule K V}
    (e : S ≃ₗ[K] W) {u : Kˣ}
    (he : QuadraticMap.IsSimilitudeWith (Q.restrict S) Q' (u : K) e.toLinearMap) :
    ((S.projectivization : Set (ℙ K V)) ∩ projectiveQuadric Q).ncard =
      (projectiveQuadric Q').ncard := by
  let fLin : W →ₗ[K] V := S.subtype.comp e.symm.toLinearMap
  have hfLin_inj : Function.Injective fLin := Subtype.val_injective.comp e.symm.injective
  let φ : ℙ K W → ℙ K V := Projectivization.map fLin hfLin_inj
  have hφ_inj : Function.Injective φ := Projectivization.map_injective fLin hfLin_inj
  have himg : φ '' projectiveQuadric Q' =
      (S.projectivization : Set (ℙ K V)) ∩ projectiveQuadric Q := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      induction q using ind with | h w hw =>
      have hwQ : Q' w = 0 := (mk_mem_projectiveQuadric_iff hw).mp hq
      have hQval : Q (e.symm w : V) = 0 := by
        have h := he.apply_equiv (e.symm w)
        simp only [LinearEquiv.apply_symm_apply, QuadraticMap.restrict_apply, smul_eq_mul] at h
        exact (mul_eq_zero.mp (h.symm.trans hwQ)).resolve_left u.ne_zero
      refine ⟨(Submodule.mk_mem_projectivization_iff S _).mpr (e.symm w).property,
        (mk_mem_projectiveQuadric_iff _).mpr hQval⟩
    · rintro ⟨hpS, hpQ⟩
      have hrepS : p.rep ∈ S := (Submodule.mk_mem_projectivization_iff S p.rep_ne_zero).mp (by
        rwa [p.mk_rep])
      let ps : S := ⟨p.rep, hrepS⟩
      have hps0 : e ps ≠ 0 :=
        (map_ne_zero_iff e e.injective).mpr (fun h ↦ p.rep_ne_zero (congrArg Subtype.val h))
      have hQ'e : Q' (e ps) = 0 := by
        have h := he.apply_equiv ps
        simp only [QuadraticMap.restrict_apply, smul_eq_mul] at h
        rw [h, mem_projectiveQuadric_iff_rep.mp hpQ, mul_zero]
      refine ⟨mk K (e ps) hps0, (mk_mem_projectiveQuadric_iff hps0).mpr hQ'e, ?_⟩
      change mk K (fLin (e ps)) _ = p
      have hf : fLin (e ps) = p.rep := by simp [fLin, ps]
      rw [← p.mk_rep]
      exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by rw [one_smul, hf]⟩
  rw [← himg, Set.ncard_image_of_injective _ hφ_inj]

/-- A partial ovoid `O` of `projectiveQuadric Q` is *maximal* if it is not properly contained in
any larger partial ovoid of `projectiveQuadric Q`. -/
def IsMaximalPartialOvoid (Q : QuadraticForm K V) (O : Set (ℙ K V)) : Prop :=
  IsPartialOvoid Q O ∧ ∀ O', O ⊆ O' → IsPartialOvoid Q O' → O' = O

/-- Definitional unfolding of `Projectivization.IsMaximalPartialOvoid`. -/
theorem isMaximalPartialOvoid_def (Q : QuadraticForm K V) (O : Set (ℙ K V)) :
    IsMaximalPartialOvoid Q O =
      (IsPartialOvoid Q O ∧ ∀ O', O ⊆ O' → IsPartialOvoid Q O' → O' = O) := rfl

/-- Characterization of `Projectivization.IsMaximalPartialOvoid`. -/
@[simp, grind =]
theorem isMaximalPartialOvoid_iff {Q : QuadraticForm K V} {O : Set (ℙ K V)} :
    IsMaximalPartialOvoid Q O ↔
      IsPartialOvoid Q O ∧ ∀ O', O ⊆ O' → IsPartialOvoid Q O' → O' = O := Iff.rfl

/-- Pointwise maximality criterion: a partial ovoid `O` is maximal if and only if every point of
`projectiveQuadric Q \ O` is polar-orthogonal to some point of `O`. -/
theorem isMaximalPartialOvoid_iff_forall_mem_exists_arePolarOrthogonal {Q : QuadraticForm K V}
    {O : Set (ℙ K V)} :
    IsMaximalPartialOvoid Q O ↔ IsPartialOvoid Q O ∧
      ∀ p ∈ projectiveQuadric Q, p ∉ O → ∃ r ∈ O, ArePolarOrthogonal Q p r := by
  refine ⟨fun hmax ↦ ⟨hmax.1, fun p hpQ hpO ↦ ?_⟩, fun ⟨hO, hcov⟩ ↦ ⟨hO, fun O' hOO' hO' ↦ ?_⟩⟩
  · by_contra hno
    push Not at hno
    have hins : IsPartialOvoid Q (insert p O) := by
      refine ⟨Set.insert_subset hpQ hmax.1.1, fun a ha b hb hab ↦ ?_⟩
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hno b hb
      · exact fun h ↦ hno a ha (arePolarOrthogonal_symm h)
      · exact hmax.1.2 a ha b hb hab
    have heq := hmax.2 (insert p O) (Set.subset_insert p O) hins
    exact hpO (heq ▸ Set.mem_insert p O)
  · refine Set.Subset.antisymm (fun p hpO' ↦ ?_) hOO'
    by_contra hpO
    obtain ⟨r, hrO, hpr⟩ := hcov p (hO'.1 hpO') hpO
    exact hO'.2 p hpO' r (hOO' hrO) (fun h ↦ hpO (h ▸ hrO)) hpr

/-- Every element of `GO(Q)` preserves maximal partial ovoids. -/
theorem IsMaximalPartialOvoid.image_goProjMap {Q : QuadraticForm K V} {O : Set (ℙ K V)}
    (hmax : IsMaximalPartialOvoid Q O) (g : QuadraticMap.generalOrthogonalGroup Q) :
    IsMaximalPartialOvoid Q (goProjMap g '' O) := by
  rw [isMaximalPartialOvoid_iff_forall_mem_exists_arePolarOrthogonal] at hmax ⊢
  refine ⟨hmax.1.image_goProjMap g, fun p hpQ hpIm ↦ ?_⟩
  have hpreQ : goProjMap g⁻¹ p ∈ projectiveQuadric Q :=
    (goProjMap_mem_projectiveQuadric_iff g⁻¹ p).mpr hpQ
  have hpreO : goProjMap g⁻¹ p ∉ O := fun h ↦ hpIm ⟨goProjMap g⁻¹ p, h, by
    rw [← goProjMap_mul, mul_inv_cancel, goProjMap_one]; rfl⟩
  obtain ⟨r, hrO, hpol⟩ := hmax.2 (goProjMap g⁻¹ p) hpreQ hpreO
  refine ⟨goProjMap g r, ⟨r, hrO, rfl⟩, ?_⟩
  rw [← arePolarOrthogonal_goProjMap_iff g⁻¹, ← goProjMap_mul, inv_mul_cancel, goProjMap_one]
  exact hpol

/-- The maximum cardinality of a partial ovoid of `projectiveQuadric Q` (intended for finite
`ℙ K V`, where the set of partial ovoid cardinalities is nonempty and bounded above). -/
noncomputable def maxPartialOvoidCard (Q : QuadraticForm K V) : ℕ :=
  sSup {k : ℕ | ∃ O : Set (ℙ K V), IsPartialOvoid Q O ∧ O.ncard = k}

/-- Definitional unfolding of `Projectivization.maxPartialOvoidCard`. -/
theorem maxPartialOvoidCard_def (Q : QuadraticForm K V) :
    maxPartialOvoidCard Q =
      sSup {k : ℕ | ∃ O : Set (ℙ K V), IsPartialOvoid Q O ∧ O.ncard = k} := rfl

private lemma partialOvoidCardSet_bddAbove (Q : QuadraticForm K V) [Finite (ℙ K V)] :
    BddAbove {k : ℕ | ∃ O : Set (ℙ K V), IsPartialOvoid Q O ∧ O.ncard = k} :=
  ⟨Nat.card (ℙ K V), by
    rintro k ⟨O, _, rfl⟩
    exact (Set.ncard_le_ncard (Set.subset_univ O) (Set.toFinite _)).trans_eq
      (Set.ncard_univ (ℙ K V))⟩

private lemma partialOvoidCardSet_nonempty (Q : QuadraticForm K V) :
    {k : ℕ | ∃ O : Set (ℙ K V), IsPartialOvoid Q O ∧ O.ncard = k}.Nonempty :=
  ⟨0, ∅, isPartialOvoid_empty Q, Set.ncard_empty _⟩

/-- Every partial ovoid of `projectiveQuadric Q` has cardinality at most `maxPartialOvoidCard Q`. -/
theorem le_maxPartialOvoidCard_of_isPartialOvoid {Q : QuadraticForm K V} [Finite (ℙ K V)]
    {O : Set (ℙ K V)} (hO : IsPartialOvoid Q O) : O.ncard ≤ maxPartialOvoidCard Q :=
  le_csSup (partialOvoidCardSet_bddAbove Q) ⟨O, hO, rfl⟩

/-- When `ℙ K V` is finite, there exists a partial ovoid attaining `maxPartialOvoidCard Q`. -/
theorem exists_isPartialOvoid_ncard_eq_maxPartialOvoidCard (Q : QuadraticForm K V)
    [Finite (ℙ K V)] :
    ∃ O : Set (ℙ K V), IsPartialOvoid Q O ∧ O.ncard = maxPartialOvoidCard Q :=
  Nat.sSup_mem (partialOvoidCardSet_nonempty Q) (partialOvoidCardSet_bddAbove Q)

end PartialOvoid

/-! ### 2. Elliptic quadrics $Q^-(3, K)$ as maximal ovoids -/

section EllipticFourOvoid

/-- When `anisoBinaryForm α β` is anisotropic over any field `K` (including characteristic `2`),
the entire projective quadric `projectiveQuadric (ellipticFourForm α β)` is a partial ovoid (no
two distinct points are polar-orthogonal, i.e., `Q^-(3, K)` contains no projective lines). -/
theorem isPartialOvoid_projectiveQuadric_ellipticFourForm {K : Type*} [Field K] {α β : K}
    (han : (anisoBinaryForm α β).Anisotropic) :
    IsPartialOvoid (ellipticFourForm α β) (projectiveQuadric (ellipticFourForm α β)) := by
  refine ⟨Set.Subset.rfl, fun x hx y hy hne hpol ↦ ?_⟩
  have huQ : x.rep 2 ^ 2 - β * x.rep 1 * x.rep 2 - α * x.rep 1 ^ 2 - x.rep 0 * x.rep 3 = 0 := by
    simpa [ellipticFourForm_apply] using mem_projectiveQuadric_iff_rep.mp hx
  have hvQ : y.rep 2 ^ 2 - β * y.rep 1 * y.rep 2 - α * y.rep 1 ^ 2 - y.rep 0 * y.rep 3 = 0 := by
    simpa [ellipticFourForm_apply] using mem_projectiveQuadric_iff_rep.mp hy
  have huv : 2 * x.rep 2 * y.rep 2 - β * (x.rep 1 * y.rep 2 + x.rep 2 * y.rep 1) -
      2 * α * x.rep 1 * y.rep 1 - (x.rep 0 * y.rep 3 + x.rep 3 * y.rep 0) = 0 := by
    simpa [polar_ellipticFourForm] using arePolarOrthogonal_iff_rep.mp hpol
  by_cases hu0 : x.rep 0 = 0
  · have h12 : (x.rep 1, x.rep 2) = 0 :=
      han _ (by rw [anisoBinaryForm_apply]; linear_combination huQ + hu0 * x.rep 3)
    have hu1 : x.rep 1 = 0 := congrArg Prod.fst h12
    have hu2 : x.rep 2 = 0 := congrArg Prod.snd h12
    have hu3 : x.rep 3 ≠ 0 := fun h3 ↦
      x.rep_ne_zero (by ext i; fin_cases i <;> simp [hu0, hu1, hu2, h3])
    have hv0 : y.rep 0 = 0 := (mul_eq_zero.mp (show x.rep 3 * y.rep 0 = 0 by
      linear_combination -huv - hu0 * y.rep 3 + (2 * y.rep 2 - β * y.rep 1) * hu2 -
        (β * y.rep 2 + 2 * α * y.rep 1) * hu1)).resolve_left hu3
    have hv12 : (y.rep 1, y.rep 2) = 0 :=
      han _ (by rw [anisoBinaryForm_apply]; linear_combination hvQ + hv0 * y.rep 3)
    have hv1 : y.rep 1 = 0 := congrArg Prod.fst hv12
    have hv2 : y.rep 2 = 0 := congrArg Prod.snd hv12
    have hv3 : y.rep 3 ≠ 0 := fun h3 ↦
      y.rep_ne_zero (by ext i; fin_cases i <;> simp [hv0, hv1, hv2, h3])
    exact hne <| by
      rw [← x.mk_rep, ← y.mk_rep, mk_eq_mk_iff']
      refine ⟨x.rep 3 / y.rep 3, ?_⟩
      ext i; fin_cases i <;> simp [hu0, hu1, hu2, hv0, hv1, hv2, div_mul_cancel₀ _ hv3]
  · by_cases hv0 : y.rep 0 = 0
    · have hv12 : (y.rep 1, y.rep 2) = 0 :=
        han _ (by rw [anisoBinaryForm_apply]; linear_combination hvQ + hv0 * y.rep 3)
      have hv1 : y.rep 1 = 0 := congrArg Prod.fst hv12
      have hv2 : y.rep 2 = 0 := congrArg Prod.snd hv12
      have hv3 : y.rep 3 ≠ 0 := fun h3 ↦
        y.rep_ne_zero (by ext i; fin_cases i <;> simp [hv0, hv1, hv2, h3])
      have h0 : x.rep 0 * y.rep 3 = 0 := by
        linear_combination -huv - x.rep 3 * hv0 + (2 * x.rep 2 - β * x.rep 1) * hv2 -
          (β * x.rep 2 + 2 * α * x.rep 1) * hv1
      exact hv3 ((mul_eq_zero.mp h0).resolve_left hu0)
    · have hpair : (y.rep 0 * x.rep 1 - x.rep 0 * y.rep 1,
          y.rep 0 * x.rep 2 - x.rep 0 * y.rep 2) = 0 :=
        han _ (by
          rw [anisoBinaryForm_apply]
          linear_combination y.rep 0 ^ 2 * huQ + x.rep 0 ^ 2 * hvQ - x.rep 0 * y.rep 0 * huv)
      have h1 : y.rep 0 * x.rep 1 = x.rep 0 * y.rep 1 := sub_eq_zero.mp (congrArg Prod.fst hpair)
      have h2 : y.rep 0 * x.rep 2 = x.rep 0 * y.rep 2 := sub_eq_zero.mp (congrArg Prod.snd hpair)
      have h10 : y.rep 0 * x.rep 1 - x.rep 0 * y.rep 1 = 0 := sub_eq_zero.mpr h1
      have h20 : y.rep 0 * x.rep 2 - x.rep 0 * y.rep 2 = 0 := sub_eq_zero.mpr h2
      have h3 : y.rep 0 * x.rep 3 = x.rep 0 * y.rep 3 := sub_eq_zero.mp <|
        (mul_eq_zero.mp (show x.rep 0 * y.rep 0 * (y.rep 0 * x.rep 3 - x.rep 0 * y.rep 3) = 0 by
          linear_combination -y.rep 0 ^ 2 * huQ + x.rep 0 ^ 2 * hvQ +
            (y.rep 0 * x.rep 2 + x.rep 0 * y.rep 2 - β * y.rep 0 * x.rep 1) * h20 -
            (β * x.rep 0 * y.rep 2 +
              α * (y.rep 0 * x.rep 1 + x.rep 0 * y.rep 1)) * h10)).resolve_left
          (mul_ne_zero hu0 hv0)
      exact hne <| by
        rw [← x.mk_rep, ← y.mk_rep, mk_eq_mk_iff']
        refine ⟨x.rep 0 / y.rep 0, ?_⟩
        ext i; fin_cases i
        · simp [div_mul_cancel₀ _ hv0]
        · change (x.rep 0 / y.rep 0) * y.rep 1 = x.rep 1
          field_simp [hv0]; linear_combination -h1
        · change (x.rep 0 / y.rep 0) * y.rep 2 = x.rep 2
          field_simp [hv0]; linear_combination -h2
        · change (x.rep 0 / y.rep 0) * y.rep 3 = x.rep 3
          field_simp [hv0]; linear_combination -h3

/-- When `anisoBinaryForm α β` is anisotropic, the entire projective quadric
`projectiveQuadric (ellipticFourForm α β)` is a maximal partial ovoid. -/
theorem isMaximalPartialOvoid_projectiveQuadric_ellipticFourForm {K : Type*} [Field K] {α β : K}
    (han : (anisoBinaryForm α β).Anisotropic) :
    IsMaximalPartialOvoid (ellipticFourForm α β) (projectiveQuadric (ellipticFourForm α β)) :=
  ⟨isPartialOvoid_projectiveQuadric_ellipticFourForm han,
    fun _ hsub hO' ↦ Set.Subset.antisymm hO'.1 hsub⟩

/-- Over a finite field `F` of cardinality `q`, when `anisoBinaryForm α β` is anisotropic,
`projectiveQuadric (ellipticFourForm α β)` has cardinality `q ^ 2 + 1`. -/
theorem ncard_projectiveQuadric_ellipticFourForm {F : Type*} [Field F] [Finite F] {α β : F}
    (han : (anisoBinaryForm α β).Anisotropic) :
    (projectiveQuadric (ellipticFourForm α β)).ncard = Nat.card F ^ 2 + 1 := by
  classical
  let p₀ : ℙ F (Fin 4 → F) := mk F ![0, 0, 0, 1] (fun h ↦ one_ne_zero (congrFun h 3))
  let f : F × F → ℙ F (Fin 4 → F) := fun zt ↦
    mk F ![1, zt.1, zt.2, anisoBinaryForm α β zt] (fun h ↦ one_ne_zero (congrFun h 0))
  have hf_inj : Function.Injective f := fun a b h ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff F _ _ _ _).mp h
    have hc1 : (c : F) = 1 := by simpa [Units.smul_def] using congrFun hc 0
    exact Prod.ext (by simpa [Units.smul_def, hc1] using (congrFun hc 1).symm)
      (by simpa [Units.smul_def, hc1] using (congrFun hc 2).symm)
  have hp₀_not : p₀ ∉ Set.range f := by
    rintro ⟨zt, h⟩
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff F _ _ _ _).mp h
    have h0 := congrFun hc 0
    simp at h0
  have heq : projectiveQuadric (ellipticFourForm α β) = insert p₀ (Set.range f) := by
    ext x
    constructor
    · intro hx
      have hxQ : x.rep 2 ^ 2 - β * x.rep 1 * x.rep 2 - α * x.rep 1 ^ 2 - x.rep 0 * x.rep 3 = 0 := by
        simpa [ellipticFourForm_apply] using mem_projectiveQuadric_iff_rep.mp hx
      by_cases h0 : x.rep 0 = 0
      · have h12 : (x.rep 1, x.rep 2) = 0 :=
          han _ (by rw [anisoBinaryForm_apply]; linear_combination hxQ + h0 * x.rep 3)
        have h1 : x.rep 1 = 0 := congrArg Prod.fst h12
        have h2 : x.rep 2 = 0 := congrArg Prod.snd h12
        have h3 : x.rep 3 ≠ 0 := fun h3 ↦
          x.rep_ne_zero (by ext i; fin_cases i <;> simp [h0, h1, h2, h3])
        refine Or.inl <| by
          rw [← x.mk_rep, mk_eq_mk_iff]
          exact ⟨Units.mk0 (x.rep 3) h3,
            by ext i; fin_cases i <;> simp [Units.smul_def, h0, h1, h2]⟩
      · refine Or.inr ⟨(x.rep 1 / x.rep 0, x.rep 2 / x.rep 0), ?_⟩
        rw [← x.mk_rep, mk_eq_mk_iff]
        refine ⟨Units.mk0 (x.rep 0)⁻¹ (inv_ne_zero h0), ?_⟩
        have h3 : anisoBinaryForm α β (x.rep 1 / x.rep 0, x.rep 2 / x.rep 0) =
            (x.rep 0)⁻¹ * x.rep 3 := by
          rw [anisoBinaryForm_apply]; field_simp [h0]; linear_combination hxQ
        ext i; fin_cases i
        · simp [Units.smul_def, inv_mul_cancel₀ h0]
        · simp [Units.smul_def, div_eq_mul_inv]; ring
        · simp [Units.smul_def, div_eq_mul_inv]; ring
        · simpa [Units.smul_def] using h3.symm
    · rintro (rfl | ⟨zt, rfl⟩)
      · rw [mk_mem_projectiveQuadric_iff, ellipticFourForm_apply]; simp
      · rw [mk_mem_projectiveQuadric_iff, ellipticFourForm_apply, anisoBinaryForm_apply]; simp
  rw [heq, Set.ncard_insert_of_notMem hp₀_not (Set.toFinite _),
    Set.ncard_range_of_injective hf_inj, Nat.card_prod, sq]

end EllipticFourOvoid

/-! ### 3. Concrete non-vacuity witnesses -/

section OvoidWitnesses

private lemma not_isSquare_two_rat : ¬ IsSquare (2 : ℚ) := by
  rintro ⟨q, hq⟩
  have h1 : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    have hq' : (q.num : ℚ) / q.den * ((q.num : ℚ) / q.den) = 2 := by
      simpa [Rat.num_div_den] using hq.symm
    field_simp [hd] at hq'
    linear_combination hq'
  have h2 : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have hZ : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
    exact_mod_cast (show (q.num.natAbs : ℤ) ^ 2 = 2 * (q.den : ℤ) ^ 2 by
      rw [Int.natAbs_sq]; exact hZ)
  obtain ⟨k, hk⟩ := Nat.Prime.dvd_of_dvd_pow (n := 2) Nat.prime_two ⟨q.den ^ 2, h2⟩
  have hdvd_den : 2 ∣ q.den :=
    Nat.Prime.dvd_of_dvd_pow (n := 2) Nat.prime_two ⟨k ^ 2, by nlinarith [h2, hk]⟩
  have h1' : 2 ∣ 1 := q.reduced ▸ Nat.dvd_gcd ⟨k, hk⟩ hdvd_den
  omega

/-- Positive and negative witnesses for `IsPartialOvoid` over `ℚ`: on `ellipticSixForm (2 : ℚ) 0`,
there exist a two-point partial ovoid and a two-point subset of the quadric that is not a partial
ovoid. -/
theorem exists_isPartialOvoid_and_not_isPartialOvoid_rat :
    ∃ O₁ O₂ : Set (ℙ ℚ (Fin 6 → ℚ)),
      IsPartialOvoid (ellipticSixForm (2 : ℚ) 0) O₁ ∧
      O₂ ⊆ projectiveQuadric (ellipticSixForm (2 : ℚ) 0) ∧
      ¬ IsPartialOvoid (ellipticSixForm (2 : ℚ) 0) O₂ := by
  let p₁ : ℙ ℚ (Fin 6 → ℚ) := pInfty ℚ
  let p₂ : ℙ ℚ (Fin 6 → ℚ) := affineQuadricPoint (2 : ℚ) 0 0
  let p₃ : ℙ ℚ (Fin 6 → ℚ) := mk ℚ ![0, 1, 0, 0, 0, 0] (fun h ↦ one_ne_zero (congrFun h 1))
  have hp₃Q : p₃ ∈ projectiveQuadric (ellipticSixForm (2 : ℚ) 0) := by
    rw [mk_mem_projectiveQuadric_iff, ellipticSixForm_apply]; simp
  refine ⟨{p₁, p₂}, {p₁, p₃}, ?_, Set.pair_subset (pInfty_mem_projectiveQuadric 2 0) hp₃Q, ?_⟩
  · refine ⟨Set.pair_subset (pInfty_mem_projectiveQuadric 2 0)
      (affineQuadricPoint_mem_projectiveQuadric 2 0 0), ?_⟩
    rintro a (rfl | rfl) b (rfl | rfl) hne
    · exact absurd rfl hne
    · exact not_arePolarOrthogonal_pInfty_affineQuadricPoint 2 0 0
    · exact fun h ↦
        not_arePolarOrthogonal_pInfty_affineQuadricPoint 2 0 0 (arePolarOrthogonal_symm h)
    · exact absurd rfl hne
  · intro hO₂
    have hne : p₁ ≠ p₃ := fun h ↦ by
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff ℚ _ _ _ _).mp h
      have h0 := congrFun hc 0
      simp at h0
    have hpol : ArePolarOrthogonal (ellipticSixForm (2 : ℚ) 0) p₁ p₃ := by
      dsimp only [p₁, p₃]
      rw [pInfty_def, arePolarOrthogonal_mk_iff, polar_ellipticSixForm]; simp
    exact hO₂.2 p₁ (Set.mem_insert p₁ {p₃}) p₃ (Set.mem_insert_of_mem p₁ rfl) hne hpol

/-- Positive and negative witnesses for `IsMaximalPartialOvoid` over `ℚ`: on
`ellipticFourForm (2 : ℚ) 0`, the full elliptic quadric is a maximal partial ovoid while a
singleton quadric point is a partial ovoid that is not maximal. -/
theorem exists_isMaximalPartialOvoid_and_not_isMaximalPartialOvoid_rat :
    ∃ O₁ O₂ : Set (ℙ ℚ (Fin 4 → ℚ)),
      IsMaximalPartialOvoid (ellipticFourForm (2 : ℚ) 0) O₁ ∧
      IsPartialOvoid (ellipticFourForm (2 : ℚ) 0) O₂ ∧
      ¬ IsMaximalPartialOvoid (ellipticFourForm (2 : ℚ) 0) O₂ := by
  have han : (anisoBinaryForm (2 : ℚ) 0).Anisotropic :=
    anisotropic_anisoBinaryForm_of_irreducible
      (irreducible_X_sq_sub_C_of_not_isSquare not_isSquare_two_rat)
  let p₁ : ℙ ℚ (Fin 4 → ℚ) := mk ℚ ![0, 0, 0, 1] (fun h ↦ one_ne_zero (congrFun h 3))
  let p₂ : ℙ ℚ (Fin 4 → ℚ) := mk ℚ ![1, 0, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0))
  have hp₁Q : p₁ ∈ projectiveQuadric (ellipticFourForm (2 : ℚ) 0) := by
    rw [mk_mem_projectiveQuadric_iff, ellipticFourForm_apply]; simp
  have hp₂Q : p₂ ∈ projectiveQuadric (ellipticFourForm (2 : ℚ) 0) := by
    rw [mk_mem_projectiveQuadric_iff, ellipticFourForm_apply]; simp
  refine ⟨projectiveQuadric (ellipticFourForm (2 : ℚ) 0), {p₁},
    isMaximalPartialOvoid_projectiveQuadric_ellipticFourForm han,
    isPartialOvoid_singleton_iff.mpr hp₁Q, ?_⟩
  rw [isMaximalPartialOvoid_iff_forall_mem_exists_arePolarOrthogonal]
  rintro ⟨_, hcov⟩
  have hp₂_ne : p₂ ∉ ({p₁} : Set (ℙ ℚ (Fin 4 → ℚ))) := fun h ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff ℚ _ _ _ _).mp (Set.mem_singleton_iff.mp h)
    have h0 := congrFun hc 0
    simp at h0
  obtain ⟨r, hr, hpol⟩ := hcov p₂ hp₂Q hp₂_ne
  rw [Set.mem_singleton_iff.mp hr, arePolarOrthogonal_mk_iff, polar_ellipticFourForm] at hpol
  simp at hpol

end OvoidWitnesses

end Projectivization

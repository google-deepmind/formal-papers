module

public import PaperLib.Analysis.OperatorAlgebraClassification.PimsnerHomotopy

import Mathlib.Algebra.FiveLemma

/-!
# Pimsner–Voiculescu Six-Term Exact Sequence

Identifies the boundary map of the Pimsner–Voiculescu Toeplitz extension with
$\mathrm{id} - K_*(\alpha^{-1})$, assembles the full six-term exact sequence and its equivariant
naturality, and proves the Five Lemma invariance and free-abelian splitting corollaries for
`CrossedProductZ`.

## Main declarations

* `CStarAlgebra.nk0_pvToeplitz_incl_comp_compactTopLeft`,
  `CStarAlgebra.nk1_pvToeplitz_incl_comp_compactTopLeft`:
  identification of the Pimsner–Voiculescu Toeplitz boundary map with
  $\mathrm{id} - NK_*(\alpha^{-1})$.
* `CStarAlgebra.CrossedProductZ.pvIndexHom`, `CStarAlgebra.CrossedProductZ.pvExpHom`,
  `CStarAlgebra.CrossedProductZ.pv_exact_k0_incl`,
  `CStarAlgebra.CrossedProductZ.pv_exact_k0_crossed`,
  `CStarAlgebra.CrossedProductZ.pv_exact_k1_after_exp`,
  `CStarAlgebra.CrossedProductZ.pv_exact_k1_incl`,
  `CStarAlgebra.CrossedProductZ.pv_exact_k1_crossed`,
  `CStarAlgebra.CrossedProductZ.pv_exact_k0_after_index`:
  connecting homomorphisms and all six exactness positions of the Pimsner–Voiculescu sequence.
* `CStarAlgebra.PVToeplitz.map`, `CStarAlgebra.CrossedProductZ.pvIndexHom_natural`,
  `CStarAlgebra.CrossedProductZ.pvExpHom_natural`:
  functorial Toeplitz lift and equivariant naturality of the connecting homomorphisms.
* `CStarAlgebra.CrossedProductZ.k0_k1_bijective_of_equivariant`,
  `CStarAlgebra.short_exact_split_pi_int`,
  `CStarAlgebra.CrossedProductZ.k0_k1_equiv_prod_of_id_action`:
  Five Lemma invariance and free-abelian splitting corollaries.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Topology InnerProductSpace

namespace CStarAlgebra

/-! ### Section 4: Boundary Map Identification, PV 6-Term Exact Sequence, and Naturality -/

section PimsnerVoiculescuSixTerm

private noncomputable def pvIsoAd {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    PVToeplitz π α →⋆ₙₐ[ℂ] PVToeplitz π α where
  toFun x := PVToeplitz.iso π α * x * star (PVToeplitz.iso π α)
  map_zero' := by simp
  map_add' x y := by noncomm_ring
  map_smul' c x := by simp
  map_mul' x y := by
    calc PVToeplitz.iso π α * (x * y) * star (PVToeplitz.iso π α)
        = (PVToeplitz.iso π α * x) * 1 * (y * star (PVToeplitz.iso π α)) := by noncomm_ring
      _ = (PVToeplitz.iso π α * x) * (star (PVToeplitz.iso π α) * PVToeplitz.iso π α) *
            (y * star (PVToeplitz.iso π α)) := by rw [PVToeplitz.star_iso_mul_iso]
      _ = (PVToeplitz.iso π α * x * star (PVToeplitz.iso π α)) *
            (PVToeplitz.iso π α * y * star (PVToeplitz.iso π α)) := by noncomm_ring
  map_star' x := by rw [star_mul, star_mul, star_star, mul_assoc]

/-- Boundary map formula on $NK_0$:
$NK_0(i) \circ NK_0(\kappa_0) = NK_0(\iota_A) \circ (\mathrm{id} - NK_0(\alpha^{-1}))$. -/
theorem nk0_pvToeplitz_incl_comp_compactTopLeft {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A) :
    (NK0.map (PVToeplitz.incl π α)).comp (NK0.map (compactTopLeft (toNonUnitalRep π))) =
      (NK0.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom).comp
        (AddMonoidHom.id (NK0 A) - NK0.map α.symm.toNonUnitalStarAlgHom) := by
  have horth : ∀ a b : A,
      ((PVToeplitz.incl π α).comp (compactTopLeft (toNonUnitalRep π))) a *
        ((PVToeplitz.beta1 hπ α).comp (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom) b = 0 :=
    fun a b ↦ PVToeplitz.compactTopLeft_mul_beta1 hπ α a (PVToeplitz.baseIncl π α b)
  have hsum : (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom = NK0.orthogonalAddHom horth :=
    NonUnitalStarAlgHom.ext fun a ↦ PVToeplitz.baseIncl_eq_compactTopLeft_add_beta1 hπ α a
  have had : NK0.map (pvIsoAd π α) = AddMonoidHom.id (NK0 (PVToeplitz π α)) :=
    nk0_map_eq_id_of_isometry_ad (NonUnitalStarAlgHom.id ℂ (PVToeplitz π α))
      Function.injective_id (PVToeplitz.iso π α) (PVToeplitz.star_iso_mul_iso π α)
      (fun b ↦ ⟨PVToeplitz.iso π α * b, rfl⟩)
      (fun b ↦ ⟨star (PVToeplitz.iso π α) * b, rfl⟩)
      (pvIsoAd π α) (fun _ ↦ rfl)
  have hβ : PVToeplitz.beta1 hπ α =
      (pvIsoAd π α).comp (PVToeplitz.shiftAut hπ α).toNonUnitalStarAlgHom :=
    NonUnitalStarAlgHom.ext fun _ ↦ rfl
  have hsh : (PVToeplitz.shiftAut hπ α).toNonUnitalStarAlgHom.comp
      (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom =
      (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom.comp α.symm.toNonUnitalStarAlgHom :=
    NonUnitalStarAlgHom.ext fun a ↦ PVToeplitz.shiftAut_baseIncl hπ α a
  have hcomp2 :
      NK0.map ((PVToeplitz.beta1 hπ α).comp (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom) =
        (NK0.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom).comp
          (NK0.map α.symm.toNonUnitalStarAlgHom) := by
    rw [NK0.map_comp, hβ, NK0.map_comp, had, AddMonoidHom.id_comp, ← NK0.map_comp, hsh,
      NK0.map_comp]
  have h1 : NK0.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom =
      (NK0.map (PVToeplitz.incl π α)).comp (NK0.map (compactTopLeft (toNonUnitalRep π))) +
        (NK0.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom).comp
          (NK0.map α.symm.toNonUnitalStarAlgHom) := by
    conv_lhs => rw [hsum, NK0.map_orthogonalAddHom, NK0.map_comp, hcomp2]
  refine AddMonoidHom.ext fun g ↦ ?_
  have hg := DFunLike.congr_fun h1 g
  change NK0.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom g =
      NK0.map (PVToeplitz.incl π α) (NK0.map (compactTopLeft (toNonUnitalRep π)) g) +
        NK0.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom
          (NK0.map α.symm.toNonUnitalStarAlgHom g) at hg
  change NK0.map (PVToeplitz.incl π α) (NK0.map (compactTopLeft (toNonUnitalRep π)) g) =
    NK0.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom
      (g - NK0.map α.symm.toNonUnitalStarAlgHom g)
  rw [map_sub]
  exact eq_sub_of_add_eq hg.symm

/-- Boundary map formula on $NK_1$:
$NK_1(i) \circ NK_1(\kappa_0) = NK_1(\iota_A) \circ (\mathrm{id} - NK_1(\alpha^{-1}))$. -/
theorem nk1_pvToeplitz_incl_comp_compactTopLeft {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A) :
    (NK1.map (PVToeplitz.incl π α)).comp (NK1.map (compactTopLeft (toNonUnitalRep π))) =
      (NK1.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom).comp
        (AddMonoidHom.id (NK1 A) - NK1.map α.symm.toNonUnitalStarAlgHom) := by
  have horth : ∀ a b : A,
      ((PVToeplitz.incl π α).comp (compactTopLeft (toNonUnitalRep π))) a *
        ((PVToeplitz.beta1 hπ α).comp (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom) b = 0 :=
    fun a b ↦ PVToeplitz.compactTopLeft_mul_beta1 hπ α a (PVToeplitz.baseIncl π α b)
  have hsum : (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom = NK0.orthogonalAddHom horth :=
    NonUnitalStarAlgHom.ext fun a ↦ PVToeplitz.baseIncl_eq_compactTopLeft_add_beta1 hπ α a
  have had : NK1.map (pvIsoAd π α) = AddMonoidHom.id (NK1 (PVToeplitz π α)) :=
    nk1_map_eq_id_of_isometry_ad (NonUnitalStarAlgHom.id ℂ (PVToeplitz π α))
      Function.injective_id (PVToeplitz.iso π α) (PVToeplitz.star_iso_mul_iso π α)
      (fun b ↦ ⟨PVToeplitz.iso π α * b, rfl⟩)
      (fun b ↦ ⟨star (PVToeplitz.iso π α) * b, rfl⟩)
      (pvIsoAd π α) (fun _ ↦ rfl)
  have hβ : PVToeplitz.beta1 hπ α =
      (pvIsoAd π α).comp (PVToeplitz.shiftAut hπ α).toNonUnitalStarAlgHom :=
    NonUnitalStarAlgHom.ext fun _ ↦ rfl
  have hsh : (PVToeplitz.shiftAut hπ α).toNonUnitalStarAlgHom.comp
      (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom =
      (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom.comp α.symm.toNonUnitalStarAlgHom :=
    NonUnitalStarAlgHom.ext fun a ↦ PVToeplitz.shiftAut_baseIncl hπ α a
  have hcomp2 :
      NK1.map ((PVToeplitz.beta1 hπ α).comp (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom) =
        (NK1.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom).comp
          (NK1.map α.symm.toNonUnitalStarAlgHom) := by
    rw [NK1.map_comp, hβ, NK1.map_comp, had, AddMonoidHom.id_comp, ← NK1.map_comp, hsh,
      NK1.map_comp]
  have h1 : NK1.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom =
      (NK1.map (PVToeplitz.incl π α)).comp (NK1.map (compactTopLeft (toNonUnitalRep π))) +
        (NK1.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom).comp
          (NK1.map α.symm.toNonUnitalStarAlgHom) := by
    conv_lhs => rw [hsum, NK1.map_orthogonalAddHom, NK1.map_comp, hcomp2]
  refine AddMonoidHom.ext fun g ↦ ?_
  have hg := DFunLike.congr_fun h1 g
  change NK1.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom g =
      NK1.map (PVToeplitz.incl π α) (NK1.map (compactTopLeft (toNonUnitalRep π)) g) +
        NK1.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom
          (NK1.map α.symm.toNonUnitalStarAlgHom g) at hg
  change NK1.map (PVToeplitz.incl π α) (NK1.map (compactTopLeft (toNonUnitalRep π)) g) =
    NK1.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom
      (g - NK1.map α.symm.toNonUnitalStarAlgHom g)
  rw [map_sub]
  exact eq_sub_of_add_eq hg.symm

/-- Canonical isomorphism $K_0(A) \simeq_+ NK_0(\mathcal{K}_\pi(A))$. -/
noncomputable def pvCompactK0Equiv {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) :
    StarProjection.OrderedK0 A ≃+ NK0 (CompactStabAlg (toNonUnitalRep π)) :=
  (NK0.unitalEquiv A).symm.trans
    (AddEquiv.ofBijective _ (nk0_compactTopLeft_bijective (π := toNonUnitalRep π) hπ))

/-- Canonical isomorphism $K_1(A) \simeq_+ NK_1(\mathcal{K}_\pi(A))$. -/
noncomputable def pvCompactK1Equiv {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) :
    K1Group A ≃+ NK1 (CompactStabAlg (toNonUnitalRep π)) :=
  (NK1.unitalEquiv A).symm.trans
    (AddEquiv.ofBijective _ (nk1_compactTopLeft_bijective (π := toNonUnitalRep π) hπ))

/-- The Pimsner–Voiculescu index connecting homomorphism
$\partial_1 : K_1(A \rtimes_\alpha \mathbb{Z}) \to K_0(A)$. -/
noncomputable def CrossedProductZ.pvIndexHom {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A) :
    K1Group (CrossedProductZ π α) →+ StarProjection.OrderedK0 A :=
  (pvCompactK0Equiv hπ).symm.toAddMonoidHom.comp
    ((indexHom (PVToeplitz.incl_injective π α) (PVToeplitz.symHom_surjective π α)
        (PVToeplitz.exact π α)).comp
      (NK1.unitalEquiv (CrossedProductZ π α)).symm.toAddMonoidHom)

/-- The Pimsner–Voiculescu exponential connecting homomorphism
$\partial_0 : K_0(A \rtimes_\alpha \mathbb{Z}) \to K_1(A)$. -/
noncomputable def CrossedProductZ.pvExpHom {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A) :
    StarProjection.OrderedK0 (CrossedProductZ π α) →+ K1Group A :=
  (pvCompactK1Equiv hπ).symm.toAddMonoidHom.comp
    ((expHom (PVToeplitz.incl_injective π α) (PVToeplitz.symHom_surjective π α)
        (PVToeplitz.exact π α)).comp
      (NK0.unitalEquiv (CrossedProductZ π α)).symm.toAddMonoidHom)

/-- Helper: conjugation of `id - NK0(α⁻¹)` by `NK0.unitalEquiv`. -/
private lemma unitalEquiv_id_sub_nk0_symm {A : Type*} [CStarAlgebra A]
    (α : A ≃⋆ₐ[ℂ] A) (y : StarProjection.OrderedK0 A) :
    (AddMonoidHom.id (NK0 A) - NK0.map α.symm.toNonUnitalStarAlgHom) ((NK0.unitalEquiv A).symm y) =
      (NK0.unitalEquiv A).symm
        ((AddMonoidHom.id (StarProjection.OrderedK0 A) -
          StarProjection.OrderedK0.map α.symm.toStarAlgHom) y) := by
  apply (NK0.unitalEquiv A).injective
  have hm := NK0.unitalEquiv_map α.symm.toStarAlgHom ((NK0.unitalEquiv A).symm y)
  rw [(NK0.unitalEquiv A).apply_symm_apply] at hm
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, map_sub,
    (NK0.unitalEquiv A).apply_symm_apply]
  exact congrArg (y - ·) hm

/-- Helper: conjugation of `id - NK1(α⁻¹)` by `NK1.unitalEquiv`. -/
private lemma unitalEquiv_id_sub_nk1_symm {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : A ≃⋆ₐ[ℂ] A) (y : K1Group A) :
    (AddMonoidHom.id (NK1 A) - NK1.map α.symm.toNonUnitalStarAlgHom) ((NK1.unitalEquiv A).symm y) =
      (NK1.unitalEquiv A).symm
        ((AddMonoidHom.id (K1Group A) - K1Group.map α.symm.toStarAlgHom) y) := by
  apply (NK1.unitalEquiv A).injective
  have hm := NK1.unitalEquiv_map α.symm.toStarAlgHom ((NK1.unitalEquiv A).symm y)
  rw [(NK1.unitalEquiv A).apply_symm_apply] at hm
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, map_sub,
    (NK1.unitalEquiv A).apply_symm_apply]
  exact congrArg (y - ·) hm

/-- **PV exactness (1/6) at $K_0(A)$ before $K_0(\mathrm{incl})$**:
$\ker(K_0(\mathrm{incl})) = \mathrm{im}(\mathrm{id} - K_0(\alpha^{-1}))$. -/
theorem CrossedProductZ.pv_exact_k0_incl {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (x : StarProjection.OrderedK0 A) :
    StarProjection.OrderedK0.map (CrossedProductZ.incl π α) x = 0 ↔
      ∃ y : StarProjection.OrderedK0 A,
        (AddMonoidHom.id (StarProjection.OrderedK0 A) -
          StarProjection.OrderedK0.map α.symm.toStarAlgHom) y = x := by
  have hbijT := nk0_pvToeplitz_baseIncl_bijective hπ α
  have h1 : StarProjection.OrderedK0.map (CrossedProductZ.incl π α) x = 0 ↔
      NK0.map (PVToeplitz.symHom π α).toNonUnitalStarAlgHom
        (NK0.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom
          ((NK0.unitalEquiv A).symm x)) = 0 := by
    have hcomp : (PVToeplitz.symHom π α).toNonUnitalStarAlgHom.comp
        (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom =
        (CrossedProductZ.incl π α).toNonUnitalStarAlgHom :=
      NonUnitalStarAlgHom.ext fun _ ↦ rfl
    rw [← AddMonoidHom.comp_apply, ← NK0.map_comp, hcomp]
    have hnat := NK0.unitalEquiv_map (CrossedProductZ.incl π α) ((NK0.unitalEquiv A).symm x)
    rw [(NK0.unitalEquiv A).apply_symm_apply] at hnat
    rw [← hnat]
    exact map_eq_zero_iff (NK0.unitalEquiv _) (NK0.unitalEquiv _).injective
  rw [h1, nk0_half_exact (PVToeplitz.incl_injective π α) (PVToeplitz.symHom_surjective π α)
    (PVToeplitz.exact π α)]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(pvCompactK0Equiv hπ).symm k, ?_⟩
    apply (NK0.unitalEquiv A).symm.injective
    apply hbijT.1
    rw [← unitalEquiv_id_sub_nk0_symm, ← AddMonoidHom.comp_apply,
      ← nk0_pvToeplitz_incl_comp_compactTopLeft hπ α, AddMonoidHom.comp_apply]
    change NK0.map (PVToeplitz.incl π α) (pvCompactK0Equiv hπ ((pvCompactK0Equiv hπ).symm k)) = _
    rw [(pvCompactK0Equiv hπ).apply_symm_apply, hk]
  · rintro ⟨y, rfl⟩
    refine ⟨pvCompactK0Equiv hπ y, ?_⟩
    change (NK0.map (PVToeplitz.incl π α)).comp (NK0.map (compactTopLeft (toNonUnitalRep π)))
      ((NK0.unitalEquiv A).symm y) = _
    rw [nk0_pvToeplitz_incl_comp_compactTopLeft hπ α, AddMonoidHom.comp_apply,
      unitalEquiv_id_sub_nk0_symm]

/-- **PV exactness (2/6) at $K_0(A \rtimes_\alpha \mathbb{Z})$**:
$\ker(\partial_0) = \mathrm{im}(K_0(\mathrm{incl}))$. -/
theorem CrossedProductZ.pv_exact_k0_crossed {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (x : StarProjection.OrderedK0 (CrossedProductZ π α)) :
    CrossedProductZ.pvExpHom hπ α x = 0 ↔
      ∃ a : StarProjection.OrderedK0 A,
        StarProjection.OrderedK0.map (CrossedProductZ.incl π α) a = x := by
  have hbijT := nk0_pvToeplitz_baseIncl_bijective hπ α
  have h1 : CrossedProductZ.pvExpHom hπ α x = 0 ↔
      expHom (PVToeplitz.incl_injective π α) (PVToeplitz.symHom_surjective π α)
        (PVToeplitz.exact π α) ((NK0.unitalEquiv _).symm x) = 0 :=
    map_eq_zero_iff (pvCompactK1Equiv hπ).symm (pvCompactK1Equiv hπ).symm.injective
  rw [h1, expHom_exact_at_nk0 (PVToeplitz.incl_injective π α) (PVToeplitz.symHom_surjective π α)
    (PVToeplitz.exact π α)]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨g, rfl⟩ := hbijT.2 t
    refine ⟨NK0.unitalEquiv A g, ?_⟩
    have hcomp : (PVToeplitz.symHom π α).toNonUnitalStarAlgHom.comp
        (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom =
        (CrossedProductZ.incl π α).toNonUnitalStarAlgHom :=
      NonUnitalStarAlgHom.ext fun _ ↦ rfl
    rw [← AddMonoidHom.comp_apply, ← NK0.map_comp, hcomp] at ht
    rw [← NK0.unitalEquiv_map, ht, (NK0.unitalEquiv _).apply_symm_apply]
  · rintro ⟨a, rfl⟩
    refine ⟨NK0.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom
      ((NK0.unitalEquiv A).symm a), ?_⟩
    have hcomp : (PVToeplitz.symHom π α).toNonUnitalStarAlgHom.comp
        (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom =
        (CrossedProductZ.incl π α).toNonUnitalStarAlgHom :=
      NonUnitalStarAlgHom.ext fun _ ↦ rfl
    rw [← AddMonoidHom.comp_apply, ← NK0.map_comp, hcomp]
    apply (NK0.unitalEquiv _).injective
    rw [NK0.unitalEquiv_map, (NK0.unitalEquiv A).apply_symm_apply,
      (NK0.unitalEquiv _).apply_symm_apply]

/-- **PV exactness (3/6) at $K_1(A)$ after $\partial_0$**:
$\ker(\mathrm{id} - K_1(\alpha^{-1})) = \mathrm{im}(\partial_0)$. -/
theorem CrossedProductZ.pv_exact_k1_after_exp {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (z : K1Group A) :
    (AddMonoidHom.id (K1Group A) - K1Group.map α.symm.toStarAlgHom) z = 0 ↔
      ∃ x : StarProjection.OrderedK0 (CrossedProductZ π α),
        CrossedProductZ.pvExpHom hπ α x = z := by
  have hbijT := nk1_pvToeplitz_baseIncl_bijective hπ α
  have h1 : (AddMonoidHom.id (K1Group A) - K1Group.map α.symm.toStarAlgHom) z = 0 ↔
      NK1.map (PVToeplitz.incl π α) (pvCompactK1Equiv hπ z) = 0 := by
    have hstep : NK1.map (PVToeplitz.incl π α) (pvCompactK1Equiv hπ z) =
        NK1.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom
          ((NK1.unitalEquiv A).symm
            ((AddMonoidHom.id (K1Group A) - K1Group.map α.symm.toStarAlgHom) z)) := by
      change (NK1.map (PVToeplitz.incl π α)).comp (NK1.map (compactTopLeft (toNonUnitalRep π)))
        ((NK1.unitalEquiv A).symm z) = _
      rw [nk1_pvToeplitz_incl_comp_compactTopLeft hπ α, AddMonoidHom.comp_apply,
        unitalEquiv_id_sub_nk1_symm]
    rw [hstep]
    constructor
    · intro hz; rw [hz, map_zero, map_zero]
    · intro h0
      exact (NK1.unitalEquiv A).symm.injective (hbijT.1 (by rw [h0, map_zero, map_zero]))
  rw [h1, expHom_exact_at_nk1 (PVToeplitz.incl_injective π α) (PVToeplitz.symHom_surjective π α)
    (PVToeplitz.exact π α)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨NK0.unitalEquiv _ y, ?_⟩
    change (pvCompactK1Equiv hπ).symm
      (expHom (PVToeplitz.incl_injective π α) (PVToeplitz.symHom_surjective π α)
        (PVToeplitz.exact π α) ((NK0.unitalEquiv _).symm (NK0.unitalEquiv _ y))) = z
    rw [(NK0.unitalEquiv _).symm_apply_apply, hy, (pvCompactK1Equiv hπ).symm_apply_apply]
  · rintro ⟨x, rfl⟩
    refine ⟨(NK0.unitalEquiv _).symm x, ?_⟩
    exact ((pvCompactK1Equiv hπ).apply_symm_apply _).symm

/-- **PV exactness (4/6) at $K_1(A)$ before $K_1(\mathrm{incl})$**:
$\ker(K_1(\mathrm{incl})) = \mathrm{im}(\mathrm{id} - K_1(\alpha^{-1}))$. -/
theorem CrossedProductZ.pv_exact_k1_incl {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (x : K1Group A) :
    K1Group.map (CrossedProductZ.incl π α) x = 0 ↔
      ∃ y : K1Group A,
        (AddMonoidHom.id (K1Group A) - K1Group.map α.symm.toStarAlgHom) y = x := by
  have hbijT := nk1_pvToeplitz_baseIncl_bijective hπ α
  have h1 : K1Group.map (CrossedProductZ.incl π α) x = 0 ↔
      NK1.map (PVToeplitz.symHom π α).toNonUnitalStarAlgHom
        (NK1.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom
          ((NK1.unitalEquiv A).symm x)) = 0 := by
    have hcomp : (PVToeplitz.symHom π α).toNonUnitalStarAlgHom.comp
        (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom =
        (CrossedProductZ.incl π α).toNonUnitalStarAlgHom :=
      NonUnitalStarAlgHom.ext fun _ ↦ rfl
    rw [← AddMonoidHom.comp_apply, ← NK1.map_comp, hcomp]
    have hnat := NK1.unitalEquiv_map (CrossedProductZ.incl π α) ((NK1.unitalEquiv A).symm x)
    rw [(NK1.unitalEquiv A).apply_symm_apply] at hnat
    rw [← hnat]
    exact map_eq_zero_iff (NK1.unitalEquiv _) (NK1.unitalEquiv _).injective
  rw [h1, nk1_half_exact (PVToeplitz.incl_injective π α) (PVToeplitz.symHom_surjective π α)
    (PVToeplitz.exact π α)]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(pvCompactK1Equiv hπ).symm k, ?_⟩
    apply (NK1.unitalEquiv A).symm.injective
    apply hbijT.1
    rw [← unitalEquiv_id_sub_nk1_symm, ← AddMonoidHom.comp_apply,
      ← nk1_pvToeplitz_incl_comp_compactTopLeft hπ α, AddMonoidHom.comp_apply]
    change NK1.map (PVToeplitz.incl π α) (pvCompactK1Equiv hπ ((pvCompactK1Equiv hπ).symm k)) = _
    rw [(pvCompactK1Equiv hπ).apply_symm_apply, hk]
  · rintro ⟨y, rfl⟩
    refine ⟨pvCompactK1Equiv hπ y, ?_⟩
    change (NK1.map (PVToeplitz.incl π α)).comp (NK1.map (compactTopLeft (toNonUnitalRep π)))
      ((NK1.unitalEquiv A).symm y) = _
    rw [nk1_pvToeplitz_incl_comp_compactTopLeft hπ α, AddMonoidHom.comp_apply,
      unitalEquiv_id_sub_nk1_symm]

/-- **PV exactness (5/6) at $K_1(A \rtimes_\alpha \mathbb{Z})$**:
$\ker(\partial_1) = \mathrm{im}(K_1(\mathrm{incl}))$. -/
theorem CrossedProductZ.pv_exact_k1_crossed {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (x : K1Group (CrossedProductZ π α)) :
    CrossedProductZ.pvIndexHom hπ α x = 0 ↔
      ∃ a : K1Group A, K1Group.map (CrossedProductZ.incl π α) a = x := by
  have hbijT := nk1_pvToeplitz_baseIncl_bijective hπ α
  have h1 : CrossedProductZ.pvIndexHom hπ α x = 0 ↔
      indexHom (PVToeplitz.incl_injective π α) (PVToeplitz.symHom_surjective π α)
        (PVToeplitz.exact π α) ((NK1.unitalEquiv _).symm x) = 0 :=
    map_eq_zero_iff (pvCompactK0Equiv hπ).symm (pvCompactK0Equiv hπ).symm.injective
  rw [h1, indexHom_exact_at_nk1 (PVToeplitz.incl_injective π α) (PVToeplitz.symHom_surjective π α)
    (PVToeplitz.exact π α)]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨g, rfl⟩ := hbijT.2 t
    refine ⟨NK1.unitalEquiv A g, ?_⟩
    have hcomp : (PVToeplitz.symHom π α).toNonUnitalStarAlgHom.comp
        (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom =
        (CrossedProductZ.incl π α).toNonUnitalStarAlgHom :=
      NonUnitalStarAlgHom.ext fun _ ↦ rfl
    rw [← AddMonoidHom.comp_apply, ← NK1.map_comp, hcomp] at ht
    rw [← NK1.unitalEquiv_map, ht, (NK1.unitalEquiv _).apply_symm_apply]
  · rintro ⟨a, rfl⟩
    refine ⟨NK1.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom
      ((NK1.unitalEquiv A).symm a), ?_⟩
    have hcomp : (PVToeplitz.symHom π α).toNonUnitalStarAlgHom.comp
        (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom =
        (CrossedProductZ.incl π α).toNonUnitalStarAlgHom :=
      NonUnitalStarAlgHom.ext fun _ ↦ rfl
    rw [← AddMonoidHom.comp_apply, ← NK1.map_comp, hcomp]
    apply (NK1.unitalEquiv _).injective
    rw [NK1.unitalEquiv_map, (NK1.unitalEquiv A).apply_symm_apply,
      (NK1.unitalEquiv _).apply_symm_apply]

/-- **PV exactness (6/6) at $K_0(A)$ after $\partial_1$**:
$\ker(\mathrm{id} - K_0(\alpha^{-1})) = \mathrm{im}(\partial_1)$. -/
theorem CrossedProductZ.pv_exact_k0_after_index {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (z : StarProjection.OrderedK0 A) :
    (AddMonoidHom.id (StarProjection.OrderedK0 A) -
        StarProjection.OrderedK0.map α.symm.toStarAlgHom) z = 0 ↔
      ∃ x : K1Group (CrossedProductZ π α), CrossedProductZ.pvIndexHom hπ α x = z := by
  have hbijT := nk0_pvToeplitz_baseIncl_bijective hπ α
  have h1 : (AddMonoidHom.id (StarProjection.OrderedK0 A) -
        StarProjection.OrderedK0.map α.symm.toStarAlgHom) z = 0 ↔
      NK0.map (PVToeplitz.incl π α) (pvCompactK0Equiv hπ z) = 0 := by
    have hstep : NK0.map (PVToeplitz.incl π α) (pvCompactK0Equiv hπ z) =
        NK0.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom
          ((NK0.unitalEquiv A).symm
            ((AddMonoidHom.id (StarProjection.OrderedK0 A) -
              StarProjection.OrderedK0.map α.symm.toStarAlgHom) z)) := by
      change (NK0.map (PVToeplitz.incl π α)).comp (NK0.map (compactTopLeft (toNonUnitalRep π)))
        ((NK0.unitalEquiv A).symm z) = _
      rw [nk0_pvToeplitz_incl_comp_compactTopLeft hπ α, AddMonoidHom.comp_apply,
        unitalEquiv_id_sub_nk0_symm]
    rw [hstep]
    constructor
    · intro hz; rw [hz, map_zero, map_zero]
    · intro h0
      exact (NK0.unitalEquiv A).symm.injective (hbijT.1 (by rw [h0, map_zero, map_zero]))
  rw [h1, indexHom_exact_at_nk0 (PVToeplitz.incl_injective π α) (PVToeplitz.symHom_surjective π α)
    (PVToeplitz.exact π α)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨NK1.unitalEquiv _ y, ?_⟩
    change (pvCompactK0Equiv hπ).symm
      (indexHom (PVToeplitz.incl_injective π α) (PVToeplitz.symHom_surjective π α)
        (PVToeplitz.exact π α) ((NK1.unitalEquiv _).symm (NK1.unitalEquiv _ y))) = z
    rw [(NK1.unitalEquiv _).symm_apply_apply, hy, (pvCompactK0Equiv hπ).symm_apply_apply]
  · rintro ⟨x, rfl⟩
    refine ⟨(NK1.unitalEquiv _).symm x, ?_⟩
    exact ((pvCompactK0Equiv hπ).apply_symm_apply _).symm

/-- Functorial lift $\mathcal{T}(A_1, \alpha_1) \to \mathcal{T}(A_2, \alpha_2)$ induced by an
equivariant unital $*$-homomorphism $f : A_1 \to A_2$. -/
noncomputable def PVToeplitz.map {H₁ H₂ A₁ A₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [CStarAlgebra A₁] [CStarAlgebra A₂]
    {π₁ : A₁ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} (hπ₁ : Function.Injective π₁) (α₁ : A₁ ≃⋆ₐ[ℂ] A₁)
    (π₂ : A₂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (α₂ : A₂ ≃⋆ₐ[ℂ] A₂)
    (f : A₁ →⋆ₐ[ℂ] A₂) (hf : ∀ a, f (α₁ a) = α₂ (f a)) :
    PVToeplitz π₁ α₁ →⋆ₐ[ℂ] PVToeplitz π₂ α₂ :=
  PVToeplitz.lift hπ₁ α₁ ((PVToeplitz.baseIncl π₂ α₂).comp f) (PVToeplitz.iso π₂ α₂)
    (PVToeplitz.star_iso_mul_iso π₂ α₂) fun a ↦ by
      change PVToeplitz.iso π₂ α₂ * PVToeplitz.baseIncl π₂ α₂ (f a) =
        PVToeplitz.baseIncl π₂ α₂ (f (α₁ a)) * PVToeplitz.iso π₂ α₂
      rw [hf a, PVToeplitz.iso_mul_baseIncl]

/-- `PVToeplitz.map` intertwines the base inclusions `PVToeplitz.baseIncl`. -/
@[simp] lemma PVToeplitz.map_baseIncl {H₁ H₂ A₁ A₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [CStarAlgebra A₁] [CStarAlgebra A₂]
    {π₁ : A₁ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} (hπ₁ : Function.Injective π₁) (α₁ : A₁ ≃⋆ₐ[ℂ] A₁)
    (π₂ : A₂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (α₂ : A₂ ≃⋆ₐ[ℂ] A₂)
    (f : A₁ →⋆ₐ[ℂ] A₂) (hf : ∀ a, f (α₁ a) = α₂ (f a)) (a : A₁) :
    PVToeplitz.map hπ₁ α₁ π₂ α₂ f hf (PVToeplitz.baseIncl π₁ α₁ a) =
      PVToeplitz.baseIncl π₂ α₂ (f a) :=
  PVToeplitz.lift_baseIncl hπ₁ α₁ _ _ _ _ a

/-- `PVToeplitz.map` sends the generating isometry `PVToeplitz.iso π₁ α₁` to
`PVToeplitz.iso π₂ α₂`. -/
@[simp] lemma PVToeplitz.map_iso {H₁ H₂ A₁ A₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [CStarAlgebra A₁] [CStarAlgebra A₂]
    {π₁ : A₁ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} (hπ₁ : Function.Injective π₁) (α₁ : A₁ ≃⋆ₐ[ℂ] A₁)
    (π₂ : A₂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (α₂ : A₂ ≃⋆ₐ[ℂ] A₂)
    (f : A₁ →⋆ₐ[ℂ] A₂) (hf : ∀ a, f (α₁ a) = α₂ (f a)) :
    PVToeplitz.map hπ₁ α₁ π₂ α₂ f hf (PVToeplitz.iso π₁ α₁) = PVToeplitz.iso π₂ α₂ :=
  PVToeplitz.lift_iso hπ₁ α₁ _ _ _ _

private lemma pvToeplitz_symHom_comp_map {H₁ H₂ A₁ A₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [CStarAlgebra A₁] [CStarAlgebra A₂]
    {π₁ : A₁ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} (hπ₁ : Function.Injective π₁) (α₁ : A₁ ≃⋆ₐ[ℂ] A₁)
    (π₂ : A₂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (α₂ : A₂ ≃⋆ₐ[ℂ] A₂)
    (f : A₁ →⋆ₐ[ℂ] A₂) (hf : ∀ a, f (α₁ a) = α₂ (f a)) :
    (PVToeplitz.symHom π₂ α₂).comp (PVToeplitz.map hπ₁ α₁ π₂ α₂ f hf) =
      (CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf).comp (PVToeplitz.symHom π₁ α₁) :=
  PVToeplitz.ext_of_generators π₁ α₁
    (fun a ↦ by
      change PVToeplitz.sym π₂ α₂ (PVToeplitz.map hπ₁ α₁ π₂ α₂ f hf (PVToeplitz.baseIncl π₁ α₁ a)) =
        CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf (CrossedProductZ.incl π₁ α₁ a)
      rw [PVToeplitz.map, PVToeplitz.lift_baseIncl, CrossedProductZ.map_incl]; rfl)
    (by
      change PVToeplitz.sym π₂ α₂ (PVToeplitz.map hπ₁ α₁ π₂ α₂ f hf (PVToeplitz.iso π₁ α₁)) =
        CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf (CrossedProductZ.shift π₁ α₁ : CrossedProductZ π₁ α₁)
      rw [PVToeplitz.map, PVToeplitz.lift_iso, CrossedProductZ.map_shift]; rfl)

private lemma pvCompactMap_exists {H₁ H₂ A₁ A₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [CStarAlgebra A₁] [CStarAlgebra A₂]
    {π₁ : A₁ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} (hπ₁ : Function.Injective π₁) (α₁ : A₁ ≃⋆ₐ[ℂ] A₁)
    (π₂ : A₂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (α₂ : A₂ ≃⋆ₐ[ℂ] A₂)
    (f : A₁ →⋆ₐ[ℂ] A₂) (hf : ∀ a, f (α₁ a) = α₂ (f a))
    (k : CompactStabAlg (toNonUnitalRep π₁)) :
    ∃ k' : CompactStabAlg (toNonUnitalRep π₂),
      PVToeplitz.incl π₂ α₂ k' = PVToeplitz.map hπ₁ α₁ π₂ α₂ f hf (PVToeplitz.incl π₁ α₁ k) := by
  refine (PVToeplitz.exact π₂ α₂ _).mp ?_
  have hc := DFunLike.congr_fun (pvToeplitz_symHom_comp_map hπ₁ α₁ π₂ α₂ f hf)
    (PVToeplitz.incl π₁ α₁ k)
  change PVToeplitz.sym π₂ α₂ (PVToeplitz.map hπ₁ α₁ π₂ α₂ f hf (PVToeplitz.incl π₁ α₁ k)) =
    CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf (PVToeplitz.sym π₁ α₁ (PVToeplitz.incl π₁ α₁ k)) at hc
  change PVToeplitz.sym π₂ α₂ (PVToeplitz.map hπ₁ α₁ π₂ α₂ f hf (PVToeplitz.incl π₁ α₁ k)) = 0
  rw [hc, PVToeplitz.sym_incl π₁ α₁ k, map_zero]

private noncomputable def pvCompactMap {H₁ H₂ A₁ A₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [CStarAlgebra A₁] [CStarAlgebra A₂]
    {π₁ : A₁ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} (hπ₁ : Function.Injective π₁) (α₁ : A₁ ≃⋆ₐ[ℂ] A₁)
    (π₂ : A₂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (α₂ : A₂ ≃⋆ₐ[ℂ] A₂)
    (f : A₁ →⋆ₐ[ℂ] A₂) (hf : ∀ a, f (α₁ a) = α₂ (f a)) :
    CompactStabAlg (toNonUnitalRep π₁) →⋆ₙₐ[ℂ] CompactStabAlg (toNonUnitalRep π₂) where
  toFun k := (pvCompactMap_exists hπ₁ α₁ π₂ α₂ f hf k).choose
  map_zero' := PVToeplitz.incl_injective π₂ α₂ (by
    have h0 := (pvCompactMap_exists hπ₁ α₁ π₂ α₂ f hf 0).choose_spec
    rw [h0, map_zero, map_zero, map_zero])
  map_add' k₁ k₂ := PVToeplitz.incl_injective π₂ α₂ (by
    have h12 := (pvCompactMap_exists hπ₁ α₁ π₂ α₂ f hf (k₁ + k₂)).choose_spec
    have h1 := (pvCompactMap_exists hπ₁ α₁ π₂ α₂ f hf k₁).choose_spec
    have h2 := (pvCompactMap_exists hπ₁ α₁ π₂ α₂ f hf k₂).choose_spec
    rw [h12, map_add (PVToeplitz.incl π₂ α₂), h1, h2, map_add, map_add])
  map_smul' c k := PVToeplitz.incl_injective π₂ α₂ (by
    have hck := (pvCompactMap_exists hπ₁ α₁ π₂ α₂ f hf (c • k)).choose_spec
    have hk := (pvCompactMap_exists hπ₁ α₁ π₂ α₂ f hf k).choose_spec
    rw [hck, map_smul (PVToeplitz.incl π₂ α₂), hk, map_smul, map_smul]; rfl)
  map_mul' k₁ k₂ := PVToeplitz.incl_injective π₂ α₂ (by
    have h12 := (pvCompactMap_exists hπ₁ α₁ π₂ α₂ f hf (k₁ * k₂)).choose_spec
    have h1 := (pvCompactMap_exists hπ₁ α₁ π₂ α₂ f hf k₁).choose_spec
    have h2 := (pvCompactMap_exists hπ₁ α₁ π₂ α₂ f hf k₂).choose_spec
    rw [h12, map_mul (PVToeplitz.incl π₂ α₂), h1, h2, map_mul, map_mul])
  map_star' k := PVToeplitz.incl_injective π₂ α₂ (by
    have hsk := (pvCompactMap_exists hπ₁ α₁ π₂ α₂ f hf (star k)).choose_spec
    have hk := (pvCompactMap_exists hπ₁ α₁ π₂ α₂ f hf k).choose_spec
    rw [hsk, map_star (PVToeplitz.incl π₂ α₂), hk, map_star, map_star])

private lemma pvCompactMap_spec {H₁ H₂ A₁ A₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [CStarAlgebra A₁] [CStarAlgebra A₂]
    {π₁ : A₁ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} (hπ₁ : Function.Injective π₁) (α₁ : A₁ ≃⋆ₐ[ℂ] A₁)
    (π₂ : A₂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (α₂ : A₂ ≃⋆ₐ[ℂ] A₂)
    (f : A₁ →⋆ₐ[ℂ] A₂) (hf : ∀ a, f (α₁ a) = α₂ (f a))
    (k : CompactStabAlg (toNonUnitalRep π₁)) :
    PVToeplitz.incl π₂ α₂ (pvCompactMap hπ₁ α₁ π₂ α₂ f hf k) =
      PVToeplitz.map hπ₁ α₁ π₂ α₂ f hf (PVToeplitz.incl π₁ α₁ k) :=
  (pvCompactMap_exists hπ₁ α₁ π₂ α₂ f hf k).choose_spec

private lemma pvCompactMap_comp_compactTopLeft {H₁ H₂ A₁ A₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [CStarAlgebra A₁] [CStarAlgebra A₂]
    {π₁ : A₁ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} (hπ₁ : Function.Injective π₁) (α₁ : A₁ ≃⋆ₐ[ℂ] A₁)
    (π₂ : A₂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (α₂ : A₂ ≃⋆ₐ[ℂ] A₂)
    (f : A₁ →⋆ₐ[ℂ] A₂) (hf : ∀ a, f (α₁ a) = α₂ (f a)) :
    (pvCompactMap hπ₁ α₁ π₂ α₂ f hf).comp (compactTopLeft (toNonUnitalRep π₁)) =
      (compactTopLeft (toNonUnitalRep π₂)).comp f.toNonUnitalStarAlgHom := by
  refine NonUnitalStarAlgHom.ext fun a ↦ PVToeplitz.incl_injective π₂ α₂ ?_
  change PVToeplitz.incl π₂ α₂
      (pvCompactMap hπ₁ α₁ π₂ α₂ f hf (compactTopLeft (toNonUnitalRep π₁) a)) =
    PVToeplitz.incl π₂ α₂ (compactTopLeft (toNonUnitalRep π₂) (f a))
  rw [pvCompactMap_spec, ← PVToeplitz.baseIncl_mul_proj_eq_compactTopLeft,
    ← PVToeplitz.baseIncl_mul_proj_eq_compactTopLeft, map_mul, map_sub, map_one, map_mul,
    map_star, PVToeplitz.map_baseIncl, PVToeplitz.map_iso]

/-- **Equivariant naturality of `CrossedProductZ.pvIndexHom`**. -/
theorem CrossedProductZ.pvIndexHom_natural {H₁ H₂ A₁ A₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [CStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [CStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    {π₁ : A₁ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} (hπ₁ : Function.Injective π₁) (α₁ : A₁ ≃⋆ₐ[ℂ] A₁)
    {π₂ : A₂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} (hπ₂ : Function.Injective π₂) (α₂ : A₂ ≃⋆ₐ[ℂ] A₂)
    (f : A₁ →⋆ₐ[ℂ] A₂) (hf : ∀ a, f (α₁ a) = α₂ (f a)) :
    (StarProjection.OrderedK0.map f).comp (CrossedProductZ.pvIndexHom hπ₁ α₁) =
      (CrossedProductZ.pvIndexHom hπ₂ α₂).comp
        (K1Group.map (CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf)) := by
  ext x
  apply (pvCompactK0Equiv hπ₂).injective
  have hc1 : (PVToeplitz.map hπ₁ α₁ π₂ α₂ f hf).toNonUnitalStarAlgHom.comp
      (PVToeplitz.incl π₁ α₁) = (PVToeplitz.incl π₂ α₂).comp (pvCompactMap hπ₁ α₁ π₂ α₂ f hf) :=
    NonUnitalStarAlgHom.ext fun k ↦ (pvCompactMap_spec hπ₁ α₁ π₂ α₂ f hf k).symm
  have hc2 : (CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf).toNonUnitalStarAlgHom.comp
      (PVToeplitz.symHom π₁ α₁).toNonUnitalStarAlgHom =
      (PVToeplitz.symHom π₂ α₂).toNonUnitalStarAlgHom.comp
        (PVToeplitz.map hπ₁ α₁ π₂ α₂ f hf).toNonUnitalStarAlgHom :=
    NonUnitalStarAlgHom.ext fun y ↦
      (DFunLike.congr_fun (pvToeplitz_symHom_comp_map hπ₁ α₁ π₂ α₂ f hf) y).symm
  have hnat := DFunLike.congr_fun
    (indexHom_natural (PVToeplitz.incl_injective π₁ α₁) (PVToeplitz.symHom_surjective π₁ α₁)
      (PVToeplitz.exact π₁ α₁) (PVToeplitz.incl_injective π₂ α₂)
      (PVToeplitz.symHom_surjective π₂ α₂) (PVToeplitz.exact π₂ α₂) hc1 hc2)
    ((NK1.unitalEquiv _).symm x)
  simp only [AddMonoidHom.comp_apply] at hnat
  have hK0 : ∀ a : StarProjection.OrderedK0 A₁,
      pvCompactK0Equiv hπ₂ (StarProjection.OrderedK0.map f a) =
        NK0.map (pvCompactMap hπ₁ α₁ π₂ α₂ f hf) (pvCompactK0Equiv hπ₁ a) := fun a ↦ by
    change NK0.map (compactTopLeft (toNonUnitalRep π₂))
        ((NK0.unitalEquiv A₂).symm (StarProjection.OrderedK0.map f a)) =
      NK0.map (pvCompactMap hπ₁ α₁ π₂ α₂ f hf)
        (NK0.map (compactTopLeft (toNonUnitalRep π₁)) ((NK0.unitalEquiv A₁).symm a))
    have hnu : (NK0.unitalEquiv A₂).symm (StarProjection.OrderedK0.map f a) =
        NK0.map f.toNonUnitalStarAlgHom ((NK0.unitalEquiv A₁).symm a) := by
      apply (NK0.unitalEquiv A₂).injective
      rw [(NK0.unitalEquiv A₂).apply_symm_apply, NK0.unitalEquiv_map,
        (NK0.unitalEquiv A₁).apply_symm_apply]
    rw [hnu, ← AddMonoidHom.comp_apply, ← NK0.map_comp, ← AddMonoidHom.comp_apply,
      ← NK0.map_comp, pvCompactMap_comp_compactTopLeft]
  have hnu1 : NK1.map (CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf).toNonUnitalStarAlgHom
      ((NK1.unitalEquiv _).symm x) =
      (NK1.unitalEquiv _).symm (K1Group.map (CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf) x) := by
    apply (NK1.unitalEquiv _).injective
    rw [NK1.unitalEquiv_map, (NK1.unitalEquiv _).apply_symm_apply,
      (NK1.unitalEquiv _).apply_symm_apply]
  change pvCompactK0Equiv hπ₂
      (StarProjection.OrderedK0.map f (CrossedProductZ.pvIndexHom hπ₁ α₁ x)) =
    pvCompactK0Equiv hπ₂ (CrossedProductZ.pvIndexHom hπ₂ α₂
      (K1Group.map (CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf) x))
  rw [hK0]
  dsimp only [CrossedProductZ.pvIndexHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [(pvCompactK0Equiv hπ₁).apply_symm_apply, (pvCompactK0Equiv hπ₂).apply_symm_apply, hnat, hnu1]

/-- **Equivariant naturality of `CrossedProductZ.pvExpHom`**. -/
theorem CrossedProductZ.pvExpHom_natural {H₁ H₂ A₁ A₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [CStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [CStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    {π₁ : A₁ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} (hπ₁ : Function.Injective π₁) (α₁ : A₁ ≃⋆ₐ[ℂ] A₁)
    {π₂ : A₂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} (hπ₂ : Function.Injective π₂) (α₂ : A₂ ≃⋆ₐ[ℂ] A₂)
    (f : A₁ →⋆ₐ[ℂ] A₂) (hf : ∀ a, f (α₁ a) = α₂ (f a)) :
    (K1Group.map f).comp (CrossedProductZ.pvExpHom hπ₁ α₁) =
      (CrossedProductZ.pvExpHom hπ₂ α₂).comp
        (StarProjection.OrderedK0.map (CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf)) := by
  ext x
  apply (pvCompactK1Equiv hπ₂).injective
  have hc1 : (PVToeplitz.map hπ₁ α₁ π₂ α₂ f hf).toNonUnitalStarAlgHom.comp
      (PVToeplitz.incl π₁ α₁) = (PVToeplitz.incl π₂ α₂).comp (pvCompactMap hπ₁ α₁ π₂ α₂ f hf) :=
    NonUnitalStarAlgHom.ext fun k ↦ (pvCompactMap_spec hπ₁ α₁ π₂ α₂ f hf k).symm
  have hc2 : (CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf).toNonUnitalStarAlgHom.comp
      (PVToeplitz.symHom π₁ α₁).toNonUnitalStarAlgHom =
      (PVToeplitz.symHom π₂ α₂).toNonUnitalStarAlgHom.comp
        (PVToeplitz.map hπ₁ α₁ π₂ α₂ f hf).toNonUnitalStarAlgHom :=
    NonUnitalStarAlgHom.ext fun y ↦
      (DFunLike.congr_fun (pvToeplitz_symHom_comp_map hπ₁ α₁ π₂ α₂ f hf) y).symm
  have hnat := DFunLike.congr_fun
    (expHom_natural (PVToeplitz.incl_injective π₁ α₁) (PVToeplitz.symHom_surjective π₁ α₁)
      (PVToeplitz.exact π₁ α₁) (PVToeplitz.incl_injective π₂ α₂)
      (PVToeplitz.symHom_surjective π₂ α₂) (PVToeplitz.exact π₂ α₂) hc1 hc2)
    ((NK0.unitalEquiv _).symm x)
  simp only [AddMonoidHom.comp_apply] at hnat
  have hK1 : ∀ a : K1Group A₁,
      pvCompactK1Equiv hπ₂ (K1Group.map f a) =
        NK1.map (pvCompactMap hπ₁ α₁ π₂ α₂ f hf) (pvCompactK1Equiv hπ₁ a) := fun a ↦ by
    change NK1.map (compactTopLeft (toNonUnitalRep π₂))
        ((NK1.unitalEquiv A₂).symm (K1Group.map f a)) =
      NK1.map (pvCompactMap hπ₁ α₁ π₂ α₂ f hf)
        (NK1.map (compactTopLeft (toNonUnitalRep π₁)) ((NK1.unitalEquiv A₁).symm a))
    have hnu : (NK1.unitalEquiv A₂).symm (K1Group.map f a) =
        NK1.map f.toNonUnitalStarAlgHom ((NK1.unitalEquiv A₁).symm a) := by
      apply (NK1.unitalEquiv A₂).injective
      rw [(NK1.unitalEquiv A₂).apply_symm_apply, NK1.unitalEquiv_map,
        (NK1.unitalEquiv A₁).apply_symm_apply]
    rw [hnu, ← AddMonoidHom.comp_apply, ← NK1.map_comp, ← AddMonoidHom.comp_apply,
      ← NK1.map_comp, pvCompactMap_comp_compactTopLeft]
  have hnu0 : NK0.map (CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf).toNonUnitalStarAlgHom
      ((NK0.unitalEquiv _).symm x) =
      (NK0.unitalEquiv _).symm
        (StarProjection.OrderedK0.map (CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf) x) := by
    apply (NK0.unitalEquiv _).injective
    rw [NK0.unitalEquiv_map, (NK0.unitalEquiv _).apply_symm_apply,
      (NK0.unitalEquiv _).apply_symm_apply]
  change pvCompactK1Equiv hπ₂ (K1Group.map f (CrossedProductZ.pvExpHom hπ₁ α₁ x)) =
    pvCompactK1Equiv hπ₂ (CrossedProductZ.pvExpHom hπ₂ α₂
      (StarProjection.OrderedK0.map (CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf) x))
  rw [hK1]
  dsimp only [CrossedProductZ.pvExpHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [(pvCompactK1Equiv hπ₁).apply_symm_apply, (pvCompactK1Equiv hπ₂).apply_symm_apply, hnat, hnu0]

end PimsnerVoiculescuSixTerm

/-! ### Section 5: Five Lemma, Equivariant Invariance, and Free-Abelian Splitting -/

section FiveLemmaAndSplitting

private lemma k0_map_comp_starAlgHom {A B C : Type*}
    [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    (ψ : B →⋆ₐ[ℂ] C) (φ : A →⋆ₐ[ℂ] B) :
    (StarProjection.OrderedK0.map ψ).comp (StarProjection.OrderedK0.map φ) =
      StarProjection.OrderedK0.map (ψ.comp φ) := by
  let ψ' : B →⋆ₙ+* C :=
    { toFun := ψ, map_zero' := map_zero ψ, map_add' := map_add ψ, map_mul' := map_mul ψ,
      map_star' := map_star ψ }
  let φ' : A →⋆ₙ+* B :=
    { toFun := φ, map_zero' := map_zero φ, map_add' := map_add φ, map_mul' := map_mul φ,
      map_star' := map_star φ }
  have h1 : StarProjection.OrderedK0.map ψ = StarProjection.OrderedK0.map ψ' :=
    StarProjection.OrderedK0.map_congr fun _ ↦ rfl
  have h2 : StarProjection.OrderedK0.map φ = StarProjection.OrderedK0.map φ' :=
    StarProjection.OrderedK0.map_congr fun _ ↦ rfl
  rw [h1, h2, ← StarProjection.OrderedK0.map_comp]
  exact StarProjection.OrderedK0.map_congr fun _ ↦ rfl

/-- **Equivariant K-theory invariance of `CrossedProductZ`**: if an equivariant unital
$*$-homomorphism $f : A_1 \to A_2$ induces bijections on $K_0$ and $K_1$, then the induced map
$A_1 \rtimes_{\alpha_1} \mathbb{Z} \to A_2 \rtimes_{\alpha_2} \mathbb{Z}$ induces bijections on
both $K_0$ and $K_1$. -/
theorem CrossedProductZ.k0_k1_bijective_of_equivariant {H₁ H₂ A₁ A₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [CStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [CStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    {π₁ : A₁ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} (hπ₁ : Function.Injective π₁) (α₁ : A₁ ≃⋆ₐ[ℂ] A₁)
    {π₂ : A₂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} (hπ₂ : Function.Injective π₂) (α₂ : A₂ ≃⋆ₐ[ℂ] A₂)
    (f : A₁ →⋆ₐ[ℂ] A₂) (hf : ∀ a, f (α₁ a) = α₂ (f a))
    (hK0 : Function.Bijective (StarProjection.OrderedK0.map f))
    (hK1 : Function.Bijective (K1Group.map f)) :
    Function.Bijective (StarProjection.OrderedK0.map (CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf)) ∧
      Function.Bijective (K1Group.map (CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf)) := by
  have hfsymm : ∀ a, f (α₁.symm a) = α₂.symm (f a) := fun a ↦
    α₂.injective (by
      change α₂ (f (α₁.symm a)) = α₂ (α₂.symm (f a))
      rw [← hf, α₁.apply_symm_apply, α₂.apply_symm_apply])
  have hc_k0_sub :
      (AddMonoidHom.id _ - StarProjection.OrderedK0.map α₂.symm.toStarAlgHom).comp
        (StarProjection.OrderedK0.map f) =
      (StarProjection.OrderedK0.map f).comp
        (AddMonoidHom.id _ - StarProjection.OrderedK0.map α₁.symm.toStarAlgHom) := by
    ext x
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, map_sub]
    congr 1
    rw [← AddMonoidHom.comp_apply, k0_map_comp_starAlgHom,
      ← AddMonoidHom.comp_apply, k0_map_comp_starAlgHom]
    exact DFunLike.congr_fun
      (StarProjection.OrderedK0.map_congr fun a ↦ (hfsymm a).symm) x
  have hc_k1_sub :
      (AddMonoidHom.id _ - K1Group.map α₂.symm.toStarAlgHom).comp (K1Group.map f) =
      (K1Group.map f).comp (AddMonoidHom.id _ - K1Group.map α₁.symm.toStarAlgHom) := by
    ext x
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, map_sub]
    congr 1
    rw [← AddMonoidHom.comp_apply, ← K1Group.map_comp,
      ← AddMonoidHom.comp_apply, ← K1Group.map_comp]
    exact DFunLike.congr_fun
      (congrArg K1Group.map (StarAlgHom.ext fun a ↦ (hfsymm a).symm)) x
  have hc_k0_incl :
      (StarProjection.OrderedK0.map (CrossedProductZ.incl π₂ α₂)).comp
        (StarProjection.OrderedK0.map f) =
      (StarProjection.OrderedK0.map (CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf)).comp
        (StarProjection.OrderedK0.map (CrossedProductZ.incl π₁ α₁)) := by
    rw [k0_map_comp_starAlgHom, k0_map_comp_starAlgHom]
    exact StarProjection.OrderedK0.map_congr fun a ↦
      (CrossedProductZ.map_incl hπ₁ α₁ π₂ α₂ f hf a).symm
  have hc_k1_incl :
      (K1Group.map (CrossedProductZ.incl π₂ α₂)).comp (K1Group.map f) =
      (K1Group.map (CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf)).comp
        (K1Group.map (CrossedProductZ.incl π₁ α₁)) := by
    rw [← K1Group.map_comp, ← K1Group.map_comp]
    exact congrArg K1Group.map
      (StarAlgHom.ext fun a ↦ (CrossedProductZ.map_incl hπ₁ α₁ π₂ α₂ f hf a).symm)
  constructor
  · exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      _ _ _ _ _ _ _ _ _ _ _ _ _ hc_k0_sub hc_k0_incl
      (CrossedProductZ.pvExpHom_natural hπ₁ α₁ hπ₂ α₂ f hf).symm hc_k1_sub
      (CrossedProductZ.pv_exact_k0_incl hπ₁ α₁)
      (CrossedProductZ.pv_exact_k0_crossed hπ₁ α₁)
      (CrossedProductZ.pv_exact_k1_after_exp hπ₁ α₁)
      (CrossedProductZ.pv_exact_k0_incl hπ₂ α₂)
      (CrossedProductZ.pv_exact_k0_crossed hπ₂ α₂)
      (CrossedProductZ.pv_exact_k1_after_exp hπ₂ α₂)
      hK0.2 hK0 hK1 hK1.1
  · exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      _ _ _ _ _ _ _ _ _ _ _ _ _ hc_k1_sub hc_k1_incl
      (CrossedProductZ.pvIndexHom_natural hπ₁ α₁ hπ₂ α₂ f hf).symm hc_k0_sub
      (CrossedProductZ.pv_exact_k1_incl hπ₁ α₁)
      (CrossedProductZ.pv_exact_k1_crossed hπ₁ α₁)
      (CrossedProductZ.pv_exact_k0_after_index hπ₁ α₁)
      (CrossedProductZ.pv_exact_k1_incl hπ₂ α₂)
      (CrossedProductZ.pv_exact_k1_crossed hπ₂ α₂)
      (CrossedProductZ.pv_exact_k0_after_index hπ₂ α₂)
      hK1.2 hK1 hK0 hK0.1

/-- Any short exact sequence $0 \to G_1 \to G_2 \to \mathbb{Z}^I \to 0$ with finite $I$ splits. -/
theorem short_exact_split_pi_int {G₁ G₂ I : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [Finite I]
    {f : G₁ →+ G₂} {g : G₂ →+ (I → ℤ)}
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : ∀ y : G₂, g y = 0 ↔ ∃ x : G₁, f x = y) :
    Nonempty (G₂ ≃+ G₁ × (I → ℤ)) := by
  classical
  cases nonempty_fintype I
  let e : I → G₂ := fun i ↦ (hg (Pi.single i 1)).choose
  have he : ∀ i, g (e i) = Pi.single i 1 := fun i ↦ (hg (Pi.single i 1)).choose_spec
  let s : (I → ℤ) →+ G₂ :=
    { toFun := fun v ↦ ∑ i : I, v i • e i
      map_zero' := by simp
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
  have hgs : ∀ v : I → ℤ, g (s v) = v := fun v ↦ by
    ext j
    change (g (∑ i : I, v i • e i)) j = v j
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [map_zsmul, he, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro i _ hij
      rw [map_zsmul, he, Pi.smul_apply, Pi.single_eq_of_ne hij.symm, smul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsub : ∀ y : G₂, ∃ x : G₁, f x = y - s (g y) := fun y ↦
    (hex _).mp (by rw [map_sub, hgs, sub_self])
  let p : G₂ →+ G₁ :=
    { toFun := fun y ↦ (hsub y).choose
      map_zero' := hf (by
        have h0 := (hsub 0).choose_spec
        rw [h0, map_zero, map_zero, map_zero, sub_self])
      map_add' := fun y₁ y₂ ↦ hf (by
        have h12 := (hsub (y₁ + y₂)).choose_spec
        have h1 := (hsub y₁).choose_spec
        have h2 := (hsub y₂).choose_spec
        rw [map_add f, h12, h1, h2, map_add g, map_add s]
        abel) }
  have hp_spec : ∀ y, f (p y) = y - s (g y) := fun y ↦ (hsub y).choose_spec
  refine ⟨{
    toFun := fun y ↦ (p y, g y)
    invFun := fun pair ↦ f pair.1 + s pair.2
    left_inv := fun y ↦ by dsimp only; rw [hp_spec, sub_add_cancel]
    right_inv := fun ⟨x, v⟩ ↦ by
      dsimp only
      have hg' : g (f x + s v) = v := by
        rw [map_add, (hex (f x)).mpr ⟨x, rfl⟩, zero_add, hgs]
      refine Prod.ext (hf ?_) hg'
      rw [hp_spec, hg', add_sub_cancel_right]
    map_add' := fun y₁ y₂ ↦ Prod.ext (map_add p y₁ y₂) (map_add g y₁ y₂) }⟩

/-- **Free-abelian splitting for `CrossedProductZ`**: if $\alpha^{-1}$ acts trivially on $K_0(A)$
and $K_1(A)$, and $K_0(A) \simeq_+ \mathbb{Z}^{I_0}$, $K_1(A) \simeq_+ \mathbb{Z}^{I_1}$ with
$I_0, I_1$ finite, then
$K_0(A \rtimes_\alpha \mathbb{Z}) \simeq_+ \mathbb{Z}^{I_0} \times \mathbb{Z}^{I_1}$ and
$K_1(A \rtimes_\alpha \mathbb{Z}) \simeq_+ \mathbb{Z}^{I_1} \times \mathbb{Z}^{I_0}$. -/
theorem CrossedProductZ.k0_k1_equiv_prod_of_id_action {H A I₀ I₁ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Finite I₀] [Finite I₁]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (hα0 : StarProjection.OrderedK0.map α.symm.toStarAlgHom = AddMonoidHom.id _)
    (hα1 : K1Group.map α.symm.toStarAlgHom = AddMonoidHom.id _)
    (e₀ : StarProjection.OrderedK0 A ≃+ (I₀ → ℤ))
    (e₁ : K1Group A ≃+ (I₁ → ℤ)) :
    Nonempty (StarProjection.OrderedK0 (CrossedProductZ π α) ≃+ ((I₀ → ℤ) × (I₁ → ℤ))) ∧
      Nonempty (K1Group (CrossedProductZ π α) ≃+ ((I₁ → ℤ) × (I₀ → ℤ))) := by
  have hsub0 : AddMonoidHom.id _ - StarProjection.OrderedK0.map α.symm.toStarAlgHom = 0 := by
    rw [hα0, sub_self]
  have hsub1 : AddMonoidHom.id _ - K1Group.map α.symm.toStarAlgHom = 0 := by
    rw [hα1, sub_self]
  constructor
  · have hinj : Function.Injective (StarProjection.OrderedK0.map (CrossedProductZ.incl π α)) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, rfl⟩ := (CrossedProductZ.pv_exact_k0_incl hπ α x).mp hx
      rw [hsub0]; rfl
    have hsurj : Function.Surjective (e₁.toAddMonoidHom.comp (CrossedProductZ.pvExpHom hπ α)) := by
      intro v
      obtain ⟨x, hx⟩ := (CrossedProductZ.pv_exact_k1_after_exp hπ α (e₁.symm v)).mp
        (by rw [hsub1]; rfl)
      exact ⟨x, by change e₁ (CrossedProductZ.pvExpHom hπ α x) = v; rw [hx, e₁.apply_symm_apply]⟩
    have hex : ∀ x, (e₁.toAddMonoidHom.comp (CrossedProductZ.pvExpHom hπ α)) x = 0 ↔
        ∃ a, StarProjection.OrderedK0.map (CrossedProductZ.incl π α) a = x := fun x ↦ by
      rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, map_eq_zero_iff e₁ e₁.injective]
      exact CrossedProductZ.pv_exact_k0_crossed hπ α x
    obtain ⟨E⟩ := short_exact_split_pi_int hinj hsurj hex
    exact ⟨E.trans (AddEquiv.prodCongr e₀ (AddEquiv.refl (I₁ → ℤ)))⟩
  · have hinj : Function.Injective (K1Group.map (CrossedProductZ.incl π α)) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, rfl⟩ := (CrossedProductZ.pv_exact_k1_incl hπ α x).mp hx
      rw [hsub1]; rfl
    have hsurj : Function.Surjective
        (e₀.toAddMonoidHom.comp (CrossedProductZ.pvIndexHom hπ α)) := by
      intro v
      obtain ⟨x, hx⟩ := (CrossedProductZ.pv_exact_k0_after_index hπ α (e₀.symm v)).mp
        (by rw [hsub0]; rfl)
      exact ⟨x, by change e₀ (CrossedProductZ.pvIndexHom hπ α x) = v; rw [hx, e₀.apply_symm_apply]⟩
    have hex : ∀ x, (e₀.toAddMonoidHom.comp (CrossedProductZ.pvIndexHom hπ α)) x = 0 ↔
        ∃ a, K1Group.map (CrossedProductZ.incl π α) a = x := fun x ↦ by
      rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, map_eq_zero_iff e₀ e₀.injective]
      exact CrossedProductZ.pv_exact_k1_crossed hπ α x
    obtain ⟨E⟩ := short_exact_split_pi_int hinj hsurj hex
    exact ⟨E.trans (AddEquiv.prodCongr e₁ (AddEquiv.refl (I₀ → ℤ)))⟩

end FiveLemmaAndSplitting

end CStarAlgebra

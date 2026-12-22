module

public import PaperLib.Analysis.OperatorAlgebraClassification.TrivialToeplitz
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# General Bott Periodicity, the Six-Term Exact Sequence, and Trivial Toeplitz Index

Establishes:
1. The natural non-unital Bott periodicity isomorphism
   `bottIso A : NK0 A ≃+ NK1 (Suspension A)`.
2. The natural exponential connecting homomorphism
   `expHom hj hπ hexact : NK0 B →+ NK1 I` and full 6-term exactness for any short exact sequence
   $0 \to I \xrightarrow{j} A \xrightarrow{\pi} B \to 0$.
3. Bijectivity of `indexHom` for the non-unital trivial Toeplitz extension
   $0 \to \mathcal{K}_\pi(A) \to \mathcal{T}_0(\pi) \to SA \to 0$ of any faithful representation
   $\pi$ (Step A).

## Main declarations

- `CStarAlgebra.bottIso`, `CStarAlgebra.map_inr_bottEquiv`, `CStarAlgebra.bottIso_natural`:
  natural nonunital Bott periodicity isomorphism $NK_0(A) \simeq_+ NK_1(SA)$.
- `CStarAlgebra.expHom`, `CStarAlgebra.expHom_natural`, `CStarAlgebra.expHom_exact_at_nk0`,
  `CStarAlgebra.expHom_exact_at_nk1`: natural exponential connecting map and six-term exactness.
- `CStarAlgebra.subsingleton_middle_of_connecting_bijective`: vanishing of $NK_0$ and $NK_1$ for
  the middle algebra when both connecting homomorphisms are bijective.
- `CStarAlgebra.unitizeRep`, `CStarAlgebra.conjEmbed`, `CStarAlgebra.unitizeCompactIncl`,
  `CStarAlgebra.unitizeToeplitzIncl`: unitization comparison maps for the trivial Toeplitz
  extension.
- `CStarAlgebra.indexHom_trivialToeplitzZero_bottEquiv`,
  `CStarAlgebra.indexHom_trivialToeplitzZero_bijective`: index formula and bijectivity for
  `TrivialToeplitzZero`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Topology InnerProductSpace
open Filter

namespace CStarAlgebra

/-! ### Section 1: General Non-Unital Bott Periodicity -/

/-- Exactness of the unitization sequence: the kernel of `unitizationFstHom A` is the range of
`Unitization.inrNonUnitalStarAlgHom ℂ A`. -/
lemma unitization_exact (A : Type*) [NonUnitalCStarAlgebra A] (x : Unitization ℂ A) :
    (unitizationFstHom A).toNonUnitalStarAlgHom x = 0 ↔
      ∃ a : A, Unitization.inrNonUnitalStarAlgHom ℂ A a = x := by
  constructor
  · intro hx
    have hfst : x.fst = 0 := by
      simpa [unitizationFstHom_apply] using hx
    refine ⟨x.snd, ?_⟩
    have h := Unitization.inl_fst_add_inr_snd_eq x
    rw [hfst, Unitization.inl_zero, zero_add] at h
    exact h
  · rintro ⟨a, rfl⟩
    change unitizationFstHom A (Unitization.inr a) = 0
    simp

section NonUnitalBott

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- For any non-unital $C^*$-algebra $A$, `NK0.map inr` identifies $NK_0(A)$ with the inclusion
into $NK_0(A^{+1}) \simeq K_0(A^{+1})$. -/
theorem nk0_map_inr_eq_unitalEquiv_symm (g : NK0 A) :
    NK0.map (Unitization.inrNonUnitalStarAlgHom ℂ A) g =
      (NK0.unitalEquiv (Unitization ℂ A)).symm g.val := by
  apply (NK0.unitalEquiv (Unitization ℂ A)).injective
  rw [(NK0.unitalEquiv (Unitization ℂ A)).apply_symm_apply]
  rw [NK0.unitalEquiv_apply, NK0.coe_map]
  let ψ₁ := Unitization.starMap (Unitization.inrNonUnitalStarAlgHom ℂ A)
  let ψ₂ := (unitizationUnitalEquiv (Unitization ℂ A)).toStarAlgHom
  let φ₁ : Unitization ℂ A →⋆ₙ+* Unitization ℂ (Unitization ℂ A) :=
    { toFun := ψ₁
      map_zero' := map_zero ψ₁
      map_add' := map_add ψ₁
      map_mul' := map_mul ψ₁
      map_star' := map_star ψ₁ }
  let φ₂ : Unitization ℂ (Unitization ℂ A) →⋆ₙ+* (Unitization ℂ A × ℂ) :=
    { toFun := ψ₂
      map_zero' := map_zero ψ₂
      map_add' := map_add ψ₂
      map_mul' := map_mul ψ₂
      map_star' := map_star ψ₂ }
  let φ₃ : (Unitization ℂ A × ℂ) →⋆ₙ+* Unitization ℂ A :=
    StarProjection.ProjectionMonoid.fstStarRingHom
  have h1 : StarProjection.OrderedK0.map ψ₁ g.val = StarProjection.OrderedK0.map φ₁ g.val :=
    DFunLike.congr_fun (StarProjection.OrderedK0.map_congr fun _ ↦ rfl) g.val
  have h2 : StarProjection.OrderedK0.map ψ₂ (StarProjection.OrderedK0.map φ₁ g.val) =
      StarProjection.OrderedK0.map φ₂ (StarProjection.OrderedK0.map φ₁ g.val) :=
    DFunLike.congr_fun (StarProjection.OrderedK0.map_congr fun _ ↦ rfl) _
  rw [h1, h2]
  change StarProjection.OrderedK0.map φ₃
      (StarProjection.OrderedK0.map φ₂ (StarProjection.OrderedK0.map φ₁ g.val)) = g.val
  rw [← AddMonoidHom.comp_apply, ← StarProjection.OrderedK0.map_comp,
    ← AddMonoidHom.comp_apply, ← StarProjection.OrderedK0.map_comp]
  have hcomp : ∀ x : Unitization ℂ A,
      (φ₃.comp (φ₂.comp φ₁)) x = (NonUnitalStarRingHom.id (Unitization ℂ A)) x := fun x ↦ by
    change (Unitization.starMap (Unitization.inrNonUnitalStarAlgHom ℂ A) x).snd +
        algebraMap ℂ (Unitization ℂ A)
          (Unitization.starMap (Unitization.inrNonUnitalStarAlgHom ℂ A) x).fst = x
    simp only [Unitization.starMap_apply, Unitization.algebraMap_eq_inl,
      Unitization.snd_add, Unitization.snd_inl, zero_add, Unitization.snd_inr,
      Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero]
    rw [add_comm]
    exact Unitization.inl_fst_add_inr_snd_eq x
  exact (DFunLike.congr_fun (StarProjection.OrderedK0.map_congr hcomp) g.val).trans
    (by simp)

variable (A) in
/-- Split exactness of `NK1` for $0 \to SA \to S(A^{+1}) \to S\mathbb{C} \to 0$. -/
theorem suspension_unitization_nk1_split_exact :
    Function.Injective (NK1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A))) ∧
      Function.Surjective
        (NK1.map (Suspension.map (unitizationFstHom A).toNonUnitalStarAlgHom)) ∧
      (∀ y : NK1 (Suspension (Unitization ℂ A)),
        NK1.map (Suspension.map (unitizationFstHom A).toNonUnitalStarAlgHom) y = 0 ↔
          ∃ z : NK1 (Suspension A),
            NK1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) z = y) := by
  have hj : Function.Injective (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) :=
    Suspension.map_injective Unitization.inr_injective
  have hex : ∀ f : Suspension (Unitization ℂ A),
      Suspension.map (unitizationFstHom A).toNonUnitalStarAlgHom f = 0 ↔
        ∃ g : Suspension A, Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A) g = f :=
    Suspension.map_exact Unitization.inr_injective (unitization_exact A)
  have hsplit : (Suspension.map (unitizationFstHom A).toNonUnitalStarAlgHom).comp
      (Suspension.map (unitizationInlHom A).toNonUnitalStarAlgHom) =
      NonUnitalStarAlgHom.id ℂ (Suspension ℂ) := by
    refine NonUnitalStarAlgHom.ext fun f ↦ Suspension.ext fun t ↦ ?_
    change unitizationFstHom A (Unitization.inl (f.toContinuousMap t)) = f.toContinuousMap t
    simp
  exact nk1_split_exact hj hex hsplit

/-- The suspended scalar projection annihilates `unitalBottEquiv (Unitization ℂ A) g.val`. -/
lemma nk1_map_susp_fst_unitalBottEquiv
    [PartialOrder (Unitization ℂ A)] [StarOrderedRing (Unitization ℂ A)] (g : NK0 A) :
    NK1.map (Suspension.map (unitizationFstHom A).toNonUnitalStarAlgHom)
      (unitalBottEquiv (Unitization ℂ A) g.val) = 0 := by
  rw [unitalBottEquiv_natural (unitizationFstHom A) g.val]
  have hg : StarProjection.OrderedK0.map (unitizationFstHom A) g.val = 0 := g.property
  rw [hg, map_zero]

variable (A) in
/-- **General Bott periodicity isomorphism** $NK_0(A) \simeq_+ NK_1(SA)$ for any non-unital
$C^*$-algebra $A$. -/
noncomputable def bottIso :
    NK0 A ≃+ NK1 (Suspension A) := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder (Unitization ℂ A)
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing (Unitization ℂ A)
  have ⟨hinj, _, hex⟩ := suspension_unitization_nk1_split_exact A
  have hex_g : ∀ g : NK0 A, ∃ z : NK1 (Suspension A),
      NK1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) z =
        unitalBottEquiv (Unitization ℂ A) g.val := fun g ↦
    (hex (unitalBottEquiv (Unitization ℂ A) g.val)).mp (nk1_map_susp_fst_unitalBottEquiv g)
  let β : NK0 A →+ NK1 (Suspension A) :=
    { toFun := fun g ↦ (hex_g g).choose
      map_zero' := hinj (by rw [(hex_g 0).choose_spec, map_zero]; exact map_zero _)
      map_add' := fun g₁ g₂ ↦ hinj (by
        rw [(hex_g (g₁ + g₂)).choose_spec, map_add, (hex_g g₁).choose_spec,
          (hex_g g₂).choose_spec, AddSubgroup.coe_add, map_add]) }
  have hβ_spec : ∀ g : NK0 A,
      NK1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) (β g) =
        unitalBottEquiv (Unitization ℂ A) g.val := fun g ↦ (hex_g g).choose_spec
  refine AddEquiv.ofBijective β ⟨?_, ?_⟩
  · intro g₁ g₂ h
    have h' := congrArg
      (NK1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A))) h
    rw [hβ_spec, hβ_spec] at h'
    exact Subtype.ext ((unitalBottEquiv (Unitization ℂ A)).injective h')
  · intro z
    let y := NK1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) z
    let x := (unitalBottEquiv (Unitization ℂ A)).symm y
    have hx_mem : StarProjection.OrderedK0.map (unitizationFstHom A) x = 0 := by
      apply (unitalBottEquiv ℂ).injective
      rw [map_zero, ← unitalBottEquiv_natural (unitizationFstHom A) x]
      dsimp only [x]
      rw [(unitalBottEquiv (Unitization ℂ A)).apply_symm_apply]
      exact (hex y).mpr ⟨z, rfl⟩
    refine ⟨⟨x, hx_mem⟩, hinj ?_⟩
    rw [hβ_spec]
    exact (unitalBottEquiv (Unitization ℂ A)).apply_symm_apply y

/-- Characterization of `bottIso A` via the suspension of `Unitization.inr`. -/
theorem map_inr_bottEquiv
    [PartialOrder (Unitization ℂ A)] [StarOrderedRing (Unitization ℂ A)] (g : NK0 A) :
    NK1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) (bottIso A g) =
      unitalBottEquiv (Unitization ℂ A) g.val := by
  have hspec :
      NK1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) (bottIso A g) =
        @unitalBottEquiv (Unitization ℂ A) _ (CStarAlgebra.spectralOrder (Unitization ℂ A))
          (CStarAlgebra.spectralOrderedRing (Unitization ℂ A)) g.val :=
    let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder (Unitization ℂ A)
    let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing (Unitization ℂ A)
    Classical.choose_spec
      ((suspension_unitization_nk1_split_exact A).2.2
        (unitalBottEquiv (Unitization ℂ A) g.val) |>.mp (nk1_map_susp_fst_unitalBottEquiv g))
  have hnat := @unitalBottEquiv_natural (Unitization ℂ A) (Unitization ℂ A) _
    (CStarAlgebra.spectralOrder (Unitization ℂ A))
    (CStarAlgebra.spectralOrderedRing (Unitization ℂ A)) _ _ _
    (StarAlgHom.id ℂ (Unitization ℂ A)) g.val
  have hid_susp : Suspension.map (StarAlgHom.id ℂ (Unitization ℂ A)).toNonUnitalStarAlgHom =
      NonUnitalStarAlgHom.id ℂ (Suspension (Unitization ℂ A)) :=
    NonUnitalStarAlgHom.ext fun _ ↦ Suspension.ext fun _ ↦ rfl
  have hid_k0 : StarProjection.OrderedK0.map (StarAlgHom.id ℂ (Unitization ℂ A)) g.val = g.val := by
    have h := StarProjection.OrderedK0.map_congr
      (φ := StarAlgHom.id ℂ (Unitization ℂ A))
      (ψ := NonUnitalStarRingHom.id (Unitization ℂ A)) (fun _ ↦ rfl)
    exact (DFunLike.congr_fun h g.val).trans (by simp)
  rw [hid_susp, NK1.map_id, AddMonoidHom.id_apply, hid_k0] at hnat
  exact hspec.trans hnat

/-- **Naturality of `bottIso`**: $NK_1(S\varphi) \circ \beta_A = \beta_B \circ NK_0(\varphi)$. -/
theorem bottIso_natural (φ : A →⋆ₙₐ[ℂ] B) :
    (NK1.map (Suspension.map φ)).comp (bottIso A).toAddMonoidHom =
      (bottIso B).toAddMonoidHom.comp (NK0.map φ) := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder (Unitization ℂ A)
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing (Unitization ℂ A)
  let _ : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder (Unitization ℂ B)
  let _ : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing (Unitization ℂ B)
  refine AddMonoidHom.ext fun g ↦ ?_
  apply (suspension_unitization_nk1_split_exact B).1
  change NK1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ B))
      (NK1.map (Suspension.map φ) (bottIso A g)) =
    NK1.map (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ B))
      (bottIso B (NK0.map φ g))
  rw [map_inr_bottEquiv, NK0.coe_map, ← AddMonoidHom.comp_apply, ← NK1.map_comp]
  have hsq : (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ B)).comp (Suspension.map φ) =
      (Suspension.map (Unitization.starMap φ).toNonUnitalStarAlgHom).comp
        (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) := by
    refine NonUnitalStarAlgHom.ext fun f ↦ Suspension.ext fun t ↦ ?_
    change Unitization.inr (φ (f.toContinuousMap t)) =
      Unitization.starMap φ (Unitization.inr (f.toContinuousMap t))
    exact (Unitization.starMap_inr φ (f.toContinuousMap t)).symm
  rw [hsq, NK1.map_comp, AddMonoidHom.comp_apply, map_inr_bottEquiv,
    unitalBottEquiv_natural (Unitization.starMap φ) g.val]

end NonUnitalBott

/-! ### Section 2: The Exponential Connecting Map and Six-Term Exact Sequence -/

section ExponentialMap

variable {I A B I₂ A₂ B₂ : Type*}
  [NonUnitalCStarAlgebra I] [PartialOrder I] [StarOrderedRing I]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra I₂] [PartialOrder I₂] [StarOrderedRing I₂]
  [NonUnitalCStarAlgebra A₂] [NonUnitalCStarAlgebra B₂]

/-- The **exponential connecting homomorphism** $\mathrm{exp} : NK_0(B) \to NK_1(I)$ of a short
exact sequence $0 \to I \xrightarrow{j} A \xrightarrow{\pi} B \to 0$, defined as the composition
$$NK_0(B) \xrightarrow{\beta_B} NK_1(SB) \xrightarrow{\delta_{S}} NK_0(SI)
  \xrightarrow{\delta_{\mathrm{cone}}^{-1}} NK_1(I).$$ -/
noncomputable def expHom {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a) :
    NK0 B →+ NK1 I :=
  (coneIndexEquiv I).symm.toAddMonoidHom.comp
    ((indexHom (Suspension.map_injective hj) (Suspension.map_surjective hπ)
        (Suspension.map_exact hj hexact)).comp
      (bottIso B).toAddMonoidHom)

/-- Evaluation formula for the exponential connecting homomorphism `expHom`. -/
lemma expHom_apply {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a) (x : NK0 B) :
    expHom hj hπ hexact x =
      (coneIndexEquiv I).symm
        (indexHom (Suspension.map_injective hj) (Suspension.map_surjective hπ)
          (Suspension.map_exact hj hexact) (bottIso B x)) := rfl

/-- **Naturality of `expHom`** for morphisms of short exact sequences. -/
theorem expHom_natural
    {j₁ : I →⋆ₙₐ[ℂ] A} {π₁ : A →⋆ₙₐ[ℂ] B}
    (hj₁ : Function.Injective j₁) (hπ₁ : Function.Surjective π₁)
    (hex₁ : ∀ a : A, π₁ a = 0 ↔ ∃ x : I, j₁ x = a)
    {j₂ : I₂ →⋆ₙₐ[ℂ] A₂} {π₂ : A₂ →⋆ₙₐ[ℂ] B₂}
    (hj₂ : Function.Injective j₂) (hπ₂ : Function.Surjective π₂)
    (hex₂ : ∀ a : A₂, π₂ a = 0 ↔ ∃ x : I₂, j₂ x = a)
    {fI : I →⋆ₙₐ[ℂ] I₂} {fA : A →⋆ₙₐ[ℂ] A₂} {fB : B →⋆ₙₐ[ℂ] B₂}
    (hcomm₁ : fA.comp j₁ = j₂.comp fI) (hcomm₂ : fB.comp π₁ = π₂.comp fA) :
    (NK1.map fI).comp (expHom hj₁ hπ₁ hex₁) =
      (expHom hj₂ hπ₂ hex₂).comp (NK0.map fB) := by
  refine AddMonoidHom.ext fun x ↦ ?_
  apply (coneIndexEquiv I₂).injective
  have hcI : NK0.map (Suspension.map fI) (coneIndexEquiv I (expHom hj₁ hπ₁ hex₁ x)) =
      coneIndexEquiv I₂ (NK1.map fI (expHom hj₁ hπ₁ hex₁ x)) :=
    DFunLike.congr_fun (coneIndexEquiv_natural fI) (expHom hj₁ hπ₁ hex₁ x)
  have hScomm₁ : (Suspension.map fA).comp (Suspension.map j₁) =
      (Suspension.map j₂).comp (Suspension.map fI) := by
    refine NonUnitalStarAlgHom.ext fun f ↦ Suspension.ext fun t ↦ ?_
    exact DFunLike.congr_fun hcomm₁ (f.toContinuousMap t)
  have hScomm₂ : (Suspension.map fB).comp (Suspension.map π₁) =
      (Suspension.map π₂).comp (Suspension.map fA) := by
    refine NonUnitalStarAlgHom.ext fun f ↦ Suspension.ext fun t ↦ ?_
    exact DFunLike.congr_fun hcomm₂ (f.toContinuousMap t)
  have hind : NK0.map (Suspension.map fI)
        (indexHom (Suspension.map_injective hj₁) (Suspension.map_surjective hπ₁)
          (Suspension.map_exact hj₁ hex₁) (bottIso B x)) =
      indexHom (Suspension.map_injective hj₂) (Suspension.map_surjective hπ₂)
        (Suspension.map_exact hj₂ hex₂) (NK1.map (Suspension.map fB) (bottIso B x)) :=
    DFunLike.congr_fun
      (indexHom_natural (Suspension.map_injective hj₁) (Suspension.map_surjective hπ₁)
        (Suspension.map_exact hj₁ hex₁)
        (Suspension.map_injective hj₂) (Suspension.map_surjective hπ₂)
        (Suspension.map_exact hj₂ hex₂) hScomm₁ hScomm₂)
      (bottIso B x)
  have hbott : NK1.map (Suspension.map fB) (bottIso B x) = bottIso B₂ (NK0.map fB x) :=
    DFunLike.congr_fun (bottIso_natural fB) x
  change coneIndexEquiv I₂ (NK1.map fI (expHom hj₁ hπ₁ hex₁ x)) =
    coneIndexEquiv I₂ (expHom hj₂ hπ₂ hex₂ (NK0.map fB x))
  rw [← hcI, expHom_apply, expHom_apply, (coneIndexEquiv I).apply_symm_apply,
    (coneIndexEquiv I₂).apply_symm_apply, hind, hbott]

/-- **Exactness at $NK_0(B)$**: $\ker(\mathrm{exp}) = \mathrm{im}(NK_0(\pi))$. -/
theorem expHom_exact_at_nk0 {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a) (x : NK0 B) :
    expHom hj hπ hexact x = 0 ↔ ∃ a : NK0 A, NK0.map π a = x := by
  have h1 : expHom hj hπ hexact x = 0 ↔
      indexHom (Suspension.map_injective hj) (Suspension.map_surjective hπ)
        (Suspension.map_exact hj hexact) (bottIso B x) = 0 := by
    rw [expHom_apply]
    exact map_eq_zero_iff (coneIndexEquiv I).symm (coneIndexEquiv I).symm.injective
  rw [h1, indexHom_exact_at_nk1 (Suspension.map_injective hj) (Suspension.map_surjective hπ)
    (Suspension.map_exact hj hexact)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(bottIso A).symm y, (bottIso B).injective ?_⟩
    have hnat : NK1.map (Suspension.map π) (bottIso A ((bottIso A).symm y)) =
        bottIso B (NK0.map π ((bottIso A).symm y)) :=
      DFunLike.congr_fun (bottIso_natural π) ((bottIso A).symm y)
    rw [← hnat, (bottIso A).apply_symm_apply, hy]
  · rintro ⟨a, rfl⟩
    refine ⟨bottIso A a, ?_⟩
    exact DFunLike.congr_fun (bottIso_natural π) a

/-- **Exactness at $NK_1(I)$**: $\ker(NK_1(j)) = \mathrm{im}(\mathrm{exp})$. -/
theorem expHom_exact_at_nk1 [PartialOrder A] [StarOrderedRing A]
    {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a) (z : NK1 I) :
    NK1.map j z = 0 ↔ ∃ x : NK0 B, expHom hj hπ hexact x = z := by
  have h1 : NK1.map j z = 0 ↔ NK0.map (Suspension.map j) (coneIndexEquiv I z) = 0 := by
    have hnat : NK0.map (Suspension.map j) (coneIndexEquiv I z) =
        coneIndexEquiv A (NK1.map j z) :=
      DFunLike.congr_fun (coneIndexEquiv_natural j) z
    rw [hnat]
    exact (map_eq_zero_iff (coneIndexEquiv A) (coneIndexEquiv A).injective).symm
  rw [h1, indexHom_exact_at_nk0 (Suspension.map_injective hj) (Suspension.map_surjective hπ)
    (Suspension.map_exact hj hexact)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(bottIso B).symm y, ?_⟩
    rw [expHom_apply, (bottIso B).apply_symm_apply, hy, (coneIndexEquiv I).symm_apply_apply]
  · rintro ⟨x, rfl⟩
    refine ⟨bottIso B x, ?_⟩
    rw [expHom_apply, (coneIndexEquiv I).apply_symm_apply]

/-- If both connecting maps `indexHom` and `expHom` of a short exact sequence are bijective,
then the middle $C^*$-algebra has trivial $NK_0$ and $NK_1$. -/
theorem subsingleton_middle_of_connecting_bijective
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a)
    (hind : Function.Bijective (indexHom hj hπ hexact))
    (hexp : Function.Bijective (expHom hj hπ hexact)) :
    Subsingleton (NK0 A) ∧ Subsingleton (NK1 A) := by
  refine ⟨subsingleton_of_forall_eq 0 fun a ↦ ?_, subsingleton_of_forall_eq 0 fun a ↦ ?_⟩
  · have hπ0 : NK0.map π a = 0 := hexp.1 (by
      rw [map_zero]
      exact (expHom_exact_at_nk0 hj hπ hexact (NK0.map π a)).mpr ⟨a, rfl⟩)
    obtain ⟨z, rfl⟩ := (nk0_half_exact hj hπ hexact a).mp hπ0
    obtain ⟨y, rfl⟩ := hind.2 z
    exact (indexHom_exact_at_nk0 hj hπ hexact (indexHom hj hπ hexact y)).mpr ⟨y, rfl⟩
  · have hπ0 : NK1.map π a = 0 := hind.1 (by
      rw [map_zero]
      exact (indexHom_exact_at_nk1 hj hπ hexact (NK1.map π a)).mpr ⟨a, rfl⟩)
    obtain ⟨z, rfl⟩ := (nk1_half_exact hj hπ hexact a).mp hπ0
    obtain ⟨x, rfl⟩ := hexp.2 z
    exact (expHom_exact_at_nk1 hj hπ hexact (expHom hj hπ hexact x)).mpr ⟨x, rfl⟩

end ExponentialMap

/-! ### Section 3: Step A — Bijectivity of `indexHom` for `TrivialToeplitzZero` -/

section EmbedBasic

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Canonical isometric embedding $H \hookrightarrow H \oplus_2 \mathbb{C}$, $v \mapsto (v, 0)$. -/
noncomputable def embedL : H →L[ℂ] WithLp 2 (H × ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (v, (0 : ℂ))
      map_add' := fun v w ↦ (WithLp.equiv 2 (H × ℂ)).injective (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun c v ↦ (WithLp.equiv 2 (H × ℂ)).injective (Prod.ext rfl (smul_zero c).symm) }
    1 fun v ↦ by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (v, (0 : ℂ))‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (norm_nonneg _) hsq.le

/-- Orthogonal projection $H \oplus_2 \mathbb{C} \to H$, $(v, c) \mapsto v$. -/
noncomputable def projL : WithLp 2 (H × ℂ) →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ (WithLp.ofLp p).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun p ↦ by
      rw [one_mul]
      have hsq : ‖(WithLp.ofLp p).1‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (norm_nonneg _) hsq

variable {H}

/-- Evaluation formula for the isometric embedding `embedL`. -/
@[simp] lemma embedL_apply (v : H) : embedL H v = WithLp.toLp 2 (v, (0 : ℂ)) := rfl

/-- Evaluation formula for the orthogonal projection `projL`. -/
@[simp] lemma projL_apply (p : WithLp 2 (H × ℂ)) : projL H p = (WithLp.ofLp p).1 := rfl

/-- The projection `projL H` is a left inverse to `embedL H`. -/
lemma projL_comp_embedL : (projL H).comp (embedL H) = ContinuousLinearMap.id ℂ H := by
  ext v; rfl

/-- The embedding `embedL H` is isometric. -/
lemma norm_embedL_apply (v : H) : ‖embedL H v‖ = ‖v‖ := by
  have hsq : ‖embedL H v‖ ^ 2 = ‖v‖ ^ 2 := by
    change ‖WithLp.toLp 2 (v, (0 : ℂ))‖ ^ 2 = ‖v‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- The projection `projL H` is contractive. -/
lemma norm_projL_apply_le (p : WithLp 2 (H × ℂ)) : ‖projL H p‖ ≤ ‖p‖ := by
  have hsq : ‖projL H p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    change ‖(WithLp.ofLp p).1‖ ^ 2 ≤ ‖p‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (norm_nonneg _) hsq

/-- Applying `embedL H` coordinatewise preserves $\ell^2$-summability. -/
lemma memℓp_embedSeq (ξ : HilbertSeq H) : Memℓp (fun k ↦ embedL H (ξ k)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simpa [norm_embedL_apply] using (hasSum_norm_sq_hilbertSeq ξ).summable

/-- Applying `projL H` coordinatewise preserves $\ell^2$-summability. -/
lemma memℓp_projSeq (η : HilbertSeq (WithLp 2 (H × ℂ))) : Memℓp (fun k ↦ projL H (η k)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ by simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_projL_apply_le (η k)) 2)
    (hasSum_norm_sq_hilbertSeq η).summable

variable (H)

/-- Coordinatewise isometric embedding $\ell^2(\mathbb{N}, H) \hookrightarrow
\ell^2(\mathbb{N}, H \oplus_2 \mathbb{C})$. -/
noncomputable def embedSeq : HilbertSeq H →L[ℂ] HilbertSeq (WithLp 2 (H × ℂ)) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨fun k ↦ embedL H (ξ k), memℓp_embedSeq ξ⟩
      map_add' := fun _ _ ↦ by ext k; exact map_add (embedL H) _ _
      map_smul' := fun _ _ ↦ by ext k; exact map_smul (embedL H) _ _ }
    1 fun ξ ↦ by
      rw [one_mul]
      have h1 := hasSum_norm_sq_hilbertSeq
        (⟨fun k ↦ embedL H (ξ k), memℓp_embedSeq ξ⟩ : HilbertSeq (WithLp 2 (H × ℂ)))
      have h2 := hasSum_norm_sq_hilbertSeq ξ
      have hsq : ‖(⟨fun k ↦ embedL H (ξ k), memℓp_embedSeq ξ⟩ :
          HilbertSeq (WithLp 2 (H × ℂ)))‖ ^ 2 = ‖ξ‖ ^ 2 :=
        h1.unique (by simpa [norm_embedL_apply] using h2)
      exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (norm_nonneg _) hsq.le

/-- Coordinatewise projection $\ell^2(\mathbb{N}, H \oplus_2 \mathbb{C}) \to
\ell^2(\mathbb{N}, H)$. -/
noncomputable def projSeq : HilbertSeq (WithLp 2 (H × ℂ)) →L[ℂ] HilbertSeq H :=
  LinearMap.mkContinuous
    { toFun := fun η ↦ ⟨fun k ↦ projL H (η k), memℓp_projSeq η⟩
      map_add' := fun _ _ ↦ by ext k; exact map_add (projL H) _ _
      map_smul' := fun _ _ ↦ by ext k; exact map_smul (projL H) _ _ }
    1 fun η ↦ by
      rw [one_mul]
      have h1 := hasSum_norm_sq_hilbertSeq (⟨fun k ↦ projL H (η k), memℓp_projSeq η⟩ :
        HilbertSeq H)
      have h2 := hasSum_norm_sq_hilbertSeq η
      have hsq : ‖(⟨fun k ↦ projL H (η k), memℓp_projSeq η⟩ : HilbertSeq H)‖ ^ 2 ≤ ‖η‖ ^ 2 :=
        hasSum_le (fun k ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_projL_apply_le (η k)) 2) h1 h2
      exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (norm_nonneg _) hsq

variable {H}

/-- Coordinatewise evaluation formula for `embedSeq`. -/
@[simp] lemma embedSeq_apply (ξ : HilbertSeq H) (k : ℕ) :
    embedSeq H ξ k = embedL H (ξ k) := rfl

/-- Coordinatewise evaluation formula for `projSeq`. -/
@[simp] lemma projSeq_apply (η : HilbertSeq (WithLp 2 (H × ℂ))) (k : ℕ) :
    projSeq H η k = projL H (η k) := rfl

/-- The coordinatewise projection `projSeq H` is a left inverse to `embedSeq H`. -/
lemma projSeq_comp_embedSeq :
    (projSeq H).comp (embedSeq H) = ContinuousLinearMap.id ℂ (HilbertSeq H) := by
  ext ξ k; rfl

end EmbedBasic

section StepA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The adjoint of `embedL H` is `projL H`. -/
lemma adjoint_embedL : (embedL H).adjoint = projL H := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro p v
  change ⟪(WithLp.ofLp p).1, v⟫_ℂ = ⟪p, WithLp.toLp 2 (v, (0 : ℂ))⟫_ℂ
  rw [WithLp.prod_inner_apply]
  simp

/-- The adjoint of `projL H` is `embedL H`. -/
lemma adjoint_projL : (projL H).adjoint = embedL H := by
  rw [← adjoint_embedL, ContinuousLinearMap.adjoint_adjoint]

/-- Unital extension of a representation $\pi : A \to \mathcal{B}(H)$ to
$A^{+1} \to \mathcal{B}(H \oplus_2 \mathbb{C})$ via
$(c, a) \mapsto c \cdot 1 + E \pi(a) P$. -/
noncomputable def unitizeRep {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    Unitization ℂ A →⋆ₐ[ℂ] (WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) where
  toFun x := x.fst • (1 : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) +
    (embedL H).comp ((π x.snd).comp (projL H))
  map_one' := by
    simp only [Unitization.fst_one, one_smul, Unitization.snd_one, map_zero,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero]
  map_mul' x y := by
    ext p
    refine (WithLp.equiv 2 (H × ℂ)).injective (Prod.ext ?_ ?_)
    · change (x.fst * y.fst) • (WithLp.ofLp p).1 +
          (π (x.fst • y.snd + y.fst • x.snd + x.snd * y.snd)) (WithLp.ofLp p).1 =
        x.fst • (y.fst • (WithLp.ofLp p).1 + π y.snd (WithLp.ofLp p).1) +
          π x.snd (y.fst • (WithLp.ofLp p).1 + π y.snd (WithLp.ofLp p).1)
      simp only [map_add, map_smul, map_mul, add_apply, smul_apply]
      rw [smul_add, mul_smul]
      change (x.fst • y.fst • (WithLp.ofLp p).1) +
          (x.fst • π y.snd (WithLp.ofLp p).1 + y.fst • π x.snd (WithLp.ofLp p).1 +
            π x.snd (π y.snd (WithLp.ofLp p).1)) =
        x.fst • y.fst • (WithLp.ofLp p).1 + x.fst • π y.snd (WithLp.ofLp p).1 +
          (y.fst • π x.snd (WithLp.ofLp p).1 + π x.snd (π y.snd (WithLp.ofLp p).1))
      abel
    · change (x.fst * y.fst) * (WithLp.ofLp p).2 + 0 =
        x.fst * (y.fst * (WithLp.ofLp p).2 + 0) + 0
      ring
  map_zero' := by simp
  map_add' x y := by
    simp only [Unitization.fst_add, Unitization.snd_add, add_smul, map_add,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    abel
  commutes' c := by
    change (algebraMap ℂ (Unitization ℂ A) c).fst •
        (1 : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) +
      (embedL H).comp ((π (algebraMap ℂ (Unitization ℂ A) c).snd).comp (projL H)) =
      algebraMap ℂ (WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) c
    rw [Unitization.algebraMap_eq_inl, Algebra.algebraMap_eq_smul_one]
    simp
  map_star' x := by
    simp only [Unitization.fst_star, Unitization.snd_star, map_star, star_add, star_smul, star_one]
    congr 1
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      adjoint_embedL, adjoint_projL, ContinuousLinearMap.comp_assoc]

/-- Explicit formula for `toNonUnitalRep (unitizeRep π)`. -/
lemma unitizeRep_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (x : Unitization ℂ A) :
    toNonUnitalRep (unitizeRep π) x =
      x.fst • (1 : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) +
        (embedL H).comp ((π x.snd).comp (projL H)) := rfl

/-- Action of `unitizeRep π` on elements in the range of `Unitization.inr`. -/
lemma unitizeRep_inr {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) :
    toNonUnitalRep (unitizeRep π) (Unitization.inr a) =
      (embedL H).comp ((π a).comp (projL H)) := by
  rw [unitizeRep_apply]
  simp

/-- The unitized representation `unitizeRep π` is faithful whenever `π` is faithful. -/
lemma injective_toNonUnitalRep_unitizeRep {A : Type*} [NonUnitalCStarAlgebra A]
    {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) :
    Function.Injective (toNonUnitalRep (unitizeRep π)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [unitizeRep_apply] at hx
  have hfst : x.fst = 0 := by
    have h0 := congrArg (fun T : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ) ↦
      (WithLp.ofLp (T (WithLp.toLp 2 ((0 : H), (1 : ℂ))))).2) hx
    change x.fst * 1 + 0 = 0 at h0
    simpa using h0
  have hsnd : x.snd = 0 := by
    apply hπ
    rw [map_zero]
    ext v
    have h0 := congrArg (fun T : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ) ↦
      (WithLp.ofLp (T (WithLp.toLp 2 (v, (0 : ℂ))))).1) hx
    change x.fst • v + π x.snd v = 0 at h0
    rw [hfst, zero_smul, zero_add] at h0
    exact h0
  ext
  · exact hfst
  · exact hsnd

/-- The adjoint of `embedSeq H` is `projSeq H`. -/
lemma adjoint_embedSeq : (embedSeq H).adjoint = projSeq H := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro η ξ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  change ⟪projL H (η k), ξ k⟫_ℂ = ⟪η k, embedL H (ξ k)⟫_ℂ
  rw [← adjoint_embedL, ContinuousLinearMap.adjoint_inner_left]

/-- The adjoint of `projSeq H` is `embedSeq H`. -/
lemma adjoint_projSeq : (projSeq H).adjoint = embedSeq H := by
  rw [← adjoint_embedSeq, ContinuousLinearMap.adjoint_adjoint]

variable (H) in
/-- Corner conjugation $T \mapsto E_{\mathrm{seq}} T P_{\mathrm{seq}}$ from
$\mathcal{B}(\ell^2(\mathbb{N}, H))$ into
$\mathcal{B}(\ell^2(\mathbb{N}, H \oplus_2 \mathbb{C}))$. -/
noncomputable def conjEmbed :
    (HilbertSeq H →L[ℂ] HilbertSeq H) →⋆ₙₐ[ℂ]
      (HilbertSeq (WithLp 2 (H × ℂ)) →L[ℂ] HilbertSeq (WithLp 2 (H × ℂ))) where
  toFun T := (embedSeq H).comp (T.comp (projSeq H))
  map_zero' := by simp
  map_add' S T := by
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  map_smul' c T := by
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]; rfl
  map_mul' S T := by
    change (embedSeq H).comp ((S.comp T).comp (projSeq H)) =
      ((embedSeq H).comp (S.comp (projSeq H))).comp ((embedSeq H).comp (T.comp (projSeq H)))
    simp only [ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc (projSeq H) (embedSeq H), projSeq_comp_embedSeq,
      ContinuousLinearMap.id_comp]
  map_star' T := by
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      adjoint_embedSeq, adjoint_projSeq, ContinuousLinearMap.comp_assoc]

/-- Evaluation formula for the corner conjugation `conjEmbed`. -/
lemma conjEmbed_apply (T : HilbertSeq H →L[ℂ] HilbertSeq H) :
    conjEmbed H T = (embedSeq H).comp (T.comp (projSeq H)) := rfl

/-- Single matrix unit $V_i \pi(a) V_j^*$ belongs to `compactSubalgebra π`. -/
lemma coordIncl_comp_rep_comp_coordEval_mem_compactSubalgebra {A : Type*}
    [NonUnitalCStarAlgebra A] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (i j : ℕ) (a : A) :
    (coordIncl H i).comp ((π a).comp (coordEval H j)) ∈ compactSubalgebra π := by
  let N := max i j
  let hi : i < N + 1 := Nat.lt_succ_of_le (le_max_left i j)
  let hj : j < N + 1 := Nat.lt_succ_of_le (le_max_right i j)
  let M : NonUnitalMatrix (N + 1) A :=
    nonUnitalMatrixMk (N + 1) A
      (CStarMatrix.ofMatrix (Matrix.of fun r s : Fin (N + 1) ↦
        if r.val = i ∧ s.val = j then (Unitization.inr a : Unitization ℂ A) else 0))
      (fun r s ↦ by
        change unitizationFstHom A
          (if r.val = i ∧ s.val = j then (Unitization.inr a : Unitization ℂ A) else 0) = 0
        split_ifs <;> simp)
  have heq : compactEmbed π (N + 1) M =
      (coordIncl H i).comp ((π a).comp (coordEval H j)) := by
    change ∑ r : Fin (N + 1), ∑ s : Fin (N + 1),
        (coordIncl H r.val).comp
          ((π (if r.val = i ∧ s.val = j then (Unitization.inr a : Unitization ℂ A) else 0).snd).comp
            (coordEval H s.val)) = _
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin (N + 1))]
    · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin (N + 1))]
      · simp
      · intro s _ hs
        have hs' : s.val ≠ j := fun h ↦ hs (Fin.ext h)
        simp [hs']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr
      have hr' : r.val ≠ i := fun h ↦ hr (Fin.ext h)
      simp [hr']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← heq]
  exact (compactStage π N M).property

/-- Corner conjugation `conjEmbed H` maps `compactSubalgebra π` into the compact subalgebra
of `unitizeRep π`. -/
lemma conjEmbed_mem_compactSubalgebra {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {T : HilbertSeq H →L[ℂ] HilbertSeq H}
    (hT : T ∈ compactSubalgebra π) :
    conjEmbed H T ∈ compactSubalgebra (toNonUnitalRep (unitizeRep π)) := by
  let uπ := toNonUnitalRep (unitizeRep π)
  let pre : NonUnitalStarSubalgebra ℂ (HilbertSeq H →L[ℂ] HilbertSeq H) :=
    (compactSubalgebra uπ).comap (conjEmbed H)
  have hpre_closed : IsClosed (pre : Set (HilbertSeq H →L[ℂ] HilbertSeq H)) :=
    (isClosed_compactSubalgebra uπ).preimage (map_continuous (conjEmbed H))
  have hle : compactSubalgebra π ≤ pre := by
    refine NonUnitalStarSubalgebra.topologicalClosure_minimal _ ?_ hpre_closed
    refine iSup_le fun n ↦ ?_
    rintro _ ⟨M, rfl⟩
    change conjEmbed H (compactEmbed π (n + 1) M) ∈ compactSubalgebra uπ
    change conjEmbed H (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      (coordIncl H i.val).comp
        ((π (nonUnitalMatrixVal (n + 1) A M i j).snd).comp (coordEval H j.val))) ∈ _
    rw [map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_sum]
    refine sum_mem fun j _ ↦ ?_
    have hterm : conjEmbed H ((coordIncl H i.val).comp
          ((π (nonUnitalMatrixVal (n + 1) A M i j).snd).comp (coordEval H j.val))) =
        (coordIncl (WithLp 2 (H × ℂ)) i.val).comp
          ((uπ (Unitization.inr (nonUnitalMatrixVal (n + 1) A M i j).snd)).comp
            (coordEval (WithLp 2 (H × ℂ)) j.val)) := by
      ext η k
      change embedL H ((coordIncl H i.val
          (π (nonUnitalMatrixVal (n + 1) A M i j).snd (projL H (η j.val)))) k) =
        (coordIncl (WithLp 2 (H × ℂ)) i.val
          (uπ (Unitization.inr (nonUnitalMatrixVal (n + 1) A M i j).snd) (η j.val))) k
      rw [unitizeRep_inr]
      simp only [coordIncl_apply, ContinuousLinearMap.comp_apply, lp.single_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [hterm]
    exact coordIncl_comp_rep_comp_coordEval_mem_compactSubalgebra uπ i.val j.val _
  exact hle hT

omit [CompleteSpace H] in
private lemma embedSeq_comp_hilbertShift :
    (embedSeq H).comp (hilbertShift H) =
      (hilbertShift (WithLp 2 (H × ℂ))).comp (embedSeq H) := by
  ext ξ k
  cases k with
  | zero =>
      change embedL H (0 : H) = 0
      exact map_zero (embedL H)
  | succ n => rfl

private lemma embedSeq_comp_star_hilbertShift :
    (embedSeq H).comp (star (hilbertShift H)) =
      (star (hilbertShift (WithLp 2 (H × ℂ)))).comp (embedSeq H) := by
  ext ξ k
  change embedL H (star (hilbertShift H) ξ k) =
    star (hilbertShift (WithLp 2 (H × ℂ))) (embedSeq H ξ) k
  rw [star_hilbertShift_apply, star_hilbertShift_apply]
  rfl

private lemma embedSeq_comp_shiftPow (k : ℤ) :
    (embedSeq H).comp (shiftPow H k) =
      (shiftPow (WithLp 2 (H × ℂ)) k).comp (embedSeq H) := by
  have hpow : ∀ (A : HilbertSeq H →L[ℂ] HilbertSeq H)
      (B : HilbertSeq (WithLp 2 (H × ℂ)) →L[ℂ] HilbertSeq (WithLp 2 (H × ℂ))),
      (embedSeq H).comp A = B.comp (embedSeq H) →
      ∀ n : ℕ, (embedSeq H).comp (A ^ n) = (B ^ n).comp (embedSeq H) := fun A B h n ↦ by
    induction n with
    | zero => rfl
    | succ m ih =>
        rw [pow_succ, pow_succ]
        change (embedSeq H).comp ((A ^ m).comp A) = ((B ^ m).comp B).comp (embedSeq H)
        rw [← ContinuousLinearMap.comp_assoc, ih, ContinuousLinearMap.comp_assoc, h,
          ContinuousLinearMap.comp_assoc]
  cases k with
  | ofNat n =>
      exact hpow (hilbertShift H) (hilbertShift (WithLp 2 (H × ℂ)))
        embedSeq_comp_hilbertShift n
  | negSucc n =>
      exact hpow (star (hilbertShift H)) (star (hilbertShift (WithLp 2 (H × ℂ))))
        embedSeq_comp_star_hilbertShift (n + 1)

/-- Approximating sequence of Laurent loops converging to any `f : LoopCStar A`. -/
lemma exists_laurentSeq_tendsto_loop {A : Type*} [NonUnitalCStarAlgebra A] (f : LoopCStar A) :
    ∃ (N : ℕ → ℕ) (c : ℕ → ℤ → A),
      Tendsto (fun n ↦ laurentLoop (N n) (c n)) atTop (𝓝 f) := by
  have h := fun n : ℕ ↦
    exists_laurentLoop_norm_sub_lt f (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n ↦ (h n).choose, fun n ↦ (h n).choose_spec.choose, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  refine ⟨K, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  have h1 := (h n).choose_spec.choose_spec
  have h2 : 1 / ((n : ℝ) + 1) < ε := by
    have hK' : 1 / ε < (n : ℝ) + 1 :=
      lt_of_lt_of_le hK (by have : (K : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith)
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hε).mp hK'])
  exact lt_trans h1 h2

/-- `conjEmbed H` intertwines `toeplitzOp π` with `toeplitzOp` of the unitized representation. -/
lemma conjEmbed_toeplitzOp {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (f : LoopCStar A) :
    conjEmbed H (toeplitzOp π f) =
      toeplitzOp (toNonUnitalRep (unitizeRep π))
        (LoopCStar.map (Unitization.inrNonUnitalStarAlgHom ℂ A) f) := by
  let uπ := toNonUnitalRep (unitizeRep π)
  obtain ⟨N, c, hc⟩ := exists_laurentSeq_tendsto_loop f
  have hmap : ∀ n,
      LoopCStar.map (Unitization.inrNonUnitalStarAlgHom ℂ A) (laurentLoop (N n) (c n)) =
        laurentLoop (N n) (fun k ↦ Unitization.inr (c n k)) := fun n ↦
    LoopCStar.ext fun t ↦ by
      simp only [LoopCStar.map_apply, laurentLoop_apply, map_sum, map_smul]
      rfl
  have h1 : Tendsto (fun n ↦ conjEmbed H (laurentToeplitz π (N n) (c n))) atTop
      (𝓝 (conjEmbed H (toeplitzOp π f))) :=
    ((map_continuous (conjEmbed H)).tendsto _).comp
      (tendsto_laurentToeplitz_toeplitzOp π f N c hc)
  have h2 : Tendsto (fun n ↦ laurentToeplitz uπ (N n) (fun k ↦ Unitization.inr (c n k))) atTop
      (𝓝 (toeplitzOp uπ (LoopCStar.map (Unitization.inrNonUnitalStarAlgHom ℂ A) f))) :=
    tendsto_laurentToeplitz_toeplitzOp uπ _ N (fun n k ↦ Unitization.inr (c n k)) (by
      simp_rw [← hmap]
      exact ((map_continuous
        (LoopCStar.map (Unitization.inrNonUnitalStarAlgHom ℂ A))).tendsto f).comp hc)
  have heq : ∀ n, conjEmbed H (laurentToeplitz π (N n) (c n)) =
      laurentToeplitz uπ (N n) (fun k ↦ Unitization.inr (c n k)) := fun n ↦ by
    change conjEmbed H (∑ k ∈ Finset.Icc (-(N n : ℤ)) (N n),
        shiftPow H k * diagRp π (c n k)) =
      ∑ k ∈ Finset.Icc (-(N n : ℤ)) (N n),
        shiftPow (WithLp 2 (H × ℂ)) k * diagRp uπ (Unitization.inr (c n k))
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (embedSeq H).comp
        (((shiftPow H k).comp (diagRp π (c n k))).comp (projSeq H)) =
      (shiftPow (WithLp 2 (H × ℂ)) k).comp (diagRp uπ (Unitization.inr (c n k)))
    rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
      embedSeq_comp_shiftPow k, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
    congr 1
    ext η m
    change embedL H (π (c n k) (projL H (η m))) = uπ (Unitization.inr (c n k)) (η m)
    rw [unitizeRep_inr]
    rfl
  simp_rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Inclusion $\mathcal{K}_\pi(A) \hookrightarrow \mathcal{K}_{\tilde\pi}(A^{+1})$ via
`conjEmbed`. -/
noncomputable def unitizeCompactIncl {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    CompactStabAlg π →⋆ₙₐ[ℂ] CompactStabAlg (toNonUnitalRep (unitizeRep π)) where
  toFun k := compactMk (toNonUnitalRep (unitizeRep π)) (conjEmbed H (compactVal π k))
    (conjEmbed_mem_compactSubalgebra π k.property)
  map_zero' := compactVal_injective _ (by rw [compactVal_mk, map_zero, map_zero, map_zero])
  map_add' _ _ := compactVal_injective _ (by
    rw [compactVal_mk, map_add, map_add, map_add, compactVal_mk, compactVal_mk])
  map_smul' _ _ := compactVal_injective _ (by
    rw [compactVal_mk, map_smul, map_smul, map_smul, compactVal_mk]; rfl)
  map_mul' _ _ := compactVal_injective _ (by
    rw [compactVal_mk, map_mul, map_mul, map_mul, compactVal_mk, compactVal_mk])
  map_star' _ := compactVal_injective _ (by
    rw [compactVal_mk, map_star, map_star, map_star, compactVal_mk])

/-- Inclusion $\mathcal{T}_0(\pi) \hookrightarrow \mathcal{T}(\tilde\pi)$. -/
noncomputable def unitizeToeplitzIncl {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    TrivialToeplitzZero π →⋆ₙₐ[ℂ] TrivialToeplitz (unitizeRep π) where
  toFun x := TrivialToeplitz.mk (unitizeRep π) (conjEmbed H (TrivialToeplitzZero.op π x))
    (UnitalLoop.ofLoopCStar (Unitization ℂ A)
      (LoopCStar.ofSuspension (Unitization ℂ A)
        (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A) (TrivialToeplitzZero.sym π x))))
    (by
      have hloop : UnitalLoop.toLoopCStar (Unitization ℂ A)
            (UnitalLoop.ofLoopCStar (Unitization ℂ A)
              (LoopCStar.ofSuspension (Unitization ℂ A)
                (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)
                  (TrivialToeplitzZero.sym π x)))) =
          LoopCStar.map (Unitization.inrNonUnitalStarAlgHom ℂ A)
            (LoopCStar.ofSuspension A (TrivialToeplitzZero.sym π x)) :=
        LoopCStar.ext fun _ ↦ rfl
      rw [hloop, ← conjEmbed_toeplitzOp π, ← map_sub]
      exact conjEmbed_mem_compactSubalgebra π x.property)
  map_zero' := TrivialToeplitz.ext (unitizeRep π) (map_zero _) (by simp)
  map_add' _ _ := TrivialToeplitz.ext (unitizeRep π) (map_add _ _ _) (by simp)
  map_smul' _ _ := TrivialToeplitz.ext (unitizeRep π) (map_smul _ _ _) (by simp)
  map_mul' _ _ := TrivialToeplitz.ext (unitizeRep π) (map_mul _ _ _) (by simp)
  map_star' x := TrivialToeplitz.ext (unitizeRep π) (map_star _ _) (by
    rw [TrivialToeplitz.sym_mk, TrivialToeplitz.sym_star, TrivialToeplitz.sym_mk,
      TrivialToeplitzZero.sym_star, map_star, map_star, map_star])

/-- Compatibility of `unitizeCompactIncl π` with the top-left embeddings `compactTopLeft`. -/
lemma unitizeCompactIncl_comp_topLeft {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    (unitizeCompactIncl π).comp (compactTopLeft π) =
      (compactTopLeft (toNonUnitalRep (unitizeRep π))).comp
        (Unitization.inrNonUnitalStarAlgHom ℂ A) := by
  refine NonUnitalStarAlgHom.ext fun a ↦ compactVal_injective _ ?_
  change conjEmbed H (compactVal π (compactTopLeft π a)) =
    compactVal (toNonUnitalRep (unitizeRep π))
      (compactTopLeft (toNonUnitalRep (unitizeRep π)) (Unitization.inr a))
  rw [compactVal_compactTopLeft, compactVal_compactTopLeft]
  ext η k
  change embedL H ((coordIncl H 0 (π a (projL H (η 0)))) k) =
    (coordIncl (WithLp 2 (H × ℂ)) 0
      (toNonUnitalRep (unitizeRep π) (Unitization.inr a) (η 0))) k
  rw [unitizeRep_inr]
  simp only [coordIncl_apply, ContinuousLinearMap.comp_apply, lp.single_apply, Pi.single_apply]
  split_ifs <;> simp

/-- **Index formula for `TrivialToeplitzZero`**: for any faithful representation
$\pi : A \to \mathcal{B}(H)$, the index map of $0 \to \mathcal{K}_\pi(A) \to
\mathcal{T}_0(\pi) \to SA \to 0$ sends `bottIso A g` to `-NK0.map (compactTopLeft π) g`. -/
theorem indexHom_trivialToeplitzZero_bottEquiv {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (g : NK0 A) :
    indexHom (TrivialToeplitzZero.incl_injective π)
        (TrivialToeplitzZero.symHom_surjective π) (TrivialToeplitzZero.exact π)
        (bottIso A g) =
      -NK0.map (compactTopLeft π) g := by
  let uπ := toNonUnitalRep (unitizeRep π)
  have huπ : Function.Injective uπ := injective_toNonUnitalRep_unitizeRep hπ
  let fB : Suspension A →⋆ₙₐ[ℂ] UnitalLoop (Unitization ℂ A) :=
    (UnitalLoop.ofLoopCStar (Unitization ℂ A)).comp
      ((LoopCStar.ofSuspension (Unitization ℂ A)).comp
        (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A)))
  have hcomm₁ : (unitizeToeplitzIncl π).comp (TrivialToeplitzZero.incl π) =
      (TrivialToeplitz.incl (unitizeRep π)).comp (unitizeCompactIncl π) :=
    NonUnitalStarAlgHom.ext fun _ ↦ TrivialToeplitz.ext (unitizeRep π) rfl (by
      change UnitalLoop.ofLoopCStar (Unitization ℂ A)
        (LoopCStar.ofSuspension (Unitization ℂ A)
          (Suspension.map (Unitization.inrNonUnitalStarAlgHom ℂ A) 0)) = 0
      simp)
  have hcomm₂ : fB.comp (TrivialToeplitzZero.symHom π) =
      (TrivialToeplitz.symHom (unitizeRep π)).toNonUnitalStarAlgHom.comp
        (unitizeToeplitzIncl π) :=
    NonUnitalStarAlgHom.ext fun _ ↦ rfl
  have hnat := DFunLike.congr_fun
    (indexHom_natural
      (TrivialToeplitzZero.incl_injective π) (TrivialToeplitzZero.symHom_surjective π)
      (TrivialToeplitzZero.exact π)
      (TrivialToeplitz.incl_injective (unitizeRep π))
      (TrivialToeplitz.symHom_surjective (unitizeRep π))
      (TrivialToeplitz.exact (unitizeRep π)) hcomm₁ hcomm₂)
    (bottIso A g)
  have hfB_bott : NK1.map fB (bottIso A g) =
      (NK1.unitalEquiv (UnitalLoop (Unitization ℂ A))).symm
        (unitalBottLoop (Unitization ℂ A) g.val) := by
    dsimp only [fB]
    rw [NK1.map_comp, NK1.map_comp, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      map_inr_bottEquiv, map_ofSuspension_unitalBottEquiv,
      ← AddMonoidHom.comp_apply, ← NK1.map_comp, UnitalLoop.ofLoopCStar_comp_toLoopCStar,
      NK1.map_id, AddMonoidHom.id_apply]
  have hval : NK0.map (unitizeCompactIncl π)
      (indexHom (TrivialToeplitzZero.incl_injective π)
        (TrivialToeplitzZero.symHom_surjective π) (TrivialToeplitzZero.exact π)
        (bottIso A g)) =
      NK0.map (unitizeCompactIncl π) (-NK0.map (compactTopLeft π) g) := by
    calc NK0.map (unitizeCompactIncl π) _
        = indexHom (TrivialToeplitz.incl_injective (unitizeRep π))
            (TrivialToeplitz.symHom_surjective (unitizeRep π))
            (TrivialToeplitz.exact (unitizeRep π)) (NK1.map fB (bottIso A g)) := hnat
      _ = -NK0.map (compactTopLeft uπ) ((NK0.unitalEquiv (Unitization ℂ A)).symm g.val) := by
          rw [hfB_bott]
          exact indexHom_trivialToeplitz_unitalBottLoop (unitizeRep π) g.val
      _ = -NK0.map (compactTopLeft uπ) (NK0.map (Unitization.inrNonUnitalStarAlgHom ℂ A) g) := by
          rw [nk0_map_inr_eq_unitalEquiv_symm]
      _ = -NK0.map (unitizeCompactIncl π) (NK0.map (compactTopLeft π) g) := by
          rw [← AddMonoidHom.comp_apply, ← NK0.map_comp, ← unitizeCompactIncl_comp_topLeft π,
            NK0.map_comp, AddMonoidHom.comp_apply]
      _ = NK0.map (unitizeCompactIncl π) (-NK0.map (compactTopLeft π) g) := (map_neg _ _).symm
  have hinj_inc : Function.Injective (NK0.map (unitizeCompactIncl π)) := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := (nk0_compactTopLeft_bijective hπ).2 x
    obtain ⟨b, rfl⟩ := (nk0_compactTopLeft_bijective hπ).2 y
    rw [← AddMonoidHom.comp_apply, ← NK0.map_comp, ← AddMonoidHom.comp_apply, ← NK0.map_comp,
      unitizeCompactIncl_comp_topLeft π, NK0.map_comp, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply] at hxy
    have hab := (nk0_compactTopLeft_bijective huπ).1 hxy
    rw [nk0_map_inr_eq_unitalEquiv_symm, nk0_map_inr_eq_unitalEquiv_symm] at hab
    have h1 := (NK0.unitalEquiv (Unitization ℂ A)).symm.injective hab
    exact congrArg (NK0.map (compactTopLeft π)) (Subtype.ext h1)
  exact hinj_inc hval

/-- **Step A**: `indexHom` of `TrivialToeplitzZero π` is bijective for every faithful $\pi$. -/
theorem indexHom_trivialToeplitzZero_bijective {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) :
    Function.Bijective
      (indexHom (TrivialToeplitzZero.incl_injective π)
        (TrivialToeplitzZero.symHom_surjective π) (TrivialToeplitzZero.exact π)) := by
  have hcomp :
      (indexHom (TrivialToeplitzZero.incl_injective π)
          (TrivialToeplitzZero.symHom_surjective π) (TrivialToeplitzZero.exact π)) ∘
        (bottIso A) =
      (fun x ↦ -x) ∘ (NK0.map (compactTopLeft π)) :=
    funext fun g ↦ indexHom_trivialToeplitzZero_bottEquiv hπ g
  have hbij_rhs : Function.Bijective ((fun x : NK0 (CompactStabAlg π) ↦ -x) ∘
      (NK0.map (compactTopLeft π))) :=
    (Equiv.neg _).bijective.comp (nk0_compactTopLeft_bijective hπ)
  rw [← hcomp] at hbij_rhs
  exact ⟨fun x y hxy ↦ by
      have hx := (bottIso A).apply_symm_apply x
      have hy := (bottIso A).apply_symm_apply y
      rw [← hx, ← hy] at hxy ⊢
      exact congrArg (bottIso A) (hbij_rhs.1 hxy),
    fun z ↦ by
      obtain ⟨g, hg⟩ := hbij_rhs.2 z
      exact ⟨bottIso A g, hg⟩⟩

end StepA

end CStarAlgebra

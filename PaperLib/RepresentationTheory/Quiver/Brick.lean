module

public import PaperLib.RepresentationTheory.Quiver.Quotient
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Schur Bricks (Schur Representations) and King $\theta$-Stability Schur's Lemma

This module formalizes **bricks** (or **Schur representations**) in `TauCeti.QuiverRep k Q` over a
field `k`—nonzero representations whose endomorphism ring `End M` is a division ring—together with
their division-ring endomorphism structure, simplicity and indecomposability bridges, the
one-dimensional endomorphism characterization over algebraically closed fields, rank-nullity
additivity of `TauCeti.kingPairing`, Schur's lemma for morphisms between pointwise
finite-dimensional King `θ`-stable representations, and authentic `[Nontrivial]` witnesses
over `ℚ`.

## Main declarations

* `TauCeti.QuiverRep.IsBrick`, `TauCeti.QuiverRep.isBrick_def`, `TauCeti.QuiverRep.isBrick_iff`,
  `TauCeti.QuiverRep.IsBrick.not_isZero`, `TauCeti.QuiverRep.IsBrick.id_ne_zero`,
  `TauCeti.QuiverRep.IsBrick.isIso_of_ne_zero`, `TauCeti.QuiverRep.IsBrick.isIso_iff_ne_zero`,
  `TauCeti.QuiverRep.IsBrick.of_iso`, `TauCeti.QuiverRep.isBrick_congr`,
  `TauCeti.QuiverRep.IsBrick.divisionRingEnd`: brick predicate, morphism-level characterization,
  isomorphism invariance, and division-ring structure on `End M`.
* `TauCeti.QuiverRep.IsBrick.of_simple`, `TauCeti.QuiverRep.IsBrick.indecomposable`,
  `TauCeti.QuiverRep.IsBrick.of_finrank_end_eq_one`,
  `TauCeti.QuiverRep.IsBrick.finrank_end_eq_one`,
  `TauCeti.QuiverRep.isBrick_iff_finrank_end_eq_one`: Schur's lemma from simplicity,
  indecomposability of bricks, and the `finrank k (End M) = 1` characterization over algebraically
  closed fields.
* `TauCeti.kingPairing_top_eq_kerSubrep_add_imSubrep`,
  `TauCeti.IsKingStable.isIso_of_ne_zero`, `TauCeti.IsKingStable.isBrick`: rank-nullity additivity
  of `kingPairing` and Schur's lemma for King `θ`-stable quiver representations.
* `TauCeti.QuiverRep.isBrick_kroneckerOneOneRep_rat`,
  `TauCeti.QuiverRep.not_isBrick_biprod_kroneckerOneOneRep_rat`: positive and negative
  `[Nontrivial]` witnesses over `ℚ` on `Quiver.Kronecker (Fin 2)`.

## References

* Alessio Cipriani, Martina Lanini, *Wall And Chamber Structure For A Special Biserial Algebra
  Coming From Perverse Sheaves on $\mathbb{P}^n$*, arXiv:2308.00991 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace TauCeti
open CategoryTheory CategoryTheory.Limits

/-! ### 1. Schur Bricks, Division-Ring Endomorphisms, and Endomorphism Dimension -/

namespace QuiverRep
section GeneralBricks
universe u v w t
variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

/-- A representation `M` is a **brick** (or **Schur representation**) if `M` is nonzero and every
nonzero endomorphism in `End M` is a unit. -/
def IsBrick (M : QuiverRep.{u, v, w, t} k Q) : Prop :=
  ¬ IsZero M ∧ ∀ f : End M, f ≠ 0 → IsUnit f

/-- Unfolding equation for `TauCeti.QuiverRep.IsBrick`. -/
theorem isBrick_def (M : QuiverRep.{u, v, w, t} k Q) :
    IsBrick M = (¬ IsZero M ∧ ∀ f : End M, f ≠ 0 → IsUnit f) := (rfl)

/-- Morphism-level characterization of `IsBrick`: `M` is nonzero and every nonzero `f : M ⟶ M` is
an isomorphism. -/
@[simp, grind =] theorem isBrick_iff {M : QuiverRep.{u, v, w, t} k Q} :
    IsBrick M ↔ ¬ IsZero M ∧ ∀ f : M ⟶ M, f ≠ 0 → IsIso f :=
  and_congr_right fun _ ↦
    ⟨fun h f hf ↦ (CategoryTheory.isUnit_iff_isIso (End.of f)).mp
        (h (End.of f) fun h0 ↦ hf (congrArg End.asHom h0)),
      fun h f hf ↦ (CategoryTheory.isUnit_iff_isIso f).mpr (h f.asHom fun h0 ↦ hf (End.ext h0))⟩

/-- Every brick is nonzero (`¬ IsZero M`). -/
theorem IsBrick.not_isZero {M : QuiverRep.{u, v, w, t} k Q} (h : IsBrick M) : ¬ IsZero M := h.1

/-- The identity endomorphism `𝟙 M` of a brick `M` is nonzero. -/
theorem IsBrick.id_ne_zero {M : QuiverRep.{u, v, w, t} k Q} (h : IsBrick M) :
    (𝟙 M : M ⟶ M) ≠ 0 := fun hid ↦ h.1 ((IsZero.iff_id_eq_zero M).mpr hid)

/-- Every nonzero endomorphism `f : M ⟶ M` of a brick `M` is an isomorphism. -/
theorem IsBrick.isIso_of_ne_zero {M : QuiverRep.{u, v, w, t} k Q} (h : IsBrick M)
    {f : M ⟶ M} (hf : f ≠ 0) : IsIso f := (isBrick_iff.mp h).2 f hf

/-- On a brick `M`, an endomorphism `f : M ⟶ M` is an isomorphism if and only if `f ≠ 0`. -/
theorem IsBrick.isIso_iff_ne_zero {M : QuiverRep.{u, v, w, t} k Q} (h : IsBrick M)
    (f : M ⟶ M) : IsIso f ↔ f ≠ 0 := by
  refine ⟨fun _ h0 ↦ h.id_ne_zero ?_, fun hf ↦ h.isIso_of_ne_zero hf⟩
  have hzero : f ≫ inv f = 0 := by rw [← Limits.zero_comp (f := inv f), ← h0]
  exact (IsIso.hom_inv_id f).symm.trans hzero

/-- Being a brick is preserved along isomorphisms of quiver representations. -/
theorem IsBrick.of_iso {M N : QuiverRep.{u, v, w, t} k Q} (hM : IsBrick M) (e : M ≅ N) :
    IsBrick N := by
  rw [isBrick_iff] at hM ⊢; refine ⟨fun hN ↦ hM.1 (hN.of_iso e), fun g hg ↦ ?_⟩
  have hconj : e.hom ≫ g ≫ e.inv ≠ 0 := fun h0 ↦ hg <| by
    calc g = e.inv ≫ (e.hom ≫ g ≫ e.inv) ≫ e.hom := by simp
      _ = 0 := by rw [h0, zero_comp, comp_zero]
  have : IsIso (e.hom ≫ g ≫ e.inv) := hM.2 _ hconj
  have hg' : g = e.inv ≫ (e.hom ≫ g ≫ e.inv) ≫ e.hom := by simp
  rw [hg']; infer_instance

/-- Isomorphism invariance of `TauCeti.QuiverRep.IsBrick` along `e : M ≅ N`. -/
theorem isBrick_congr {M N : QuiverRep.{u, v, w, t} k Q} (e : M ≅ N) :
    IsBrick M ↔ IsBrick N := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- The endomorphism ring `End M` of a brick `M` is a division ring. -/
@[instance_reducible] noncomputable def IsBrick.divisionRingEnd
    {M : QuiverRep.{u, v, w, t} k Q} (h : IsBrick M) : DivisionRing (End M) := by
  classical
  have : Nontrivial (End M) := ⟨⟨1, 0, fun h10 ↦ h.id_ne_zero (congrArg End.asHom h10)⟩⟩
  exact DivisionRing.ofIsUnitOrEqZero fun f ↦ or_iff_not_imp_right.mpr fun hf ↦ h.2 f hf

/-- Every simple quiver representation is a brick (by Schur's lemma). -/
theorem IsBrick.of_simple (M : QuiverRep.{u, v, w, t} k Q) [Simple M] : IsBrick M :=
  isBrick_iff.mpr ⟨Simple.not_isZero M, fun _ hf ↦ isIso_of_hom_simple hf⟩

/-- Every brick is indecomposable. -/
theorem IsBrick.indecomposable {M : QuiverRep.{u, v, w, t} k Q} (h : IsBrick M) :
    Indecomposable M := by
  classical
  exact indecomposable_of_idempotent_eq_zero_or_id h.not_isZero fun e he ↦
    if he0 : e = 0 then Or.inl he0 else
      have : IsIso e := h.isIso_of_ne_zero he0
      Or.inr ((cancel_epi e).mp (he.trans (Category.comp_id e).symm))

/-- Any representation whose endomorphism algebra is one-dimensional over `k` is a brick. -/
theorem IsBrick.of_finrank_end_eq_one {M : QuiverRep.{u, v, w, t} k Q}
    (h : Module.finrank k (End M) = 1) : IsBrick M := by
  have hhom : Module.finrank k (M ⟶ M) = 1 :=
    (End.linearEquiv (R := k) (X := M)).symm.finrank_eq.trans h
  have hid : (𝟙 M : M ⟶ M) ≠ 0 := id_ne_zero_of_finrank_end_eq_one (k := k) hhom
  rw [isBrick_iff]; refine ⟨not_isZero_of_finrank_end_eq_one (k := k) hhom, fun f hf ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' (𝟙 M) hid).mp hhom f
  have hc : c ≠ 0 := fun hc0 ↦ hf (by rw [hc0, zero_smul])
  exact ⟨⟨c⁻¹ • 𝟙 M,
    by rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, mul_inv_cancel₀ hc,
      one_smul],
    by rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, inv_mul_cancel₀ hc,
      one_smul]⟩⟩

end GeneralBricks

section AlgClosedBricks
universe u v w t
variable {k : Type u} [Field k] [IsAlgClosed k] {Q : Type v} [Quiver.{w} Q]

/-- Over an algebraically closed field `k`, every pointwise finite-dimensional brick satisfies
`Module.finrank k (End M) = 1`. -/
theorem IsBrick.finrank_end_eq_one {M : QuiverRep.{u, v, w, t} k Q}
    (hfd : IsFinDim k Q M) (h : IsBrick M) : Module.finrank k (End M) = 1 := by
  obtain ⟨v, hv⟩ : ∃ v : Paths Q, Nontrivial (M.obj v) := by
    by_contra hsub
    simp only [not_exists, not_nontrivial_iff_subsingleton] at hsub
    refine h.id_ne_zero (NatTrans.ext (funext fun a ↦ ?_))
    have := hsub a
    exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
  let ev : End M →ₗ[k] (M.obj v →ₗ[k] M.obj v) :=
    { toFun := fun f ↦ (f.asHom.app v).hom
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev := by
    intro f g hfg
    by_contra hne
    have hsub : f - g ≠ 0 := sub_ne_zero.mpr hne
    have : IsIso (f - g).asHom := h.isIso_of_ne_zero fun h0 ↦ hsub (End.ext h0)
    have hzero : (f - g).asHom.app v = 0 :=
      ModuleCat.hom_ext (show ev (f - g) = 0 by rw [map_sub, hfg, sub_self])
    have h10 : (𝟙 (M.obj v) : M.obj v ⟶ M.obj v) = 0 :=
      ((IsIso.hom_inv_id ((f - g).asHom.app v)).symm.trans
        (congrArg (· ≫ inv ((f - g).asHom.app v)) hzero)).trans zero_comp
    obtain ⟨x, hx⟩ := exists_ne (0 : M.obj v)
    exact hx (congrArg (fun φ : M.obj v ⟶ M.obj v ↦ φ.hom x) h10)
  have : FiniteDimensional k (M.obj v) := isFinDim_iff.mp hfd v
  have : FiniteDimensional k (End M) := FiniteDimensional.of_injective ev hev_inj
  let : DivisionRing (End M) := h.divisionRingEnd
  have : Algebra.IsAlgebraic k (End M) := Algebra.IsAlgebraic.of_finite k (End M)
  exact (LinearEquiv.ofBijective (Algebra.linearMap k (End M))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.finrank_eq.trans (Module.finrank_self k)

/-- Over an algebraically closed field `k`, a pointwise finite-dimensional representation `M` is a
brick iff `Module.finrank k (End M) = 1`. -/
theorem isBrick_iff_finrank_end_eq_one {M : QuiverRep.{u, v, w, t} k Q} (hfd : IsFinDim k Q M) :
    IsBrick M ↔ Module.finrank k (End M) = 1 :=
  ⟨fun h ↦ h.finrank_end_eq_one hfd, IsBrick.of_finrank_end_eq_one⟩

end AlgClosedBricks
end QuiverRep

/-! ### 2. Rank-Nullity Additivity of `kingPairing` and Schur's Lemma for King `θ`-Stability -/

section KingStableSchur
universe u v w t
variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q] [Fintype Q]

/-- Rank-nullity additivity of `kingPairing θ` along `f : M ⟶ M'`: `θ(M) = θ(ker f) + θ(im f)`. -/
theorem kingPairing_top_eq_kerSubrep_add_imSubrep {G : Type*} [Semiring G] (θ : Q → G)
    {M M' : QuiverRep.{u, v, w, t} k Q} (hM : IsFinDim k Q M) (f : M ⟶ M') :
    kingPairing θ (⊤ : QuiverSubrep M) =
      kingPairing θ (QuiverRep.kerSubrep f) + kingPairing θ (QuiverRep.imSubrep f) := by
  rw [kingPairing_top, kingPairing_def, kingPairing_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let : FiniteDimensional k (M.obj ((Paths.of Q).obj a)) := isFinDim_iff.mp hM ((Paths.of Q).obj a)
  let : FiniteDimensional k (M.obj a) := this
  have hrn : Module.finrank k ((QuiverRep.kerSubrep f).toSubmodule a) +
      Module.finrank k ((QuiverRep.imSubrep f).toSubmodule a) = dimVector M a := by
    rw [QuiverRep.toSubmodule_kerSubrep, QuiverRep.toSubmodule_imSubrep, dimVector_apply,
      Paths.of_obj, add_comm]
    exact LinearMap.finrank_range_add_finrank_ker (f.app a).hom
  rw [← mul_add, ← Nat.cast_add, hrn]

/-- **Schur's Lemma for King `θ`-Stable Quiver Representations**: every nonzero morphism
`f : M ⟶ M'` between pointwise finite-dimensional King `θ`-stable representations is `IsIso`. -/
theorem IsKingStable.isIso_of_ne_zero {M M' : QuiverRep.{u, v, w, t} k Q} {θ : Q → ℤ}
    (hM_fd : IsFinDim k Q M) (hM : IsKingStable θ M) (hM' : IsKingStable θ M')
    {f : M ⟶ M'} (hf : f ≠ 0) : IsIso f := by
  have hker_ne_top : QuiverRep.kerSubrep f ≠ ⊤ := fun htop ↦ hf <| by
    refine NatTrans.ext (funext fun a ↦ ?_); change Q at a
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    have hx : x ∈ (QuiverRep.kerSubrep f).toSubmodule a := by
      rw [htop, QuiverSubrep.toSubmodule_top]; trivial
    rwa [QuiverRep.toSubmodule_kerSubrep, LinearMap.mem_ker] at hx
  have him_ne_bot : QuiverRep.imSubrep f ≠ ⊥ := fun hbot ↦ hf <| by
    refine NatTrans.ext (funext fun a ↦ ?_); change Q at a
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    have hx : (f.app a).hom x ∈ (QuiverRep.imSubrep f).toSubmodule a := by
      rw [QuiverRep.toSubmodule_imSubrep, LinearMap.mem_range]; exact ⟨x, rfl⟩
    rwa [hbot, QuiverSubrep.toSubmodule_bot, Submodule.mem_bot] at hx
  have hadd := kingPairing_top_eq_kerSubrep_add_imSubrep θ hM_fd f; rw [hM.1.2.1] at hadd
  have hker_bot : QuiverRep.kerSubrep f = ⊥ := by
    by_contra hker_nb
    have := hM.2 _ (lt_of_le_of_ne bot_le (Ne.symm hker_nb)) (lt_of_le_of_ne le_top hker_ne_top)
    have := hM'.1.2.2 (QuiverRep.imSubrep f); omega
  have him_top : QuiverRep.imSubrep f = ⊤ := by
    by_contra him_nt
    rw [hker_bot, kingPairing_bot, zero_add] at hadd
    have := hM'.2 _ (lt_of_le_of_ne bot_le (Ne.symm him_ne_bot)) (lt_of_le_of_ne le_top him_nt)
    omega
  have : Mono f := (QuiverRep.mono_iff_kerSubrep_eq_bot f).mpr hker_bot
  have : Epi f := (QuiverRep.epi_iff_imSubrep_eq_top f).mpr him_top
  exact isIso_of_mono_of_epi f

/-- Every pointwise finite-dimensional King `θ`-stable quiver representation is a brick. -/
theorem IsKingStable.isBrick {M : QuiverRep.{u, v, w, t} k Q} {θ : Q → ℤ}
    (hM_fd : IsFinDim k Q M) (hM : IsKingStable θ M) : QuiverRep.IsBrick M := by
  rw [QuiverRep.isBrick_iff]
  refine ⟨fun hz ↦ hM.1.1.ne' ?_, fun _ hf ↦ hM.isIso_of_ne_zero hM_fd hM hf⟩
  rw [QuiverSubrep.totalDim_top]; refine Finset.sum_eq_zero fun a _ ↦ ?_; rw [dimVector_apply]
  have : Subsingleton (M.obj ((Paths.of Q).obj a)) :=
    ModuleCat.subsingleton_of_isZero (hz.obj ((Paths.of Q).obj a))
  exact Module.finrank_zero_of_subsingleton

end KingStableSchur

/-! ### 3. Authentic `[Nontrivial]` Witnesses over `ℚ` -/

namespace QuiverRep
section NonVacuityWitnesses

/-- **Positive Non-Vacuity Witness**: `kroneckerOneOneRep ℚ (fun _ : Fin 2 ↦ 1)` on the nontrivial
Kronecker quiver `Quiver.Kronecker (Fin 2)` is a brick. -/
theorem isBrick_kroneckerOneOneRep_rat :
    IsBrick (kroneckerOneOneRep ℚ (fun _ : Fin 2 ↦ (1 : ℚ))) :=
  ((isKingStable_kroneckerPosWeight_iff (k := ℚ) (fun _ : Fin 2 ↦ (1 : ℚ))).mpr ⟨0, one_ne_zero⟩
    ).isBrick (isFinDim_iff.mpr fun w ↦
      instFiniteDimensionalKroneckerOneOneRep (fun _ : Fin 2 ↦ (1 : ℚ)) w)

/-- **Negative Non-Vacuity Witness**: the self-biproduct of
`kroneckerOneOneRep ℚ (fun _ : Fin 2 ↦ 1)` on `Quiver.Kronecker (Fin 2)` is nonzero and pointwise
finite-dimensional, yet is not a brick. -/
theorem not_isBrick_biprod_kroneckerOneOneRep_rat :
    ¬ IsBrick (kroneckerOneOneRep ℚ (fun _ : Fin 2 ↦ (1 : ℚ)) ⊞
      kroneckerOneOneRep ℚ (fun _ : Fin 2 ↦ (1 : ℚ))) := fun hb ↦
  (hb.indecomposable.2 _ _ (Iso.refl _)).elim
    isBrick_kroneckerOneOneRep_rat.not_isZero isBrick_kroneckerOneOneRep_rat.not_isZero

end NonVacuityWitnesses
end QuiverRep
end TauCeti

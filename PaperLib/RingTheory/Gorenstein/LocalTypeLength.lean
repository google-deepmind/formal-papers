module

public import PaperLib.RingTheory.Depth.Bass
public import PaperLib.RingTheory.Depth.Gorenstein

import PaperLib.RingTheory.Ideal.FractionalIdeal.Canonical
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Length Comparison and Type Invariance for Local Rings

This module records two general utilities for local rings:

1. `IsLocalRing.length_eq_finrank_of_residue_surjective`: if `(R, 𝔪)` is a local `k`-algebra
   over a field `k` such that `k → R / 𝔪` is surjective, then any finite-dimensional `k`-vector
   space carrying a compatible `R`-module structure has `R`-module length equal to its
   `k`-dimension.
2. `IsLocalRing.moduleType_eq_of_ringEquiv_of_ringKrullDim_eq_one`: ring isomorphisms between
   `1`-dimensional Cohen–Macaulay local rings preserve Cohen–Macaulay type.

## References

* Alessio Moscariello, *On the boundedness of the type of an almost Gorenstein monomial curve in
  $\mathbb{A}^5$*, arXiv:2208.14100 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v

open scoped nonZeroDivisors

namespace IsLocalRing

/-- Over a local `k`-algebra `(R, 𝔪)` whose structure map surjects onto the residue field `R / 𝔪`,
every finite-dimensional `k`-vector space with a compatible `R`-module structure has `R`-module
length equal to its `k`-dimension. -/
theorem length_eq_finrank_of_residue_surjective
    (k : Type u) [Field k] (R : Type v) [CommRing R] [IsLocalRing R] [Algebra k R]
    (hsurj : Function.Surjective ((residue R).comp (algebraMap k R))) :
    ∀ (n : ℕ) (M : Type*) [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
      [Module.Finite k M], Module.finrank k M = n → Module.length R M = (n : ℕ∞) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ _ _ _ _ hfin
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Subsingleton M := Module.finrank_zero_iff.mp hfin
      simp
    · have hntr : Nontrivial M := Module.finrank_pos_iff.mp (hfin ▸ hn)
      have hWFR : WellFounded ((· < ·) : Submodule R M → Submodule R M → Prop) :=
        InvImage.wf (Submodule.restrictScalars k) (wellFounded_lt (α := Submodule k M))
      have hne_bot : ({S : Submodule R M | S ≠ ⊥}).Nonempty := ⟨⊤, top_ne_bot⟩
      obtain ⟨S, hS_ne, hS_min⟩ := hWFR.has_min _ hne_bot
      have hS_atom : IsAtom S := by
        refine ⟨hS_ne, fun T hT ↦ ?_⟩
        by_contra hT_ne
        exact hS_min T hT_ne hT
      have hS_simple : IsSimpleModule R ↥S := isSimpleModule_iff_isAtom.mpr hS_atom
      have hS_ntr : Nontrivial ↥S := Submodule.nontrivial_iff_ne_bot.mpr hS_ne
      have hS_fink : Module.Finite k ↥S :=
        Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (S.restrictScalars k))
      have hS_finR : Module.Finite R ↥S := Module.Finite.of_restrictScalars_finite k R ↥S
      have hm_ne_top : (⊤ : Submodule R ↥S) ≠ maximalIdeal R • (⊤ : Submodule R ↥S) := by
        refine Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator ?_
        have hann : Module.annihilator R ↥S ≠ ⊤ := by
          intro htop
          have h1 : (1 : R) ∈ Module.annihilator R ↥S := htop ▸ Submodule.mem_top
          obtain ⟨x₀, hx₀⟩ := exists_ne (0 : ↥S)
          exact hx₀ (by simpa using Module.mem_annihilator.mp h1 x₀)
        rw [IsLocalRing.jacobson_eq_maximalIdeal _ hann]
      have hm_eq_bot : maximalIdeal R • (⊤ : Submodule R ↥S) = ⊥ :=
        (hS_simple.eq_bot_or_eq_top _).resolve_right hm_ne_top.symm
      have hsmul_eq : ∀ (r : R) (x : ↥S), ∃ c : k, r • x = c • x := by
        intro r x
        obtain ⟨c, hc⟩ := hsurj (residue R r)
        refine ⟨c, ?_⟩
        have hdiff : r - algebraMap k R c ∈ maximalIdeal R := by
          rw [← IsLocalRing.ker_residue, RingHom.mem_ker, map_sub,
            ← RingHom.comp_apply (residue R) (algebraMap k R), hc, sub_self]
        have hzero : (r - algebraMap k R c) • x = 0 := by
          have hx : (r - algebraMap k R c) • x ∈ maximalIdeal R • (⊤ : Submodule R ↥S) :=
            Submodule.smul_mem_smul hdiff Submodule.mem_top
          rwa [hm_eq_bot, Submodule.mem_bot] at hx
        rw [sub_smul, sub_eq_zero, algebraMap_smul] at hzero
        exact hzero
      have hS_finrank : Module.finrank k ↥S = 1 := by
        obtain ⟨x₀, hx₀⟩ := exists_ne (0 : ↥S)
        let W : Submodule k ↥S := Submodule.span k {x₀}
        let WR : Submodule R ↥S :=
          { toAddSubmonoid := W.toAddSubmonoid
            smul_mem' := fun r x hx ↦ by
              obtain ⟨c, hc⟩ := hsmul_eq r x
              rw [hc]
              exact W.smul_mem c hx }
        have hWR_ne : WR ≠ ⊥ := by
          intro hbot
          have hmem : x₀ ∈ (⊥ : Submodule R ↥S) :=
            hbot ▸ Submodule.subset_span (Set.mem_singleton x₀)
          exact hx₀ (by simpa using hmem)
        have hWR_top : WR = ⊤ := (hS_simple.eq_bot_or_eq_top WR).resolve_left hWR_ne
        have hW_top : W = ⊤ := Submodule.ext fun x ↦ by
          have : x ∈ WR := hWR_top ▸ Submodule.mem_top
          simpa [WR] using this
        have hle1 : Module.finrank k ↥S ≤ 1 := by
          rw [← finrank_top k ↥S, ← hW_top]
          exact (finrank_span_le_card ({x₀} : Set ↥S)).trans (by simp)
        have hpos1 : 0 < Module.finrank k ↥S := Module.finrank_pos
        omega
      have hlen_S : Module.length R ↥S = 1 := Module.length_eq_one_iff.mpr hS_simple
      have hlen_add : Module.length R M = Module.length R ↥S + Module.length R (M ⧸ S) := by
        have hq := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add (M := M)
          (P := (⊥ : Submodule R M)) (N := S) bot_le
        have hL : (M ⧸ (⊥ : Submodule R M)) ≃ₗ[R] M := Submodule.quotEquivOfEqBot ⊥ rfl
        have hS_eq : ((⊥ : Submodule R M).comap S.subtype) = ⊥ := by
          ext ⟨x, hx⟩
          simp
        have hR : (↥S ⧸ (⊥ : Submodule R M).comap S.subtype) ≃ₗ[R] ↥S :=
          Submodule.quotEquivOfEqBot _ hS_eq
        rw [hL.length_eq, hR.length_eq] at hq
        exact hq
      let _ : Module k (M ⧸ S) := Submodule.Quotient.module (S.restrictScalars k)
      have instTower : IsScalarTower k R (M ⧸ S) :=
        ⟨fun c r x ↦ Quotient.inductionOn x fun m ↦
          congrArg Submodule.Quotient.mk (smul_assoc c r m)⟩
      have hq_equiv : (M ⧸ S.restrictScalars k) ≃ₗ[k] (M ⧸ S) :=
        { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have hq_kfin : Module.Finite k (M ⧸ S) := Module.Finite.equiv hq_equiv
      have hq_finrank : Module.finrank k (M ⧸ S) = n - 1 := by
        have hadd := Submodule.finrank_quotient_add_finrank (S.restrictScalars k)
        change Module.finrank k (M ⧸ S.restrictScalars k) + Module.finrank k ↥S =
          Module.finrank k M at hadd
        rw [hq_equiv.finrank_eq] at hadd
        omega
      have hq_len : Module.length R (M ⧸ S) = ((n - 1 : ℕ) : ℕ∞) :=
        @ih (n - 1) (Nat.sub_lt hn Nat.one_pos) (M ⧸ S) _ _ _ instTower hq_kfin hq_finrank
      rw [hlen_add, hlen_S, hq_len, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le hn]

/-- Cohen–Macaulay type is preserved by ring isomorphisms between `1`-dimensional Cohen–Macaulay
local rings. -/
theorem moduleType_eq_of_ringEquiv_of_ringKrullDim_eq_one
    {R T : Type u} [CommRing R] [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R]
    [CommRing T] [IsLocalRing T] [TauCeti.Ring.IsCohenMacaulay T]
    (e : R ≃+* T) (hdimR : ringKrullDim R = 1) :
    moduleType (ModuleCat.of R R) = moduleType (ModuleCat.of T T) := by
  have hdimT : ringKrullDim T = 1 := (ringKrullDim_eq_of_ringEquiv e).symm.trans hdimR
  have hCM_R : Module.IsCohenMacaulay R R :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp inferInstance
  have hCM_T : Module.IsCohenMacaulay T T :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp inferInstance
  have hdepthR : IsLocalRing.depth (ModuleCat.of R R) = (1 : ℕ) :=
    WithBot.coe_eq_coe.mp ((Module.isCohenMacaulay_iff_depth_eq.mp hCM_R).trans
      ((Module.supportDim_self_eq_ringKrullDim R).trans hdimR))
  have hdepthT : IsLocalRing.depth (ModuleCat.of T T) = (1 : ℕ) :=
    WithBot.coe_eq_coe.mp ((Module.isCohenMacaulay_iff_depth_eq.mp hCM_T).trans
      ((Module.supportDim_self_eq_ringKrullDim T).trans hdimT))
  obtain ⟨x, hxm, hx0⟩ :=
    PaperLib.FractionalIdeal.exists_mem_maximalIdeal_nonZeroDivisors_of_isCohenMacaulay hdimR
  have hx_reg : IsSMulRegular R x := fun a b hab ↦ sub_eq_zero.mp <|
    (mem_nonZeroDivisors_iff_left.mp hx0) (a - b) (by simpa [mul_sub] using sub_eq_zero.mpr hab)
  have hwkR : RingTheory.Sequence.IsWeaklyRegular (ModuleCat.of R R) [x] :=
    (RingTheory.Sequence.isWeaklyRegular_cons_iff _ x []).mpr
      ⟨hx_reg, ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩⟩
  have he_unit : ∀ a : R, IsUnit (e a) ↔ IsUnit a := fun a ↦
    ⟨fun ⟨u, hu⟩ ↦ ⟨⟨a, e.symm u.inv,
        e.injective (by simp [hu]), e.injective (by simp [hu])⟩, rfl⟩,
      fun ⟨u, hu⟩ ↦ ⟨⟨e a, e u.inv, by rw [← map_mul, ← hu, u.val_inv, map_one],
        by rw [← map_mul, ← hu, u.inv_val, map_one]⟩, rfl⟩⟩
  have hexm : e x ∈ maximalIdeal T := by
    rw [IsLocalRing.mem_maximalIdeal] at hxm ⊢
    exact fun h ↦ hxm ((he_unit x).mp h)
  have hex0 : e x ∈ T⁰ := mem_nonZeroDivisors_iff_left.mpr fun t ht ↦ by
    have h0 : e (x * e.symm t) = 0 := by simpa [map_mul] using ht
    have h1 := (mem_nonZeroDivisors_iff_left.mp hx0) (e.symm t)
      (e.injective (h0.trans (map_zero e).symm))
    simpa using congrArg e h1
  have hex_reg : IsSMulRegular T (e x) := fun a b hab ↦ sub_eq_zero.mp <|
    (mem_nonZeroDivisors_iff_left.mp hex0) (a - b) (by simpa [mul_sub] using sub_eq_zero.mpr hab)
  have hwkT : RingTheory.Sequence.IsWeaklyRegular (ModuleCat.of T T) [e x] :=
    (RingTheory.Sequence.isWeaklyRegular_cons_iff _ (e x) []).mpr
      ⟨hex_reg, ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩⟩
  have htypeR := moduleType_eq_finrank_socle_quot_ofList (ModuleCat.of R R) [x] hwkR
    (fun r hr ↦ (List.mem_singleton.mp hr).symm ▸ hxm) (by simp [hdepthR])
  have htypeT := moduleType_eq_finrank_socle_quot_ofList (ModuleCat.of T T) [e x] hwkT
    (fun t ht ↦ (List.mem_singleton.mp ht).symm ▸ hexm) (by simp [hdepthT])
  let I : Ideal R := Ideal.ofList [x] • (⊤ : Submodule R R)
  let J : Ideal T := Ideal.ofList [e x] • (⊤ : Submodule T T)
  have hI_eq : I = Ideal.span {x} := by simp [I]
  have hJ_eq : J = Ideal.span {e x} := by simp [J]
  have hmap_I : I.map e.toRingHom = J := by
    rw [hI_eq, hJ_eq, Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe]
  let qEquiv : (R ⧸ I) ≃+* (T ⧸ J) := Ideal.quotientEquiv I J e hmap_I.symm
  have hq_smul : ∀ (r : R) (u : R ⧸ I), qEquiv (r • u) = e r • qEquiv u := fun r u ↦ by
    obtain ⟨u₀, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.algebraMap_eq, ← map_mul]
    change Ideal.Quotient.mk J (e (r * u₀)) = Ideal.Quotient.mk J (e r) * Ideal.Quotient.mk J (e u₀)
    rw [map_mul, map_mul]
  have hq_smul_symm : ∀ (t : T) (v : T ⧸ J), qEquiv.symm (t • v) = e.symm t • qEquiv.symm v :=
    fun t v ↦ by
      apply qEquiv.injective
      rw [qEquiv.apply_symm_apply, hq_smul, e.apply_symm_apply, qEquiv.apply_symm_apply]
  have hm_pre : ∀ t ∈ maximalIdeal T, e.symm t ∈ maximalIdeal R := fun t ht ↦ by
    rw [IsLocalRing.mem_maximalIdeal] at ht ⊢
    exact fun h ↦ ht (by simpa using (he_unit (e.symm t)).mpr h)
  have hm_img : ∀ r ∈ maximalIdeal R, e r ∈ maximalIdeal T := fun r hr ↦ by
    rw [IsLocalRing.mem_maximalIdeal] at hr ⊢
    exact fun h ↦ hr ((he_unit r).mp h)
  have : IsLocalHom e.toRingHom := ⟨fun a h ↦ (he_unit a).mp h⟩
  let σ : ResidueField R ≃+* ResidueField T := IsLocalRing.ResidueField.mapEquiv e
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  let φ : TauCeti.socle R (R ⧸ I) →ₛₗ[σ.toRingHom] TauCeti.socle T (T ⧸ J) :=
    { toFun := fun u ↦ ⟨qEquiv u.val, by
        simp only [TauCeti.socle_eq_torsionBySet_maximalIdeal, Submodule.mem_torsionBySet_iff]
        rintro ⟨t, ht⟩
        have hu := u.property
        simp only [TauCeti.socle_eq_torsionBySet_maximalIdeal, Submodule.mem_torsionBySet_iff] at hu
        have h0 := hu ⟨e.symm t, hm_pre t ht⟩
        dsimp only at h0 ⊢
        rw [← e.apply_symm_apply t, ← hq_smul, h0, map_zero]⟩
      map_add' := fun u v ↦ Subtype.ext (map_add qEquiv u.val v.val)
      map_smul' := fun κ u ↦ Subtype.ext <| by
        obtain ⟨r, rfl⟩ := residue_surjective κ
        have hresL : (residue R r • u : TauCeti.socle R (R ⧸ I)).val = r • u.val := by
          rw [TauCeti.residue_smul_socle]
          rfl
        have hσ_res : σ.toRingHom (residue R r) = residue T (e r) :=
          IsLocalRing.ResidueField.map_residue e.toRingHom r
        have hresR : (σ.toRingHom (residue R r) • (⟨qEquiv u.val, by
            simp only [TauCeti.socle_eq_torsionBySet_maximalIdeal, Submodule.mem_torsionBySet_iff]
            rintro ⟨t, ht⟩
            have hu := u.property
            simp only [TauCeti.socle_eq_torsionBySet_maximalIdeal,
              Submodule.mem_torsionBySet_iff] at hu
            have h0 := hu ⟨e.symm t, hm_pre t ht⟩
            dsimp only at h0 ⊢
            rw [← e.apply_symm_apply t, ← hq_smul, h0, map_zero]⟩ :
              TauCeti.socle T (T ⧸ J))).val = e r • qEquiv u.val := by
          rw [hσ_res, TauCeti.residue_smul_socle]
          rfl
        change qEquiv (residue R r • u).val = _
        rw [hresL, hresR, hq_smul] }
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun u v huv ↦ Subtype.ext (qEquiv.injective (congrArg Subtype.val huv)), fun v ↦ ?_⟩
    refine ⟨⟨qEquiv.symm v.val, ?_⟩, Subtype.ext (qEquiv.apply_symm_apply v.val)⟩
    simp only [TauCeti.socle_eq_torsionBySet_maximalIdeal, Submodule.mem_torsionBySet_iff]
    rintro ⟨r, hr⟩
    have hv := v.property
    simp only [TauCeti.socle_eq_torsionBySet_maximalIdeal, Submodule.mem_torsionBySet_iff] at hv
    have h0 := hv ⟨e r, hm_img r hr⟩
    dsimp only at h0 ⊢
    rw [← e.symm_apply_apply r, ← hq_smul_symm, h0, map_zero]
  have hlen : Module.length (ResidueField R) (TauCeti.socle R (R ⧸ I)) =
      Module.length (ResidueField T) (TauCeti.socle T (T ⧸ J)) :=
    LinearMap.length_eq_of_bijective φ hφ_bij
  rw [Module.length_eq_finrank (ResidueField R),
    Module.length_eq_finrank (ResidueField T)] at hlen
  exact htypeR.trans ((Nat.cast_injective hlen).trans htypeT.symm)

end IsLocalRing

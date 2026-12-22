module

public import Mathlib.LinearAlgebra.QuadraticForm.Radical

import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Nondegenerate finite-dimensional subspaces of quadratic spaces

This module proves that in a nondegenerate quadratic space over a field of characteristic different
from `2`, every finite-dimensional subspace embeds into a finite-dimensional nondegenerate subspace,
and in an infinite-dimensional nondegenerate quadratic space every finite-dimensional subspace
embeds into an even-dimensional finite-dimensional nondegenerate subspace. All results rely only on
standard Lean axioms.

## Main declarations

* `QuadraticForm.nondegenerate_iff_forall_polar_eq_zero`: characterization of nondegeneracy of a
  quadratic form in characteristic different from `2` via triviality of the polar kernel.
* `QuadraticForm.exists_nondegenerate_supmodule`: every finite-dimensional subspace of a
  nondegenerate quadratic space over a field of characteristic different from `2` is contained in a
  finite-dimensional nondegenerate subspace.
* `QuadraticForm.exists_nondegenerate_even_supmodule`: every finite-dimensional subspace of an
  infinite-dimensional nondegenerate quadratic space over a field of characteristic different from
  `2` is contained in an even-dimensional finite-dimensional nondegenerate subspace.

## References

* Nikita Arskyi, Oksana Bezushchak, *When Is a Bogolyubov Automorphism Inner?*, arXiv:2602.03993
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace QuadraticForm

/-- Over a field of characteristic different from `2`, a quadratic form is nondegenerate if and
only if only the zero vector is polar-orthogonal to the entire space. -/
theorem nondegenerate_iff_forall_polar_eq_zero {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] (f : QuadraticForm F V) :
    f.Nondegenerate ↔ ∀ v : V, (∀ w : V, QuadraticMap.polar f v w = 0) → v = 0 := by
  have : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne 2)
  rw [← QuadraticMap.nondegenerate_polar_iff]
  have hrefl : (QuadraticMap.polarBilin f).IsRefl := fun x y h ↦ by
    simpa only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm] using h
  rw [LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl]
  simp only [LinearMap.SeparatingLeft, QuadraticMap.polarBilin_apply_apply]

private theorem exists_nondegenerate_supmodule_aux {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] {f : QuadraticForm F V} (hf : f.Nondegenerate) :
    ∀ (n : ℕ) (U : Submodule F V) [FiniteDimensional F U],
      Module.finrank F ↥((f.restrict U).radical) = n →
        ∃ U' : Submodule F V,
          U ≤ U' ∧ FiniteDimensional F U' ∧ (f.restrict U').Nondegenerate := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hUfin hn
    have : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne 2)
    by_cases hrad : (f.restrict U).radical = ⊥
    · exact ⟨U, le_rfl, hUfin, QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hrad⟩
    · obtain ⟨u₀, hu₀_rad, hu₀_ne⟩ :=
        (Submodule.ne_bot_iff ((f.restrict U).radical)).mp hrad
      have hu_ne : (u₀ : V) ≠ 0 := fun h ↦ hu₀_ne (Subtype.ext h)
      have hpolar_ne : ∃ v : V, QuadraticMap.polar f (u₀ : V) v ≠ 0 := by
        by_contra! hzero
        exact hu_ne ((nondegenerate_iff_forall_polar_eq_zero f).mp hf (u₀ : V) hzero)
      obtain ⟨v, hv⟩ := hpolar_ne
      let U' : Submodule F V := U ⊔ (F ∙ v)
      have hU'fin : FiniteDimensional F U' := inferInstance
      have hsub_le :
          ((f.restrict U').radical).map U'.subtype ≤ ((f.restrict U).radical).map U.subtype := by
        intro z hz
        obtain ⟨z₀, hz₀, rfl⟩ := hz
        obtain ⟨y, hy, w, hw, hsum⟩ := Submodule.mem_sup.mp z₀.property
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        have hz₀_polar := (QuadraticMap.mem_radical_iff'.mp hz₀).2
        have hzu : QuadraticMap.polar f (z₀ : V) (u₀ : V) = 0 := by
          have hz0 : (f.restrict U') z₀ = 0 := (QuadraticMap.mem_radical_iff'.mp hz₀).1
          have hadd := hz₀_polar ⟨u₀, Submodule.mem_sup_left u₀.property⟩
          have hu_zero : f (u₀ : V) = 0 := (QuadraticMap.mem_radical_iff'.mp hu₀_rad).1
          change f ((z₀ : V) + (u₀ : V)) = f (u₀ : V) at hadd
          rw [QuadraticMap.polar, hadd, hu_zero, (show f (z₀ : V) = 0 from hz0), sub_self,
            sub_zero]
        have hyu : QuadraticMap.polar f y (u₀ : V) = 0 := by
          have hy_add := (QuadraticMap.mem_radical_iff'.mp hu₀_rad).2 ⟨y, hy⟩
          have hu_zero : f (u₀ : V) = 0 := (QuadraticMap.mem_radical_iff'.mp hu₀_rad).1
          change f ((u₀ : V) + y) = f y at hy_add
          rw [QuadraticMap.polar_comm, QuadraticMap.polar, hy_add, hu_zero, sub_zero, sub_self]
        have hc0 : c = 0 := by
          rw [← hsum, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
            hyu, zero_add, QuadraticMap.polar_comm f v (u₀ : V), smul_eq_mul, mul_eq_zero] at hzu
          exact hzu.resolve_right hv
        have hz_in_U : (z₀ : V) ∈ U := by
          rw [← hsum, hc0, zero_smul, add_zero]
          exact hy
        refine ⟨⟨(z₀ : V), hz_in_U⟩, ?_, rfl⟩
        rw [SetLike.mem_coe, QuadraticMap.mem_radical_iff']
        refine ⟨(QuadraticMap.mem_radical_iff'.mp hz₀).1, fun x ↦ ?_⟩
        exact (QuadraticMap.mem_radical_iff'.mp hz₀).2 ⟨x, Submodule.mem_sup_left x.property⟩
      have hnot_mem : (u₀ : V) ∉ ((f.restrict U').radical).map U'.subtype := by
        rintro ⟨w₀, hw₀_rad, hw₀_eq⟩
        simp only [Submodule.coe_subtype] at hw₀_eq
        have hw₀_polar := (QuadraticMap.mem_radical_iff'.mp hw₀_rad).2
        have hv_mem : v ∈ U' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
        have hadd := hw₀_polar ⟨v, hv_mem⟩
        change f ((w₀ : V) + v) = f v at hadd
        rw [hw₀_eq] at hadd
        have hu_zero : f (u₀ : V) = 0 := (QuadraticMap.mem_radical_iff'.mp hu₀_rad).1
        apply hv
        rw [QuadraticMap.polar, hadd, hu_zero, sub_zero, sub_self]
      have hlt :
          ((f.restrict U').radical).map U'.subtype < ((f.restrict U).radical).map U.subtype :=
        lt_of_le_of_ne hsub_le fun heq ↦
          hnot_mem (heq ▸ ⟨u₀, hu₀_rad, rfl⟩)
      have hfin_lt :
          Module.finrank F ↥((f.restrict U').radical) <
            Module.finrank F ↥((f.restrict U).radical) := by
        rw [← Submodule.finrank_map_subtype_eq U' ((f.restrict U').radical),
          ← Submodule.finrank_map_subtype_eq U ((f.restrict U).radical)]
        exact Submodule.finrank_lt_finrank_of_lt hlt
      obtain ⟨U'', hU'le, hU''fin, hU''nd⟩ := ih _ (hn ▸ hfin_lt) U' rfl
      exact ⟨U'', le_trans le_sup_left hU'le, hU''fin, hU''nd⟩

/-- Every finite-dimensional subspace of a nondegenerate quadratic space over a field of
characteristic different from `2` embeds into a finite-dimensional nondegenerate subspace. -/
theorem exists_nondegenerate_supmodule {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] {f : QuadraticForm F V} (hf : f.Nondegenerate)
    (W : Submodule F V) [FiniteDimensional F W] :
    ∃ U : Submodule F V, W ≤ U ∧ FiniteDimensional F U ∧ (f.restrict U).Nondegenerate :=
  exists_nondegenerate_supmodule_aux hf _ W rfl

/-- Every finite-dimensional subspace of an infinite-dimensional nondegenerate quadratic space
over a field of characteristic different from `2` embeds into an even-dimensional finite-dimensional
nondegenerate subspace. -/
theorem exists_nondegenerate_even_supmodule {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] {f : QuadraticForm F V}
    (hinf : ¬ Module.Finite F V) (hf : f.Nondegenerate)
    (W : Submodule F V) [FiniteDimensional F W] :
    ∃ V' : Submodule F V,
      W ≤ V' ∧ FiniteDimensional F V' ∧ Even (Module.finrank F V') ∧
        (f.restrict V').Nondegenerate := by
  obtain ⟨U₁, hWU₁, hU₁fin, hU₁nd⟩ := exists_nondegenerate_supmodule hf W
  by_cases heven : Even (Module.finrank F U₁)
  · exact ⟨U₁, hWU₁, hU₁fin, heven, hU₁nd⟩
  · have : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne 2)
    let U₁_perp : Submodule F V := LinearMap.BilinForm.orthogonal f.polarBilin U₁
    have hcompl : IsCompl U₁ U₁_perp := hU₁nd.isCompl_orthogonal
    have hperp_ne_bot : U₁_perp ≠ ⊥ := by
      intro hbot
      have htop : U₁ = ⊤ := by
        simpa [hbot] using hcompl.sup_eq_top
      exact hinf (Module.Finite.equiv (LinearEquiv.ofTop U₁ htop))
    have : Nontrivial U₁_perp := Submodule.nontrivial_iff_ne_bot.mpr hperp_ne_bot
    have hperp_nd : (f.restrict U₁_perp).Nondegenerate := hf.nondegenerate_restrict_orthogonal hU₁nd
    obtain ⟨x₀, hx₀⟩ := hperp_nd.exists_isUnit
    have hx₀_ne : f (x₀ : V) ≠ 0 := IsUnit.ne_zero hx₀
    have hBxx : f.polarBilin (x₀ : V) (x₀ : V) ≠ 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul,
        Nat.cast_ofNat]
      exact mul_ne_zero (NeZero.ne 2) hx₀_ne
    have hB_left : (LinearMap.BilinForm.restrict f.polarBilin U₁).SeparatingLeft := by
      have hpolar_nd : (f.restrict U₁).polarBilin.Nondegenerate :=
        QuadraticMap.nondegenerate_polar_iff.mpr hU₁nd
      rw [QuadraticMap.polarBilin_restrict] at hpolar_nd
      exact hpolar_nd.1
    have hsup_nd_bilin :
        (LinearMap.BilinForm.restrict f.polarBilin (U₁ ⊔ (F ∙ (x₀ : V)))).Nondegenerate :=
      LinearMap.BilinForm.restrict_nondegenerate_sup_span_singleton f.polarBilin
        f.isSymm_polarBilin.isRefl U₁ hB_left (x₀ : V)
        (fun _ hy ↦ (mul_eq_zero.mp hy).resolve_right hBxx)
        x₀.property
    have hsup_nd : (f.restrict (U₁ ⊔ (F ∙ (x₀ : V)))).Nondegenerate := by
      rw [← QuadraticMap.nondegenerate_polar_iff, QuadraticMap.polarBilin_restrict]
      exact hsup_nd_bilin
    have hx_ne : (x₀ : V) ≠ 0 := fun h ↦ hx₀_ne (by simp [h])
    have hdisj : U₁ ⊓ (F ∙ (x₀ : V)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z ⟨hz₁, hz₂⟩
      have hz_perp : z ∈ U₁_perp := by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz₂
        exact U₁_perp.smul_mem c x₀.property
      exact (Submodule.disjoint_def.mp hcompl.disjoint) z hz₁ hz_perp
    have hdim : Module.finrank F ↥(U₁ ⊔ (F ∙ (x₀ : V))) = Module.finrank F U₁ + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U₁ (F ∙ (x₀ : V))
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hx_ne] at h
      exact h
    have heven' : Even (Module.finrank F ↥(U₁ ⊔ (F ∙ (x₀ : V)))) := by
      rw [hdim]
      exact (Nat.not_even_iff_odd.mp heven).add_one
    exact ⟨U₁ ⊔ (F ∙ (x₀ : V)), le_trans hWU₁ le_sup_left, inferInstance, heven', hsup_nd⟩

end QuadraticForm

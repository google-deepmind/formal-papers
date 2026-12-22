module

public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Contractible
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
import TauCeti.Topology.JordanCurve.Basic

/-!
# Whitehead's Theorem for Spaces Homotopy Dominated by Spaces of CW Type

If a topological space `U` is homotopy dominated by a space `Y` of CW type (`TauCeti.CWType Y`) via
continuous maps `φ : C(U, Y)` and `ψ : C(Y, U)` satisfying `(ψ.comp φ).Homotopic (id U)`, then
maps out of `U` retain the homotopy-theoretic lifting and uniqueness properties of maps out of a
CW-type space. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquivOfHomotopyDomination`: explicit
  homotopy equivalence `X ≃ₕ U` constructed from a weak homotopy equivalence `f : C(X, U)` when `X`
  has CW type and `U` is homotopy dominated by a space of CW type.
* `PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquivOfBothHomotopyDomination`:
  explicit homotopy equivalence `U ≃ₕ V` from a weak homotopy equivalence `f : C(U, V)` when both
  `U` and `V` are homotopy dominated by spaces of CW type.

## Main results

* `PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.exists_comp_homotopic_of_homotopyDomination`,
  `PaperLib.ContinuousMap.IsWeakHomotopyEquivalence`
  `.homotopic_of_comp_homotopic_of_homotopyDomination`,
  `PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.comp_homotopic_comp_iff_of_homotopyDomination`:
  homotopy lifting and uniqueness out of spaces homotopy dominated by spaces of CW type.
* `PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquivOfHomotopyDomination_toFun`,
  `PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.exists_homotopyEquiv_of_homotopyDomination`,
  `PaperLib.ContinuousMap.isWeakHomotopyEquivalence_iff_exists_homotopyEquiv_of_homotopyDomination`:
  Whitehead's theorem for a CW-type domain and a CW-dominated codomain.
* `PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquivOfBothHomotopyDomination_toFun`,
  `PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.exists_homotopyEquiv_of_bothHomotopyDomination`,
  `PaperLib.ContinuousMap`
  `.isWeakHomotopyEquivalence_iff_exists_homotopyEquiv_of_bothHomotopyDomination`:
  two-sided homotopy-dominated Whitehead theorem.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 4.22.
* J. Milnor, *On spaces having the homotopy type of a CW-complex*, Trans. Amer. Math. Soc. 90
  (1959), 272–280.
* R. S. Palais, *Homotopy theory of infinite dimensional manifolds*, Topology 5 (1966), 1–16.
* Ahmad Reza Haj Saeedi Sadegh, Jody Trout, *Fredholm $Δ$-Filtrations of Fredholm Groups*,
  arXiv:2608.15823 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v w t

open _root_.ContinuousMap
open scoped ContinuousMap unitInterval

namespace PaperLib.ContinuousMap

namespace IsWeakHomotopyEquivalence

/-! ### Lifting and uniqueness out of homotopy-dominated spaces -/

/-- Maps out of a space `K` homotopy dominated by a space `L` of CW type lift up to homotopy
through any weak homotopy equivalence `f : C(X, Y)` (Hatcher, Proposition 4.22). -/
theorem exists_comp_homotopic_of_homotopyDomination
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K : Type w} [TopologicalSpace K] {L : Type t} [TopologicalSpace L] [TauCeti.CWType L]
    {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence)
    (φ : C(K, L)) (ψ : C(L, K)) (hdom : (ψ.comp φ).Homotopic (ContinuousMap.id K))
    (g : C(K, Y)) :
    ∃ g' : C(K, X), (f.comp g').Homotopic g := by
  obtain ⟨h, hh⟩ := hf.exists_comp_homotopic (g.comp ψ)
  have h₁ : (f.comp (h.comp φ)).Homotopic ((g.comp ψ).comp φ) := by
    rw [← ContinuousMap.comp_assoc]
    exact hh.comp (Homotopic.refl φ)
  have h₂ : ((g.comp ψ).comp φ).Homotopic g := by
    rw [ContinuousMap.comp_assoc]
    simpa only [ContinuousMap.comp_id] using (Homotopic.refl g).comp hdom
  exact ⟨h.comp φ, h₁.trans h₂⟩

/-- If `K` is homotopy dominated by a space `L` of CW type and `f : C(X, Y)` is a weak homotopy
equivalence, then two maps `g₀, g₁ : C(K, X)` whose postcompositions `f ∘ g₀` and `f ∘ g₁` are
homotopic are themselves homotopic. -/
theorem homotopic_of_comp_homotopic_of_homotopyDomination
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K : Type w} [TopologicalSpace K] {L : Type t} [TopologicalSpace L] [TauCeti.CWType L]
    {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence)
    (φ : C(K, L)) (ψ : C(L, K)) (hdom : (ψ.comp φ).Homotopic (ContinuousMap.id K))
    {g₀ g₁ : C(K, X)} (h : (f.comp g₀).Homotopic (f.comp g₁)) :
    g₀.Homotopic g₁ := by
  have hψ : (g₀.comp ψ).Homotopic (g₁.comp ψ) := by
    refine hf.homotopic_of_comp_homotopic ?_
    simpa only [← ContinuousMap.comp_assoc] using h.comp (Homotopic.refl ψ)
  have hφ : (g₀.comp (ψ.comp φ)).Homotopic (g₁.comp (ψ.comp φ)) := by
    simpa only [ContinuousMap.comp_assoc] using hψ.comp (Homotopic.refl φ)
  have h₀ : g₀.Homotopic (g₀.comp (ψ.comp φ)) := by
    simpa only [ContinuousMap.comp_id] using ((Homotopic.refl g₀).comp hdom).symm
  have h₁ : (g₁.comp (ψ.comp φ)).Homotopic g₁ := by
    simpa only [ContinuousMap.comp_id] using (Homotopic.refl g₁).comp hdom
  exact h₀.trans (hφ.trans h₁)

/-- Composition with a weak homotopy equivalence induces an injection on homotopy classes of maps
out of any space homotopy dominated by a space of CW type. -/
theorem comp_homotopic_comp_iff_of_homotopyDomination
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K : Type w} [TopologicalSpace K] {L : Type t} [TopologicalSpace L] [TauCeti.CWType L]
    {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence)
    (φ : C(K, L)) (ψ : C(L, K)) (hdom : (ψ.comp φ).Homotopic (ContinuousMap.id K))
    {g₀ g₁ : C(K, X)} :
    (f.comp g₀).Homotopic (f.comp g₁) ↔ g₀.Homotopic g₁ :=
  ⟨homotopic_of_comp_homotopic_of_homotopyDomination hf φ ψ hdom, (Homotopic.refl f).comp⟩

/-! ### Whitehead's theorem for CW-type domain and CW-dominated codomain -/

/-- **Whitehead's theorem for spaces homotopy dominated by spaces of CW type** (Milnor / Palais /
Hatcher, Proposition 4.22). Given a weak homotopy equivalence `f : C(X, U)` where `X` has CW type
and `U` is homotopy dominated by a space `Y` of CW type via `φ : C(U, Y)` and `ψ : C(Y, U)`,
`f` is the forward map of a homotopy equivalence `X ≃ₕ U`. -/
noncomputable def homotopyEquivOfHomotopyDomination
    {X : Type u} [TopologicalSpace X] [TauCeti.CWType X]
    {U : Type v} [TopologicalSpace U]
    {Y : Type w} [TopologicalSpace Y] [TauCeti.CWType Y]
    {f : C(X, U)} (hf : f.IsWeakHomotopyEquivalence)
    (φ : C(U, Y)) (ψ : C(Y, U))
    (hdom : (ψ.comp φ).Homotopic (ContinuousMap.id U)) : X ≃ₕ U :=
  let ψ' := (hf.exists_comp_homotopic ψ).choose
  have hψ' : (f.comp ψ').Homotopic ψ := (hf.exists_comp_homotopic ψ).choose_spec
  have hright : (f.comp (ψ'.comp φ)).Homotopic (ContinuousMap.id U) := by
    rw [← ContinuousMap.comp_assoc]
    exact (hψ'.comp (Homotopic.refl φ)).trans hdom
  { toFun := f
    invFun := ψ'.comp φ
    left_inv := by
      refine hf.homotopic_of_comp_homotopic ?_
      have h := hright.comp (Homotopic.refl f)
      rw [ContinuousMap.comp_assoc, ContinuousMap.id_comp] at h
      rw [ContinuousMap.comp_id]
      exact h
    right_inv := hright }

/-- The forward map of `homotopyEquivOfHomotopyDomination` is the original weak homotopy
equivalence `f`. -/
@[simp]
theorem homotopyEquivOfHomotopyDomination_toFun
    {X : Type u} [TopologicalSpace X] [TauCeti.CWType X]
    {U : Type v} [TopologicalSpace U]
    {Y : Type w} [TopologicalSpace Y] [TauCeti.CWType Y]
    {f : C(X, U)} (hf : f.IsWeakHomotopyEquivalence)
    (φ : C(U, Y)) (ψ : C(Y, U))
    (hdom : (ψ.comp φ).Homotopic (ContinuousMap.id U)) :
    (homotopyEquivOfHomotopyDomination hf φ ψ hdom).toFun = f :=
  (rfl)

/-- Existential form of Whitehead's theorem for a CW-type domain and a codomain homotopy
dominated by a space of CW type. -/
theorem exists_homotopyEquiv_of_homotopyDomination
    {X : Type u} [TopologicalSpace X] [TauCeti.CWType X]
    {U : Type v} [TopologicalSpace U]
    {Y : Type w} [TopologicalSpace Y] [TauCeti.CWType Y]
    {f : C(X, U)} (hf : f.IsWeakHomotopyEquivalence)
    (φ : C(U, Y)) (ψ : C(Y, U))
    (hdom : (ψ.comp φ).Homotopic (ContinuousMap.id U)) :
    ∃ e : X ≃ₕ U, e.toFun = f :=
  ⟨homotopyEquivOfHomotopyDomination hf φ ψ hdom, rfl⟩

end IsWeakHomotopyEquivalence

/-- When `X` has CW type and `U` is homotopy dominated by a space `Y` of CW type, a continuous map
`f : C(X, U)` is a weak homotopy equivalence if and only if it is the forward map of a homotopy
equivalence `X ≃ₕ U`. -/
theorem isWeakHomotopyEquivalence_iff_exists_homotopyEquiv_of_homotopyDomination
    {X : Type u} [TopologicalSpace X] [TauCeti.CWType X]
    {U : Type v} [TopologicalSpace U]
    {Y : Type w} [TopologicalSpace Y] [TauCeti.CWType Y]
    (f : C(X, U)) (φ : C(U, Y)) (ψ : C(Y, U))
    (hdom : (ψ.comp φ).Homotopic (ContinuousMap.id U)) :
    f.IsWeakHomotopyEquivalence ↔ ∃ e : X ≃ₕ U, e.toFun = f :=
  ⟨fun hf ↦ IsWeakHomotopyEquivalence.exists_homotopyEquiv_of_homotopyDomination hf φ ψ hdom,
    fun ⟨e, he⟩ ↦ he ▸ e.isWeakHomotopyEquivalence⟩

namespace IsWeakHomotopyEquivalence

/-! ### Two-sided homotopy-dominated Whitehead theorem -/

/-- **Whitehead's theorem when both spaces are homotopy dominated by spaces of CW type.** If `U`
is homotopy dominated by `Y` and `V` is homotopy dominated by `Z`, where `Y` and `Z` have CW type,
then any weak homotopy equivalence `f : C(U, V)` is the forward map of a homotopy equivalence
`U ≃ₕ V`. -/
noncomputable def homotopyEquivOfBothHomotopyDomination
    {U : Type u} [TopologicalSpace U]
    {V : Type v} [TopologicalSpace V]
    {Y : Type w} [TopologicalSpace Y] [TauCeti.CWType Y]
    {Z : Type t} [TopologicalSpace Z] [TauCeti.CWType Z]
    {f : C(U, V)} (hf : f.IsWeakHomotopyEquivalence)
    (φU : C(U, Y)) (ψU : C(Y, U)) (hdomU : (ψU.comp φU).Homotopic (ContinuousMap.id U))
    (φV : C(V, Z)) (ψV : C(Z, V)) (hdomV : (ψV.comp φV).Homotopic (ContinuousMap.id V)) :
    U ≃ₕ V :=
  let g :=
    (exists_comp_homotopic_of_homotopyDomination hf φV ψV hdomV (ContinuousMap.id V)).choose
  have hright : (f.comp g).Homotopic (ContinuousMap.id V) :=
    (exists_comp_homotopic_of_homotopyDomination hf φV ψV hdomV (ContinuousMap.id V)).choose_spec
  { toFun := f
    invFun := g
    left_inv := by
      refine homotopic_of_comp_homotopic_of_homotopyDomination hf φU ψU hdomU ?_
      have h := hright.comp (Homotopic.refl f)
      rw [ContinuousMap.comp_assoc, ContinuousMap.id_comp] at h
      rw [ContinuousMap.comp_id]
      exact h
    right_inv := hright }

/-- The forward map of `homotopyEquivOfBothHomotopyDomination` is the original weak homotopy
equivalence `f`. -/
@[simp]
theorem homotopyEquivOfBothHomotopyDomination_toFun
    {U : Type u} [TopologicalSpace U]
    {V : Type v} [TopologicalSpace V]
    {Y : Type w} [TopologicalSpace Y] [TauCeti.CWType Y]
    {Z : Type t} [TopologicalSpace Z] [TauCeti.CWType Z]
    {f : C(U, V)} (hf : f.IsWeakHomotopyEquivalence)
    (φU : C(U, Y)) (ψU : C(Y, U)) (hdomU : (ψU.comp φU).Homotopic (ContinuousMap.id U))
    (φV : C(V, Z)) (ψV : C(Z, V)) (hdomV : (ψV.comp φV).Homotopic (ContinuousMap.id V)) :
    (homotopyEquivOfBothHomotopyDomination hf φU ψU hdomU φV ψV hdomV).toFun = f :=
  (rfl)

/-- Existential form of Whitehead's theorem when both domain and codomain are homotopy dominated by
spaces of CW type. -/
theorem exists_homotopyEquiv_of_bothHomotopyDomination
    {U : Type u} [TopologicalSpace U]
    {V : Type v} [TopologicalSpace V]
    {Y : Type w} [TopologicalSpace Y] [TauCeti.CWType Y]
    {Z : Type t} [TopologicalSpace Z] [TauCeti.CWType Z]
    {f : C(U, V)} (hf : f.IsWeakHomotopyEquivalence)
    (φU : C(U, Y)) (ψU : C(Y, U)) (hdomU : (ψU.comp φU).Homotopic (ContinuousMap.id U))
    (φV : C(V, Z)) (ψV : C(Z, V)) (hdomV : (ψV.comp φV).Homotopic (ContinuousMap.id V)) :
    ∃ e : U ≃ₕ V, e.toFun = f :=
  ⟨homotopyEquivOfBothHomotopyDomination hf φU ψU hdomU φV ψV hdomV, rfl⟩

end IsWeakHomotopyEquivalence

/-- When `U` and `V` are both homotopy dominated by spaces of CW type, a continuous map
`f : C(U, V)` is a weak homotopy equivalence if and only if it is the forward map of a homotopy
equivalence `U ≃ₕ V`. -/
theorem isWeakHomotopyEquivalence_iff_exists_homotopyEquiv_of_bothHomotopyDomination
    {U : Type u} [TopologicalSpace U]
    {V : Type v} [TopologicalSpace V]
    {Y : Type w} [TopologicalSpace Y] [TauCeti.CWType Y]
    {Z : Type t} [TopologicalSpace Z] [TauCeti.CWType Z]
    (f : C(U, V))
    (φU : C(U, Y)) (ψU : C(Y, U)) (hdomU : (ψU.comp φU).Homotopic (ContinuousMap.id U))
    (φV : C(V, Z)) (ψV : C(Z, V)) (hdomV : (ψV.comp φV).Homotopic (ContinuousMap.id V)) :
    f.IsWeakHomotopyEquivalence ↔ ∃ e : U ≃ₕ V, e.toFun = f :=
  ⟨fun hf ↦ IsWeakHomotopyEquivalence.exists_homotopyEquiv_of_bothHomotopyDomination
      hf φU ψU hdomU φV ψV hdomV,
    fun ⟨e, he⟩ ↦ he ▸ e.isWeakHomotopyEquivalence⟩

/-! ### Non-degenerate concrete witness on the unit circle and punctured complex plane -/

/-- Non-degenerate joint-hypothesis witness for
`PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.exists_homotopyEquiv_of_homotopyDomination`:
the unit circle `Circle` is nontrivial, not a subsingleton, non-contractible, and of CW type; the
inclusion `Circle ↪ {z : ℂ | z ≠ 0}` is a weak homotopy equivalence; `{z : ℂ | z ≠ 0}` is
homotopy dominated by `Circle` via radial normalization `z ↦ z / ‖z‖`; and Whitehead's theorem
for CW-dominated codomains produces a homotopy equivalence `Circle ≃ₕ {z : ℂ | z ≠ 0}` extending
the inclusion, confirming that `{z : ℂ | z ≠ 0}` is non-contractible. -/
private theorem puncturedComplexPlane_whiteheadDomination_witness :
    ∃ (f : C(Circle, {z : ℂ | z ≠ 0})) (φ : C({z : ℂ | z ≠ 0}, Circle)),
      (∀ z : Circle, (f z : ℂ) = z) ∧
      (∀ z : {z : ℂ | z ≠ 0}, (φ z : ℂ) = (z : ℂ) / ‖(z : ℂ)‖) ∧
      Nontrivial Circle ∧ ¬ Subsingleton Circle ∧ ¬ ContractibleSpace Circle ∧
      TauCeti.CWType Circle ∧ f.IsWeakHomotopyEquivalence ∧
      (f.comp φ).Homotopic (ContinuousMap.id {z : ℂ | z ≠ 0}) ∧
      (∃ e : Circle ≃ₕ {z : ℂ | z ≠ 0}, e.toFun = f) ∧
      ¬ ContractibleSpace {z : ℂ | z ≠ 0} := by
  let _ : TauCeti.CWType Circle := (TauCeti.sphereCircleHomeomorph (0 : ℂ) one_pos).symm.cwType
  let f : C(Circle, {z : ℂ | z ≠ 0}) :=
    ⟨fun z ↦ ⟨(z : ℂ), z.coe_ne_zero⟩, continuous_subtypeVal.subtype_mk _⟩
  let φ : C({z : ℂ | z ≠ 0}, Circle) :=
    ⟨fun z ↦ ⟨(z : ℂ) / ‖(z : ℂ)‖, mem_sphere_zero_iff_norm.mpr (by
        have hz : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr z.property
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hz])⟩,
      (continuous_subtypeVal.div
        (Complex.continuous_ofReal.comp continuous_subtypeVal.norm)
        fun z ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property)).subtype_mk _⟩
  have hf_apply (z : Circle) : (f z : ℂ) = z := rfl
  have hφ_apply (z : {z : ℂ | z ≠ 0}) : (φ z : ℂ) = (z : ℂ) / ‖(z : ℂ)‖ := rfl
  have hleft : (φ.comp f).Homotopic (ContinuousMap.id Circle) := by
    have hcomp : φ.comp f = ContinuousMap.id Circle := by
      ext z
      rw [ContinuousMap.comp_apply, ContinuousMap.id_apply, hφ_apply, hf_apply, Circle.norm_coe,
        Complex.ofReal_one, div_one]
    rw [hcomp]
  have hdom : (f.comp φ).Homotopic (ContinuousMap.id {z : ℂ | z ≠ 0}) := by
    refine ⟨{
      toFun p :=
        ⟨((1 - (p.1 : ℝ)) / ‖(p.2 : ℂ)‖ + (p.1 : ℝ)) • (p.2 : ℂ), by
          have hc : 0 < (1 - (p.1 : ℝ)) / ‖(p.2 : ℂ)‖ + (p.1 : ℝ) := by
            rcases eq_or_lt_of_le p.1.property.2 with h | h
            · rw [h]
              norm_num
            · have hpos : 0 < (1 - (p.1 : ℝ)) / ‖(p.2 : ℂ)‖ :=
                div_pos (sub_pos.mpr h) (norm_pos_iff.mpr p.2.property)
              linarith [p.1.property.1]
          exact smul_ne_zero hc.ne' p.2.property⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have ht : Continuous fun p : I × {z : ℂ | z ≠ 0} ↦ (p.1 : ℝ) :=
          continuous_subtypeVal.comp continuous_fst
        have hz : Continuous fun p : I × {z : ℂ | z ≠ 0} ↦ (p.2 : ℂ) :=
          continuous_subtypeVal.comp continuous_snd
        have hnorm : Continuous fun p : I × {z : ℂ | z ≠ 0} ↦ ‖(p.2 : ℂ)‖ := hz.norm
        have hcoeff : Continuous fun p : I × {z : ℂ | z ≠ 0} ↦
            (1 - (p.1 : ℝ)) / ‖(p.2 : ℂ)‖ + (p.1 : ℝ) :=
          ((continuous_const.sub ht).div hnorm fun p ↦ norm_ne_zero_iff.mpr p.2.property).add ht
        exact hcoeff.smul hz
      map_zero_left z := by
        ext
        rw [ContinuousMap.comp_apply, hf_apply, hφ_apply]
        simp [Complex.real_smul, div_eq_inv_mul]
      map_one_left z := by
        ext
        simp }⟩
  let he₀ : Circle ≃ₕ {z : ℂ | z ≠ 0} :=
    { toFun := f
      invFun := φ
      left_inv := hleft
      right_inv := hdom }
  have hf : f.IsWeakHomotopyEquivalence := he₀.isWeakHomotopyEquivalence
  have he : ∃ e : Circle ≃ₕ {z : ℂ | z ≠ 0}, e.toFun = f :=
    IsWeakHomotopyEquivalence.exists_homotopyEquiv_of_homotopyDomination hf φ f hdom
  have hnt : Nontrivial Circle := ⟨-1, 1, Circle.neg_ne_self 1⟩
  have hns : ¬ Subsingleton Circle := not_subsingleton_iff_nontrivial.mpr hnt
  have hncU : ¬ ContractibleSpace {z : ℂ | z ≠ 0} := fun _ ↦
    Circle.not_contractibleSpace he.choose.contractibleSpace
  exact ⟨f, φ, hf_apply, hφ_apply, hnt, hns, Circle.not_contractibleSpace, inferInstance,
    hf, hdom, he, hncU⟩

end PaperLib.ContinuousMap

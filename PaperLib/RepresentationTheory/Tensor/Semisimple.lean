module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic
public import TauCeti.RepresentationTheory.Tensor.Power

import PaperLib.RepresentationTheory.Rep.FiniteIndexSemisimple
import PaperLib.RepresentationTheory.Tensor.Power
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.RepresentationTheory.Maschke
import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.Reductive.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Faithful
import TauCeti.Algebra.Coalgebra.Subcomodule.PointSeparation
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.RepresentationTheory.BaseChange.Semisimple
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Chevalley's Theorem: Semisimplicity of Base Changes, Tensor Products, and Exterior Powers

This module establishes base-change descent of semisimplicity for linear representations and
Chevalley's theorem on semisimplicity of tensor products, finite indexed tensor products, tensor
powers, and exterior powers of finite-dimensional semisimple group representations over fields of
characteristic zero:

1. **Base change and descent of semisimplicity**:
   - **Faithful-retraction descent** (`Representation.isSemisimpleRepresentation_of_baseChange`):
     over any field extension `K / k` and any monoid `G` on an arbitrary (possibly
     infinite-dimensional) `k`-vector space `V`, if `ρ.baseChange K` is semisimple then `ρ` is
     semisimple, proved by contracting a `G`-equivariant projection on `K ⊗[k] V` against a
     `k`-linear functional `r : K →ₗ[k] k` with `r 1 = 1`.
   - **Perfect-field ascent** (`Representation.IsSemisimpleRepresentation.baseChange`): dot-notation
     form of `Representation.isSemisimpleRepresentation_baseChange` from `TauCeti`.
2. **Chevalley's theorem in characteristic zero**:
   - For any characteristic-zero field `k`, arbitrary group `G`, and finite-dimensional semisimple
     representations `ρ` and `σ`, the tensor product `ρ.tprod σ` is semisimple
     (`Representation.IsSemisimpleRepresentation.tprod`). Over an algebraically closed field on
     `Fin n → k`, the proof passes to the reduced Zariski closure `Q` of the image of `G` in `GL_n`,
     shows that the identity component `Q⁰` is reductive via triviality of its unipotent radical
     (`FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_augmentation_of_isFaithful`),
     applies complete reducibility for reductive groups
     (`TauCeti.Comodule.isCompletelyReducible_of_reductive`) to `(Fin n → k) ⊗ (Fin n → k)`, lifts
     across the finite component group `Q(k) / Q⁰(k)` via coset averaging, and uses point separation
     of the vanishing ideal to recover `G`-invariant complements; general carriers, general pairs
     `(ρ, σ)`, and arbitrary characteristic-zero base fields then follow via coordinate transport,
     direct-sum projection, and base-change descent.
   - Consequently, finite indexed tensor products (`IsSemisimpleRepresentation.piTensorProduct`),
     tensor powers (`IsSemisimpleRepresentation.tensorPower`), and exterior powers
     (`IsSemisimpleRepresentation.exteriorPower`,
     `IsIrreducible.isSemisimpleRepresentation_exteriorPower`) of finite-dimensional semisimple
     (or irreducible) representations over characteristic-zero fields are semisimple.
3. **Concrete witnesses and characteristic-`2` sharpness**:
   - A nontrivial `3`-dimensional cyclic-shift representation of the infinite group
     `Multiplicative ℤ` over `ℚ` whose exterior square is semisimple.
   - The `2`-dimensional standard irreducible representation of `Equiv.Perm (Fin 3)` over `ZMod 2`,
     which is irreducible (hence semisimple) while its tensor square is not semisimple, witnessing
     sharpness of the characteristic-zero hypothesis.

## Main declarations

- `Representation.isSemisimpleRepresentation_of_baseChange`,
  `Representation.IsSemisimpleRepresentation.baseChange`
- `Representation.IsSemisimpleRepresentation.tprod`,
  `Representation.IsSemisimpleRepresentation.piTensorProduct`,
  `Representation.IsSemisimpleRepresentation.tensorPower`,
  `Representation.IsSemisimpleRepresentation.exteriorPower`,
  `Representation.IsIrreducible.isSemisimpleRepresentation_exteriorPower`
- `Representation.cyclicShiftRatRep`, `Representation.cyclicShiftRatRep_ne_trivial`,
  `Representation.isSemisimpleRepresentation_cyclicShiftRatRep`,
  `Representation.isSemisimpleRepresentation_cyclicShiftRatRep_exteriorPower_two`
- `Representation.stdS3Mod2Space`, `Representation.stdS3Mod2Rep`,
  `Representation.isIrreducible_stdS3Mod2Rep`,
  `Representation.isSemisimpleRepresentation_stdS3Mod2Rep`,
  `Representation.not_isSemisimpleRepresentation_stdS3Mod2Rep_tprod`

## References

* Hongsheng Hu, *On exterior powers of reflection representations, II*, arXiv:2401.08215 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix MonoidAlgebra TensorProduct

namespace Representation

/-! ### Base change and descent of semisimplicity -/

section BaseChangeDescent

variable {k K G V : Type*} [Field k] [Field K] [Algebra k K]
  [Monoid G] [AddCommGroup V] [Module k V]

private noncomputable def baseChangeSubrep (ρ : Representation k G V)
    (S : Subrepresentation ρ) : Subrepresentation (ρ.baseChange K) where
  toSubmodule := S.toSubmodule.baseChange K
  apply_mem_toSubmodule g x hx := by
    rw [Submodule.baseChange_eq_span] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨v, hv, rfl⟩
      rw [baseChange_apply, _root_.TensorProduct.mk_apply, LinearMap.baseChange_tmul]
      exact Submodule.subset_span ⟨ρ g v, S.apply_mem_toSubmodule g hv, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ a hy

private theorem lid_rTensor_mem_of_mem_baseChange (S : Submodule k V) (r : K →ₗ[k] k)
    {x : K ⊗[k] V} (hx : x ∈ S.baseChange K) :
    _root_.TensorProduct.lid k V (r.rTensor V x) ∈ S := by
  have hx' : r.rTensor V x ∈ S.baseChange k := by
    rw [LinearMap.rTensor_def]
    simpa [Submodule.map_id] using Submodule.map_mem_baseChange S r LinearMap.id hx
  obtain ⟨y, hy_eq⟩ := hx'
  rw [← hy_eq]
  clear hy_eq
  induction y using _root_.TensorProduct.inductionOn with
  | tmul c s =>
    simp only [LinearMap.baseChange_tmul, Submodule.coe_subtype, _root_.TensorProduct.lid_tmul]
    exact S.smul_mem c s.property
  | add y z hy hz =>
    simp only [map_add]
    exact S.add_mem hy hz

private theorem lid_rTensor_baseChange_comm (f : V →ₗ[k] V) (r : K →ₗ[k] k) (z : K ⊗[k] V) :
    _root_.TensorProduct.lid k V (r.rTensor V (f.baseChange K z)) =
      f (_root_.TensorProduct.lid k V (r.rTensor V z)) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul c v => simp
  | add y z hy hz => simp only [map_add, hy, hz]

/-- **Descent of semisimplicity under field extension**: if the base change `ρ.baseChange K` to a
field extension `K / k` is semisimple, then `ρ` is already semisimple over `k` (with no
finite-dimensionality assumption on `V` and no group-inverse assumption on `G`). -/
theorem isSemisimpleRepresentation_of_baseChange (ρ : Representation k G V)
    (h : (ρ.baseChange K).IsSemisimpleRepresentation) :
    ρ.IsSemisimpleRepresentation := by
  have h1 : ∃ f : Module.Dual k K, f 1 ≠ 0 := by
    by_contra hf
    push Not at hf
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff k (1 : K)).mp hf)
  obtain ⟨f₀, hf₀⟩ := h1
  let r : K →ₗ[k] k := (f₀ 1)⁻¹ • f₀
  have hr1 : r 1 = 1 := by simp [r, inv_mul_cancel₀ hf₀]
  refine ⟨fun S ↦ ?_⟩
  let SK : Subrepresentation (ρ.baseChange K) := baseChangeSubrep (K := K) ρ S
  let _ : ComplementedLattice (Subrepresentation (ρ.baseChange K)) := h
  obtain ⟨TK, hTK⟩ := exists_isCompl SK
  have hcompl : IsCompl SK.toSubmodule TK.toSubmodule :=
    Subrepresentation.isCompl_toSubmodule.mpr hTK
  let p : K ⊗[k] V →ₗ[K] K ⊗[k] V := SK.toSubmodule.projection TK.toSubmodule hcompl
  have hp_mem : ∀ z, p z ∈ SK.toSubmodule := fun z ↦ Submodule.projection_apply_mem hcompl z
  have hp_fix : ∀ z ∈ SK.toSubmodule, p z = z :=
    fun _ hz ↦ Submodule.projection_apply_of_mem_left hcompl hz
  have hp_zero : ∀ z ∈ TK.toSubmodule, p z = 0 :=
    fun _ hz ↦ Submodule.projection_apply_of_mem_right hcompl hz
  have hp_comm : ∀ (g : G) (z : K ⊗[k] V),
      ρ.baseChange K g (p z) = p (ρ.baseChange K g z) := fun g z ↦ by
    have hz : z ∈ SK.toSubmodule ⊔ TK.toSubmodule := hcompl.codisjoint.eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
    rw [map_add, hp_fix a ha, hp_zero b hb, add_zero, map_add, map_add,
      hp_fix _ (SK.apply_mem_toSubmodule g ha), hp_zero _ (TK.apply_mem_toSubmodule g hb), add_zero]
  let q : V →ₗ[k] V :=
    (_root_.TensorProduct.lid k V).toLinearMap ∘ₗ r.rTensor V ∘ₗ p.restrictScalars k ∘ₗ
      _root_.TensorProduct.mk k K V 1
  have hq_apply (v : V) : q v = _root_.TensorProduct.lid k V (r.rTensor V (p (1 ⊗ₜ[k] v))) := rfl
  have hq_comm (g : G) (v : V) : ρ g (q v) = q (ρ g v) := by
    rw [hq_apply, hq_apply, ← lid_rTensor_baseChange_comm (ρ g) r, ← baseChange_apply,
      hp_comm g (1 ⊗ₜ[k] v), baseChange_apply, LinearMap.baseChange_tmul]
  have hq_mem (v : V) : q v ∈ S :=
    lid_rTensor_mem_of_mem_baseChange S.toSubmodule r (hp_mem (1 ⊗ₜ[k] v))
  have hq_fix {v : V} (hv : v ∈ S) : q v = v := by
    rw [hq_apply, hp_fix (1 ⊗ₜ[k] v) (Submodule.tmul_mem_baseChange_of_mem (1 : K) hv),
      LinearMap.rTensor_tmul, hr1, _root_.TensorProduct.lid_tmul, one_smul]
  let T : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker q
      apply_mem_toSubmodule := fun g v hv ↦ by
        rw [LinearMap.mem_ker, ← hq_comm, LinearMap.mem_ker.mp hv, map_zero] }
  refine ⟨T, Subrepresentation.isCompl_toSubmodule.mp <| isCompl_iff.mpr ⟨?_, ?_⟩⟩
  · rw [disjoint_iff, eq_bot_iff]
    rintro v ⟨hvS, hvT⟩
    rw [Submodule.mem_bot, ← hq_fix hvS]
    exact LinearMap.mem_ker.mp hvT
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hv : v = q v + (v - q v) := by abel
    rw [hv]
    refine Submodule.add_mem_sup (hq_mem v) ?_
    rw [LinearMap.mem_ker, map_sub, hq_fix (hq_mem v), sub_self]

end BaseChangeDescent

section BaseChangeAscent

variable {k K G V : Type*} [Field k] [PerfectField k] [Field K] [Algebra k K]
  [Monoid G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- **Ascent of semisimplicity under field extension over a perfect field**: if `k` is a perfect
field (in particular of characteristic zero) and `ρ` is a finite-dimensional semisimple
representation of a monoid `G` over `k`, then its scalar extension `ρ.baseChange K` to any field
extension `K / k` is semisimple. -/
theorem IsSemisimpleRepresentation.baseChange {ρ : Representation k G V}
    (hρ : ρ.IsSemisimpleRepresentation) :
    (ρ.baseChange K).IsSemisimpleRepresentation := by
  have _ := hρ
  exact Representation.isSemisimpleRepresentation_baseChange K ρ

end BaseChangeAscent

/-! ### Chevalley's theorem over algebraically closed fields of characteristic zero -/

section ChevalleyAlgClosed

open CategoryTheory WithConv TauCeti

universe u v

private theorem subcomodule_of_forall_liftQuotientPoint_stable
    {k : Type u} [Field k]
    {H : Type u} [CommRing H] [HopfAlgebra k H]
    (S : Subgroup (WithConv (H →ₐ[k] k)))
    {M : Type*} [AddCommGroup M] [Module k M]
    [Comodule k (_root_.CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H)
      (HopfIdeal.vanishingIdeal S)) M]
    (N : Submodule k M)
    (hN : ∀ (s : S) {m : M}, m ∈ N →
      Comodule.basePointsRepresentation
          (H := _root_.CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H)
            (HopfIdeal.vanishingIdeal S)) M
          (TauCeti.CommHopfAlgCat.liftQuotientPoint (_root_.CommHopfAlgCat.of k H)
            (HopfIdeal.vanishingIdeal S) (CommAlgCat.of k k) s.val
            (fun y hy ↦ (HopfIdeal.mem_vanishingIdeal S y).mp hy s)) m ∈ N) :
    ∃ N' : Subcomodule k (_root_.CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H)
        (HopfIdeal.vanishingIdeal S)) M,
      N'.toSubmodule = N := by
  refine ⟨Subcomodule.ofSubmodule N fun m hm ↦ ?_, rfl⟩
  rw [N.coact_mem_range_iff_forall_matrixCoefficient_eq_zero]
  intro ψ
  apply HopfIdeal.eq_zero_of_forall_liftQuotientPoint_apply_eq_zero S
  intro s
  rw [Comodule.apply_matrixCoefficient, LinearMap.comp_apply, N.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero N).mpr (hN s hm), map_zero]

private theorem subcomodule_of_basePointsRepresentation_stable
    {k : Type u} [Field k] [IsAlgClosed k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsReduced H]
    {M : Type*} [AddCommGroup M] [Module k M] [Comodule k H M]
    (N : Submodule k M)
    (hN : ∀ (g : WithConv (H →ₐ[k] k)) {m : M}, m ∈ N →
      Comodule.basePointsRepresentation (H := H) M g m ∈ N) :
    ∃ N' : Subcomodule k H M, N'.toSubmodule = N := by
  have hstable : ∀ (g : H →ₐ[k] k) {m : M}, m ∈ N →
      Comodule.endOfPoint M g (1 ⊗ₜ[k] m) ∈ N.baseChange k := fun g m hm ↦ by
    have heq : Comodule.endOfPoint M g (1 ⊗ₜ[k] m) =
        1 ⊗ₜ[k] Comodule.basePointsRepresentation (H := H) M (toConv g) m := by
      simpa only [Comodule.endOfPoint_tmul, one_smul, ofConv_toConv] using
        Comodule.endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation (toConv g) m
    rw [heq]
    exact Submodule.tmul_mem_baseChange_of_mem (1 : k) (hN (toConv g) hm)
  exact ⟨Subcomodule.ofEndOfPointStable (K := k) N hstable,
    Subcomodule.ofEndOfPointStable_toSubmodule N hstable⟩

private theorem isSemisimpleRepresentation_basePoints_iff_isCompletelyReducible
    {k : Type u} [Field k] [IsAlgClosed k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsReduced H]
    (M : Type*) [AddCommGroup M] [Module k M] [Comodule k H M] :
    IsSemisimpleRepresentation (Comodule.basePointsRepresentation (R := k) (H := H) M) ↔
      Comodule.IsCompletelyReducible k H M := by
  constructor
  · intro hss
    refine Comodule.IsCompletelyReducible.of_exists_isCompl fun W ↦ ?_
    let W_rep : Subrepresentation (Comodule.basePointsRepresentation (R := k) (H := H) M) :=
      { toSubmodule := W.toSubmodule
        apply_mem_toSubmodule := fun g v hv ↦ Comodule.basePointsRepresentation_mem W g hv }
    let _ : ComplementedLattice
        (Subrepresentation (Comodule.basePointsRepresentation (R := k) (H := H) M)) := hss
    obtain ⟨U_rep, hU_rep⟩ := exists_isCompl W_rep
    obtain ⟨U, hU⟩ := subcomodule_of_basePointsRepresentation_stable (H := H)
      U_rep.toSubmodule fun g m hm ↦ U_rep.apply_mem_toSubmodule g hm
    refine ⟨U, ?_⟩
    rw [hU]
    exact Subrepresentation.isCompl_toSubmodule.mpr hU_rep
  · intro hcr
    refine ⟨fun W ↦ ?_⟩
    obtain ⟨W_com, hW_com⟩ := subcomodule_of_basePointsRepresentation_stable (H := H)
      W.toSubmodule fun g m hm ↦ W.apply_mem_toSubmodule g hm
    obtain ⟨U_com, hU_com⟩ := hcr.exists_isCompl W_com
    let U : Subrepresentation (Comodule.basePointsRepresentation (R := k) (H := H) M) :=
      { toSubmodule := U_com.toSubmodule
        apply_mem_toSubmodule := fun g m hm ↦ Comodule.basePointsRepresentation_mem U_com g hm }
    refine ⟨U, Subrepresentation.isCompl_toSubmodule.mp ?_⟩
    rw [← hW_com]
    exact hU_com

private theorem isSemisimpleRepresentation_basePoints_tensor_of_faithful
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    (Q : FiniteTypeCommHopfAlgCat.{u, u} k)
    (M : Type u) [AddCommGroup M] [Module k M] [FiniteDimensional k M] [Comodule k Q M]
    (hfaith : Comodule.IsFaithful (k := k) (H := Q) (V := M))
    (hQ_ss : IsSemisimpleRepresentation (Comodule.basePointsRepresentation (R := k) (H := Q) M)) :
    let _ := Comodule.tensor k Q M M
    IsSemisimpleRepresentation
      (Comodule.basePointsRepresentation (R := k) (H := Q) (M ⊗[k] M)) := by
  let J : HopfIdeal k Q := HopfAlgebra.identityComponentHopfIdeal (k := k) (H := Q)
  let Q₀ : FiniteTypeCommHopfAlgCat.{u, u} k := FiniteTypeCommHopfAlgCat.identityComponent Q
  let q₀ : Q →ₐc[k] Q₀ :=
    FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.mkQuotient Q J)
  have hq₀_surj : Function.Surjective q₀ := _root_.CommHopfAlgCat.mkQuotient_surjective Q.obj J
  let cQ₀ : Comodule k Q₀ M := Comodule.Corestrict q₀.toCoalgHom
  have hfaith₀ : (let _ := cQ₀; Comodule.IsFaithful (k := k) (H := Q₀) (V := M)) :=
    Comodule.isFaithful_corestrict_of_surjective q₀ hq₀_surj hfaith
  let N : Subgroup (WithConv (Q →ₐ[k] k)) :=
    TauCeti.CommHopfAlgCat.quotientPointsSubgroup Q.obj J (CommAlgCat.of k k)
  have hN_normal : N.Normal :=
    TauCeti.CommHopfAlgCat.quotientPointsSubgroup_normal Q.obj J
      (FiniteTypeCommHopfAlgCat.isNormal_identityComponentHopfIdeal Q) (CommAlgCat.of k k)
  let ι₀ : WithConv (Q₀ →ₐ[k] k) →* WithConv (Q →ₐ[k] k) :=
    (TauCeti.CommHopfAlgCat.quotientPointsHom Q.obj J (CommAlgCat.of k k)).hom
  have hι₀_inj : Function.Injective ι₀ :=
    TauCeti.CommHopfAlgCat.quotientPointsHom_injective Q.obj J (CommAlgCat.of k k)
  let e₀ : WithConv (Q₀ →ₐ[k] k) ≃* N :=
    MulEquiv.ofBijective ι₀.rangeRestrict
      ⟨fun _ _ h ↦ hι₀_inj (congrArg Subtype.val h), ι₀.rangeRestrict_surjective⟩
  have he₀_coe (g : WithConv (Q₀ →ₐ[k] k)) : (e₀ g : WithConv (Q →ₐ[k] k)) = ι₀ g := rfl
  have hι₀_eq_mapDomain (g : WithConv (Q₀ →ₐ[k] k)) : ι₀ g = BialgHom.mapDomain q₀ g := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro x
    rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply]
    exact TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply Q.obj J (CommAlgCat.of k k) g x
  have hQ₀_eq_Q (g : WithConv (Q₀ →ₐ[k] k)) :
      (let _ := cQ₀; Comodule.basePointsRepresentation (R := k) (H := Q₀) M g) =
        Comodule.basePointsRepresentation (R := k) (H := Q) M (ι₀ g) := by
    let _ := cQ₀
    dsimp only
    rw [Comodule.basePointsRepresentation_corestrict q₀, hι₀_eq_mapDomain]
  have hQ₀_ss : (let _ := cQ₀;
      IsSemisimpleRepresentation (Comodule.basePointsRepresentation (R := k) (H := Q₀) M)) := by
    let _ := cQ₀
    dsimp only
    have hcomp : Comodule.basePointsRepresentation (R := k) (H := Q₀) M =
        ((Comodule.basePointsRepresentation (R := k) (H := Q) M).comp N.subtype).comp
          (e₀ : WithConv (Q₀ →ₐ[k] k) →* N) := by
      apply MonoidHom.ext; intro g; apply LinearMap.ext; intro v
      simpa [he₀_coe] using LinearMap.congr_fun (hQ₀_eq_Q g) v
    rw [hcomp, isSemisimpleRepresentation_comp_mulEquiv_iff]
    exact isSemisimpleRepresentation_comp_subtype_of_normal
      (Comodule.basePointsRepresentation (R := k) (H := Q) M) N
  have _ : IsReduced Q₀ := HopfAlgebra.isReduced_of_charZero k Q₀
  have hcr₀ : (let _ := cQ₀; Comodule.IsCompletelyReducible k Q₀ M) := by
    let _ := cQ₀
    exact (isSemisimpleRepresentation_basePoints_iff_isCompletelyReducible M).mp hQ₀_ss
  have hrad : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal Q₀ =
      HopfIdeal.augmentation k Q₀ := by
    let _ := cQ₀
    exact FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_augmentation_of_isFaithful
      k Q₀ M hcr₀ hfaith₀
  have hred : reductiveCommHopfAlgProperty k Q₀ := by
    have _ : PerfectField k := PerfectField.ofCharZero
    rw [reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation]
    exact ⟨(smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k Q₀.obj),
      FiniteTypeCommHopfAlgCat.geometricallyConnected_identityComponent Q, hrad⟩
  let cQ₀_t : Comodule k Q₀ (M ⊗[k] M) := let _ := cQ₀; Comodule.tensor k Q₀ M M
  have hQ₀_t_ss : (let _ := cQ₀_t;
      IsSemisimpleRepresentation
        (Comodule.basePointsRepresentation (R := k) (H := Q₀) (M ⊗[k] M))) := by
    let _ := cQ₀_t
    exact (isSemisimpleRepresentation_basePoints_iff_isCompletelyReducible (M ⊗[k] M)).mpr
      (Comodule.isCompletelyReducible_of_reductive hred)
  let cQ_t : Comodule k Q (M ⊗[k] M) := Comodule.tensor k Q M M
  have hQ₀_t_eq_Q_t (g : WithConv (Q₀ →ₐ[k] k)) :
      (let _ := cQ₀_t; Comodule.basePointsRepresentation (R := k) (H := Q₀) (M ⊗[k] M) g) =
        (let _ := cQ_t; Comodule.basePointsRepresentation (R := k) (H := Q) (M ⊗[k] M) (ι₀ g)) := by
    refine _root_.TensorProduct.ext' fun v w ↦ ?_
    have h1 := (let _ := cQ₀;
      Comodule.basePointsRepresentation_tensor_tmul (H := Q₀) (V := M) (W := M) g v w)
    have h2 := Comodule.basePointsRepresentation_tensor_tmul (H := Q) (V := M) (W := M) (ι₀ g) v w
    change (let _ := cQ₀_t;
        Comodule.basePointsRepresentation (R := k) (H := Q₀) (M ⊗[k] M) g (v ⊗ₜ[k] w)) =
      (let _ := cQ_t;
        Comodule.basePointsRepresentation (R := k) (H := Q) (M ⊗[k] M) (ι₀ g) (v ⊗ₜ[k] w))
    rw [h1, h2, hQ₀_eq_Q g]
  have hN_finIdx : N.FiniteIndex := by
    have _ : Finite (WithConv (Q →ₐ[k] k) ⧸ N) :=
      FiniteTypeCommHopfAlgCat.instFiniteComponentGroupPoints Q
    exact N.finiteIndex_of_finite_quotient
  let _ := cQ_t
  have hN_ss : IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := Q) (M ⊗[k] M)).comp N.subtype) := by
    have hcomp : (let _ := cQ₀_t;
          Comodule.basePointsRepresentation (R := k) (H := Q₀) (M ⊗[k] M)) =
        ((Comodule.basePointsRepresentation (R := k) (H := Q) (M ⊗[k] M)).comp N.subtype).comp
          (e₀ : WithConv (Q₀ →ₐ[k] k) →* N) := by
      apply MonoidHom.ext; intro g; apply LinearMap.ext; intro z
      simpa [he₀_coe] using LinearMap.congr_fun (hQ₀_t_eq_Q_t g) z
    rw [← isSemisimpleRepresentation_comp_mulEquiv_iff e₀, ← hcomp]
    exact hQ₀_t_ss
  exact isSemisimpleRepresentation_of_comp_subtype_of_finiteIndex
    (Comodule.basePointsRepresentation (R := k) (H := Q) (M ⊗[k] M)) N hN_ss

private theorem isSemisimpleRepresentation_tprod_self_fin
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {G : Type v} [Group G] {n : ℕ}
    (ρ : Representation k G (Fin n → k)) [ρ.IsSemisimpleRepresentation] :
    (ρ.tprod ρ).IsSemisimpleRepresentation := by
  let H := GeneralLinear.coordinateHopfAlgebra k n
  let Hft : FiniteTypeCommHopfAlgCat.{u, u} k :=
    ⟨_root_.CommHopfAlgCat.of k H, (finiteTypeCommHopfAlgProperty_iff _).mpr inferInstance⟩
  let toGL : G →* Matrix.GeneralLinearGroup (Fin n) k :=
    (Units.map (LinearMap.toMatrixAlgEquiv' (R := k) (n := Fin n)).toMonoidHom).comp ρ.asGroupHom
  let φ : G →* WithConv (H →ₐ[k] k) :=
    (GeneralLinear.pointsMulEquiv (R := k) (A := k) n).symm.toMonoidHom.comp toGL
  have hφ_mulVec (g : G) (v : Fin n → k) :
      (GeneralLinear.pointToGeneralLinear n (φ g) : Matrix (Fin n) (Fin n) k) *ᵥ v = ρ g v := by
    have hφg : φ g = GeneralLinear.generalLinearToPoint (R := k) n (toGL g) := by
      simp [φ]
    rw [hφg, GeneralLinear.pointToGeneralLinear_generalLinearToPoint]
    change (LinearMap.toMatrixAlgEquiv' (ρ g)) *ᵥ v = ρ g v
    exact LinearMap.toMatrix'_mulVec (ρ g) v
  let S : Subgroup (WithConv (H →ₐ[k] k)) := φ.range
  let I : HopfIdeal k H := HopfIdeal.vanishingIdeal S
  let Q : FiniteTypeCommHopfAlgCat.{u, u} k := FiniteTypeCommHopfAlgCat.quotient Hft I
  let π : H →ₐc[k] Q :=
    FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.mkQuotient Hft I)
  have hπ_surj : Function.Surjective π := _root_.CommHopfAlgCat.mkQuotient_surjective Hft.obj I
  let liftPt (s : S) : WithConv (Q →ₐ[k] k) :=
    TauCeti.CommHopfAlgCat.liftQuotientPoint Hft.obj I (CommAlgCat.of k k) s.val
      (fun y hy ↦ (HopfIdeal.mem_vanishingIdeal S y).mp hy s)
  have hmapDomain_liftPt (s : S) : BialgHom.mapDomain π (liftPt s) = s.val := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro x
    rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply]
    change (liftPt s).ofConv (Ideal.Quotient.mk I.toIdeal x) = s.val.ofConv x
    exact TauCeti.CommHopfAlgCat.liftQuotientPoint_mk Hft.obj I (CommAlgCat.of k k) s.val
      (fun y hy ↦ (HopfIdeal.mem_vanishingIdeal S y).mp hy s) x
  let cQ : Comodule k Q (Fin n → k) := GeneralLinear.corestrictStandardComodule k n π
  have hfaith : (let _ := cQ; Comodule.IsFaithful (k := k) (H := Q) (V := Fin n → k)) :=
    GeneralLinear.isFaithful_corestrictStandardComodule k n π hπ_surj
  have hQ_action (g : G) (v : Fin n → k) :
      (let _ := cQ; Comodule.basePointsRepresentation (R := k) (H := Q) (Fin n → k)
        (liftPt ⟨φ g, ⟨g, rfl⟩⟩) v) = ρ g v := by
    let _ := GeneralLinear.standardComodule k n
    let _ := cQ
    dsimp only
    rw [Comodule.basePointsRepresentation_corestrict π, hmapDomain_liftPt,
      GeneralLinear.basePointsRepresentation_eq_mulVec, hφ_mulVec]
  have hQ_ss : (let _ := cQ;
      IsSemisimpleRepresentation
        (Comodule.basePointsRepresentation (R := k) (H := Q) (Fin n → k))) := by
    let _ := cQ
    refine ⟨fun W ↦ ?_⟩
    let W_G : Subrepresentation ρ :=
      { toSubmodule := W.toSubmodule
        apply_mem_toSubmodule := fun g v hv ↦ by
          rw [← hQ_action g v]
          exact W.apply_mem_toSubmodule (liftPt ⟨φ g, ⟨g, rfl⟩⟩) hv }
    obtain ⟨U_G, hU_G⟩ := exists_isCompl W_G
    obtain ⟨U_Q, hU_Q_eq⟩ := subcomodule_of_forall_liftQuotientPoint_stable (H := H) S
      U_G.toSubmodule fun s m hm ↦ by
        rcases s.property with ⟨g, hg⟩
        have hs : s = ⟨φ g, ⟨g, rfl⟩⟩ := Subtype.ext hg.symm
        rw [hs, hQ_action g m]
        exact U_G.apply_mem_toSubmodule g hm
    let U : Subrepresentation
        (Comodule.basePointsRepresentation (R := k) (H := Q) (Fin n → k)) :=
      { toSubmodule := U_Q.toSubmodule
        apply_mem_toSubmodule := fun q m hm ↦ Comodule.basePointsRepresentation_mem U_Q q hm }
    refine ⟨U, Subrepresentation.isCompl_toSubmodule.mp ?_⟩
    rw [show U.toSubmodule = U_G.toSubmodule from hU_Q_eq]
    exact Subrepresentation.isCompl_toSubmodule.mpr hU_G
  let V₂ := (Fin n → k) ⊗[k] (Fin n → k)
  let cQ_t : Comodule k Q V₂ := let _ := cQ; Comodule.tensor k Q (Fin n → k) (Fin n → k)
  have hQ_t_ss : (let _ := cQ_t;
      IsSemisimpleRepresentation (Comodule.basePointsRepresentation (R := k) (H := Q) V₂)) := by
    let _ := cQ
    exact isSemisimpleRepresentation_basePoints_tensor_of_faithful Q (Fin n → k) hfaith hQ_ss
  have hQ_t_action (g : G) :
      (let _ := cQ_t; Comodule.basePointsRepresentation (R := k) (H := Q) V₂
        (liftPt ⟨φ g, ⟨g, rfl⟩⟩)) = (ρ.tprod ρ) g := by
    refine _root_.TensorProduct.ext' fun v w ↦ ?_
    have h1 := (let _ := cQ; Comodule.basePointsRepresentation_tensor_tmul (H := Q)
      (V := Fin n → k) (W := Fin n → k) (liftPt ⟨φ g, ⟨g, rfl⟩⟩) v w)
    change (let _ := cQ_t; Comodule.basePointsRepresentation (R := k) (H := Q) V₂
      (liftPt ⟨φ g, ⟨g, rfl⟩⟩) (v ⊗ₜ[k] w)) = (ρ.tprod ρ) g (v ⊗ₜ[k] w)
    rw [h1, hQ_action g v, hQ_action g w, tprod_apply, _root_.TensorProduct.map_tmul]
  let _ := cQ_t
  refine ⟨fun W ↦ ?_⟩
  obtain ⟨W_com, hW_com⟩ := subcomodule_of_forall_liftQuotientPoint_stable (H := H) S
    W.toSubmodule fun s m hm ↦ by
      rcases s.property with ⟨g, hg⟩
      have hs : s = ⟨φ g, ⟨g, rfl⟩⟩ := Subtype.ext hg.symm
      rw [hs, hQ_t_action g]
      exact W.apply_mem_toSubmodule g hm
  let W_Q : Subrepresentation (Comodule.basePointsRepresentation (R := k) (H := Q) V₂) :=
    { toSubmodule := W_com.toSubmodule
      apply_mem_toSubmodule := fun q m hm ↦ Comodule.basePointsRepresentation_mem W_com q hm }
  let _ : ComplementedLattice
      (Subrepresentation (Comodule.basePointsRepresentation (R := k) (H := Q) V₂)) := hQ_t_ss
  obtain ⟨U_Q, hU_Q⟩ := exists_isCompl W_Q
  let U : Subrepresentation (ρ.tprod ρ) :=
    { toSubmodule := U_Q.toSubmodule
      apply_mem_toSubmodule := fun g m hm ↦ by
        rw [← hQ_t_action g]
        exact U_Q.apply_mem_toSubmodule (liftPt ⟨φ g, ⟨g, rfl⟩⟩) hm }
  refine ⟨U, Subrepresentation.isCompl_toSubmodule.mp ?_⟩
  rw [← hW_com]
  exact Subrepresentation.isCompl_toSubmodule.mpr hU_Q

private theorem isSemisimpleRepresentation_tprod_self_of_isAlgClosed
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {G : Type v} [Group G] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation] :
    (ρ.tprod ρ).IsSemisimpleRepresentation := by
  let b := Module.finBasis k V
  let e : V ≃ₗ[k] (Fin (Module.finrank k V) → k) := b.equivFun
  let ρ₀ : Representation k G (Fin (Module.finrank k V) → k) :=
    e.conjRingEquiv.toMonoidHom.comp ρ
  have he_act (g : G) (v : V) : e (ρ g v) = ρ₀ g (e v) := by
    change e (ρ g v) = e (ρ g (e.symm (e v)))
    simp
  have he_rep : ρ.Equiv ρ₀ :=
    .mk e fun g ↦ LinearMap.ext (he_act g)
  have _ : ρ₀.IsSemisimpleRepresentation := he_rep.isSemisimpleRepresentation_iff.mp inferInstance
  have h₀ : (ρ₀.tprod ρ₀).IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_tprod_self_fin ρ₀
  let e₂ : (ρ.tprod ρ).Equiv (ρ₀.tprod ρ₀) :=
    .mk (_root_.TensorProduct.congr e e) fun g ↦ _root_.TensorProduct.ext' fun v w ↦ by
      simp [he_act]
  exact e₂.isSemisimpleRepresentation_iff.mpr h₀

private theorem isSemisimpleRepresentation_tprod_of_isAlgClosed
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {G : Type v} [Group G] {V W : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [ρ.IsSemisimpleRepresentation] [σ.IsSemisimpleRepresentation] :
    (ρ.tprod σ).IsSemisimpleRepresentation := by
  have _ : (ρ.prod σ).IsSemisimpleRepresentation := isSemisimpleRepresentation_prod ρ σ
  have _ : ((ρ.prod σ).tprod (ρ.prod σ)).IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_tprod_self_of_isAlgClosed (ρ.prod σ)
  let proj : IntertwiningMap ((ρ.prod σ).tprod (ρ.prod σ)) (ρ.tprod σ) :=
    { toLinearMap := _root_.TensorProduct.map (LinearMap.fst k V W) (LinearMap.snd k V W)
      isIntertwining' := fun g ↦ _root_.TensorProduct.ext' fun x y ↦ by simp }
  have hproj_surj : Function.Surjective proj := by
    let sect : V ⊗[k] W →ₗ[k] (V × W) ⊗[k] (V × W) :=
      _root_.TensorProduct.map (LinearMap.inl k V W) (LinearMap.inr k V W)
    intro z
    refine ⟨sect z, ?_⟩
    have hcomp : proj.toLinearMap.comp sect = LinearMap.id :=
      _root_.TensorProduct.ext' fun v w ↦ by simp [proj, sect]
    exact LinearMap.congr_fun hcomp z
  exact proj.isSemisimpleRepresentation_of_surjective hproj_surj

end ChevalleyAlgClosed

/-! ### Chevalley's theorem for tensor products, tensor powers, and exterior powers -/

section Chevalley

variable {k G V W : Type*} [Field k] [CharZero k] [Group G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

private noncomputable def baseChangeTprodEquiv (K : Type*) [Field K] [Algebra k K]
    (ρ : Representation k G V) (σ : Representation k G W) :
    ((ρ.tprod σ).baseChange K).Equiv ((ρ.baseChange K).tprod (σ.baseChange K)) :=
  .mk (_root_.TensorProduct.AlgebraTensorModule.distribBaseChange k K V W) fun g ↦ by
    refine LinearMap.ext fun z ↦ ?_
    induction z using _root_.TensorProduct.inductionOn with
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
    | tmul c u =>
      induction u using _root_.TensorProduct.inductionOn with
      | add x y hx hy =>
        simpa only [_root_.TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) hx hy
      | tmul v w =>
        simp [baseChange_apply]

/-- **Chevalley's tensor-product theorem**: over a field of characteristic zero, the tensor product
of two finite-dimensional semisimple representations of an arbitrary group `G` is semisimple. -/
theorem IsSemisimpleRepresentation.tprod {ρ : Representation k G V}
    {σ : Representation k G W} (hρ : ρ.IsSemisimpleRepresentation)
    (hσ : σ.IsSemisimpleRepresentation) :
    (ρ.tprod σ).IsSemisimpleRepresentation := by
  let K := AlgebraicClosure k
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have _ : PerfectField k := PerfectField.ofCharZero
  have _ := hρ
  have _ := hσ
  have _ : (ρ.baseChange K).IsSemisimpleRepresentation := isSemisimpleRepresentation_baseChange K ρ
  have _ : (σ.baseChange K).IsSemisimpleRepresentation := isSemisimpleRepresentation_baseChange K σ
  have hK : ((ρ.baseChange K).tprod (σ.baseChange K)).IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_tprod_of_isAlgClosed (ρ.baseChange K) (σ.baseChange K)
  have hbc : ((ρ.tprod σ).baseChange K).IsSemisimpleRepresentation :=
    (baseChangeTprodEquiv K ρ σ).isSemisimpleRepresentation_iff.mpr hK
  exact isSemisimpleRepresentation_of_baseChange (ρ.tprod σ) hbc

private theorem isSemisimpleRepresentation_piTensorProduct_fin {n : ℕ}
    {M : Fin n → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ i, FiniteDimensional k (M i)]
    {ρ : ∀ i, Representation k G (M i)} (hρ : ∀ i, (ρ i).IsSemisimpleRepresentation) :
    (Representation.piTensorProduct ρ).IsSemisimpleRepresentation := by
  induction n with
  | zero =>
    exact (piTensorProductIsEmptyEquiv ρ).isSemisimpleRepresentation_iff.mpr
      isSemisimpleRepresentation_trivial
  | succ n ih =>
    have htail :
        (Representation.piTensorProduct fun i : Fin n ↦ ρ i.succ).IsSemisimpleRepresentation :=
      ih fun i ↦ hρ i.succ
    have hprod :
        IsSemisimpleRepresentation
          ((ρ 0).tprod (Representation.piTensorProduct fun i : Fin n ↦ ρ i.succ)) :=
      (hρ 0).tprod htail
    exact (piTensorProductFinConsEquiv ρ).isSemisimpleRepresentation_iff.mp hprod

/-- **Chevalley's theorem for finite indexed tensor products**: over a field of characteristic zero,
any finite indexed tensor product of finite-dimensional semisimple representations of a group `G`
is semisimple. -/
theorem IsSemisimpleRepresentation.piTensorProduct {ι : Type*} [Finite ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ i, FiniteDimensional k (M i)]
    {ρ : ∀ i, Representation k G (M i)} (hρ : ∀ i, (ρ i).IsSemisimpleRepresentation) :
    (Representation.piTensorProduct ρ).IsSemisimpleRepresentation := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hfin : (Representation.piTensorProduct fun i ↦ ρ (e i)).IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_piTensorProduct_fin fun i ↦ hρ (e i)
  exact (piTensorProductReindexEquiv ρ e).isSemisimpleRepresentation_iff.mp hfin

/-- **Chevalley's theorem for tensor powers**: over a field of characteristic zero, every tensor
power `ρ.tensorPower d` of a finite-dimensional semisimple representation of a group `G` is
semisimple. -/
theorem IsSemisimpleRepresentation.tensorPower {ρ : Representation k G V}
    (hρ : ρ.IsSemisimpleRepresentation) (d : ℕ) :
    (ρ.tensorPower d).IsSemisimpleRepresentation := by
  induction d with
  | zero =>
    exact (ρ.tensorPowerZeroEquiv).isSemisimpleRepresentation_iff.mpr
      isSemisimpleRepresentation_trivial
  | succ d ih =>
    have h1 : (ρ.tensorPower 1).IsSemisimpleRepresentation :=
      (ρ.tensorPowerOneEquiv).isSemisimpleRepresentation_iff.mpr hρ
    exact (ρ.tensorPowerAddEquiv d 1).isSemisimpleRepresentation_iff.mp (ih.tprod h1)

/-- **Chevalley's theorem for exterior powers**: over a field of characteristic zero, every exterior
power `ρ.exteriorPower d` of a finite-dimensional semisimple representation of a group `G` is
semisimple. -/
theorem IsSemisimpleRepresentation.exteriorPower {ρ : Representation k G V}
    (hρ : ρ.IsSemisimpleRepresentation) (d : ℕ) :
    (ρ.exteriorPower d).IsSemisimpleRepresentation := by
  let f : IntertwiningMap (ρ.tensorPower d) (ρ.exteriorPower d) :=
    { toLinearMap := _root_.exteriorPower.fromTensorPower k V d
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
        simpa [Representation.exteriorPower_apply, Representation.tensorPower_apply] using
          (LinearMap.congr_fun (_root_.exteriorPower.map_comp_fromTensorPower d (ρ g)) x).symm }
  have _ := hρ.tensorPower d
  exact f.isSemisimpleRepresentation_of_surjective
    (_root_.exteriorPower.fromTensorPower_surjective d)

/-- Over a field of characteristic zero, every exterior power of a finite-dimensional irreducible
representation of a group `G` is semisimple. -/
theorem IsIrreducible.isSemisimpleRepresentation_exteriorPower {ρ : Representation k G V}
    (hρ : ρ.IsIrreducible) (d : ℕ) :
    (ρ.exteriorPower d).IsSemisimpleRepresentation := by
  have _ := hρ
  exact (inferInstance : ρ.IsSemisimpleRepresentation).exteriorPower d

end Chevalley

/-! ### Concrete characteristic-zero witness and characteristic-`2` sharpness counterexample -/

section Witnesses

private def cyclicShiftZMod3Rep : Representation ℚ (Multiplicative (ZMod 3)) (ZMod 3 → ℚ) where
  toFun g :=
    { toFun := fun v i ↦ v (i + g.toAdd)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by
    apply LinearMap.ext; intro v; ext i; simp
  map_mul' g h := by
    apply LinearMap.ext; intro v; ext i
    rw [mul_apply_eq_comp]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, toAdd_mul]
    congr 1
    abel

/-- A nontrivial `3`-dimensional cyclic-shift representation of the infinite group
`Multiplicative ℤ` over `ℚ`, sending `Multiplicative.ofAdd n` to the coordinate shift
`v ↦ (i ↦ v (i + (n : ZMod 3)))`. -/
def cyclicShiftRatRep : Representation ℚ (Multiplicative ℤ) (ZMod 3 → ℚ) :=
  cyclicShiftZMod3Rep.comp (Int.castAddHom (ZMod 3)).toMultiplicative

/-- Coordinate evaluation of `Representation.cyclicShiftRatRep`. -/
@[simp]
theorem cyclicShiftRatRep_apply (g : Multiplicative ℤ) (v : ZMod 3 → ℚ) (i : ZMod 3) :
    cyclicShiftRatRep g v i = v (i + (g.toAdd : ZMod 3)) :=
  (rfl)

/-- `Representation.cyclicShiftRatRep` is nontrivial on the generator `Multiplicative.ofAdd 1`. -/
theorem cyclicShiftRatRep_ne_trivial :
    cyclicShiftRatRep (Multiplicative.ofAdd (1 : ℤ)) ≠ LinearMap.id := by
  intro h
  have hv := congrFun (LinearMap.congr_fun h (fun i : ZMod 3 ↦ if i = 0 then (1 : ℚ) else 0)) 0
  simp at hv

/-- `Representation.cyclicShiftRatRep` is a semisimple representation of `Multiplicative ℤ` over
`ℚ`. -/
theorem isSemisimpleRepresentation_cyclicShiftRatRep :
    cyclicShiftRatRep.IsSemisimpleRepresentation := by
  have hsurj : Function.Surjective (Int.castAddHom (ZMod 3)).toMultiplicative := fun x ↦
    ⟨Multiplicative.ofAdd (x.toAdd.val : ℤ), by
      apply Multiplicative.toAdd.injective
      simp⟩
  rw [cyclicShiftRatRep, isSemisimpleRepresentation_comp_surjective_iff _ hsurj]
  have _ : IsSemisimpleRing (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) := inferInstance
  exact (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr inferInstance

/-- By Chevalley's theorem, the `2`-nd exterior power of `Representation.cyclicShiftRatRep` (a
`3`-dimensional representation of the infinite group `Multiplicative ℤ` over `ℚ`) is semisimple. -/
theorem isSemisimpleRepresentation_cyclicShiftRatRep_exteriorPower_two :
    (cyclicShiftRatRep.exteriorPower 2).IsSemisimpleRepresentation :=
  isSemisimpleRepresentation_cyclicShiftRatRep.exteriorPower 2

/-- The `2`-dimensional zero-sum hyperplane `{v : Fin 3 → ZMod 2 | v 0 + v 1 + v 2 = 0}` inside
`Fin 3 → ZMod 2`. -/
def stdS3Mod2Space : Submodule (ZMod 2) (Fin 3 → ZMod 2) where
  carrier := {v | v 0 + v 1 + v 2 = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    calc
      (u + v) 0 + (u + v) 1 + (u + v) 2
          = (u 0 + u 1 + u 2) + (v 0 + v 1 + v 2) := by simp; ring
      _ = 0 := by rw [hu, hv, add_zero]
  smul_mem' c v hv := by
    rw [Set.mem_ofPred_eq] at hv ⊢
    calc
      (c • v) 0 + (c • v) 1 + (c • v) 2
          = c * (v 0 + v 1 + v 2) := by simp; ring
      _ = 0 := by rw [hv, mul_zero]

/-- Membership characterization for `Representation.stdS3Mod2Space`. -/
@[simp]
theorem mem_stdS3Mod2Space (v : Fin 3 → ZMod 2) :
    v ∈ stdS3Mod2Space ↔ v 0 + v 1 + v 2 = 0 :=
  Iff.rfl

private theorem perm_mem_stdS3Mod2Space (σ : Equiv.Perm (Fin 3)) {v : Fin 3 → ZMod 2}
    (hv : v ∈ stdS3Mod2Space) :
    (fun i ↦ v (σ⁻¹ i)) ∈ stdS3Mod2Space := by
  rw [mem_stdS3Mod2Space] at hv ⊢
  have hsum : ∑ i : Fin 3, v (σ⁻¹ i) = ∑ i : Fin 3, v i :=
    Equiv.sum_comp σ⁻¹ v
  simpa [Fin.sum_univ_three] using hsum.trans (by simpa [Fin.sum_univ_three] using hv)

/-- The `2`-dimensional standard representation of `Equiv.Perm (Fin 3)` over `ZMod 2`, acting by
coordinate permutation on the zero-sum hyperplane `stdS3Mod2Space`. -/
def stdS3Mod2Rep : Representation (ZMod 2) (Equiv.Perm (Fin 3)) stdS3Mod2Space where
  toFun σ :=
    { toFun := fun v ↦ ⟨fun i ↦ v.val (σ⁻¹ i), perm_mem_stdS3Mod2Space σ v.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by
    apply LinearMap.ext; intro v; apply Subtype.ext; ext i; simp
  map_mul' σ τ := by
    apply LinearMap.ext; intro v; apply Subtype.ext; ext i
    simp [mul_inv_rev]

/-- Coordinate evaluation of `Representation.stdS3Mod2Rep`. -/
@[simp]
theorem stdS3Mod2Rep_apply (σ : Equiv.Perm (Fin 3)) (v : stdS3Mod2Space) (i : Fin 3) :
    (stdS3Mod2Rep σ v : Fin 3 → ZMod 2) i = v.val (σ⁻¹ i) :=
  (rfl)

private def stdS3E0 : stdS3Mod2Space := ⟨![1, 1, 0], (mem_stdS3Mod2Space _).mpr (by decide)⟩

private def stdS3E1 : stdS3Mod2Space := ⟨![0, 1, 1], (mem_stdS3Mod2Space _).mpr (by decide)⟩

private theorem stdS3_decomp (v : stdS3Mod2Space) :
    v = v.val 0 • stdS3E0 + v.val 2 • stdS3E1 := by
  apply Subtype.ext; ext i
  have hsum : v.val 0 + v.val 1 + v.val 2 = 0 := (mem_stdS3Mod2Space _).mp v.property
  fin_cases i
  · simp [stdS3E0, stdS3E1]
  · simp only [Fin.mk_one, Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, stdS3E0, stdS3E1, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
    exact (by decide : ∀ a b c : ZMod 2, a + b + c = 0 → b = a + c) _ _ _ hsum
  · simp [stdS3E0, stdS3E1]

private noncomputable def stdS3Basis : Module.Basis (Fin 2) (ZMod 2) stdS3Mod2Space :=
  Module.Basis.mk (v := ![stdS3E0, stdS3E1])
    (by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have h0 : (∑ j : Fin 2, g j • (![stdS3E0, stdS3E1] j : stdS3Mod2Space)).val 0 = 0 := by
        rw [hg]; rfl
      have h2 : (∑ j : Fin 2, g j • (![stdS3E0, stdS3E1] j : stdS3Mod2Space)).val 2 = 0 := by
        rw [hg]; rfl
      have he0_0 : stdS3E0.val 0 = 1 := rfl
      have he0_2 : stdS3E0.val 2 = 0 := rfl
      have he1_0 : stdS3E1.val 0 = 0 := rfl
      have he1_2 : stdS3E1.val 2 = 1 := rfl
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, he0_0, he0_2, he1_0, he1_2, mul_one, mul_zero, add_zero, zero_add] at h0 h2
      fin_cases i <;> assumption)
    (by
      intro v _; rw [stdS3_decomp v]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

/-- The standard `2`-dimensional representation `stdS3Mod2Rep` of `S₃` over `ZMod 2` is
irreducible. -/
theorem isIrreducible_stdS3Mod2Rep : stdS3Mod2Rep.IsIrreducible := by
  have _ : Nontrivial stdS3Mod2Space := ⟨⟨stdS3E0, 0, fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0; simp [stdS3E0] at h0⟩⟩
  refine ⟨fun W ↦ ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    have hne : ∃ v : stdS3Mod2Space, v ∈ W ∧ v ≠ 0 := by
      by_contra h; push Not at h; apply hW; apply Subrepresentation.toSubmodule_injective
      rw [Subrepresentation.toSubmodule_bot, eq_bot_iff]
      exact fun v hv ↦ (Submodule.mem_bot (ZMod 2)).mpr (h v hv)
    obtain ⟨v, hvW, hv0⟩ := hne
    have hcases : v = stdS3E0 ∨ v = stdS3E1 ∨ v = stdS3E0 + stdS3E1 := by
      have hnz : v.val 0 ≠ 0 ∨ v.val 1 ≠ 0 ∨ v.val 2 ≠ 0 := by
        by_contra h; push Not at h
        exact hv0 (Subtype.ext <| funext fun i ↦ by fin_cases i <;> simp [h])
      have hfin : ∀ a b c : ZMod 2, a + b + c = 0 → (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
          (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 1) := by
        decide
      rcases hfin (v.val 0) (v.val 1) (v.val 2) ((mem_stdS3Mod2Space _).mp v.property) hnz with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact Or.inl (Subtype.ext <| funext fun i ↦ by fin_cases i <;> simp [stdS3E0, h0, h1, h2])
      · exact Or.inr <| Or.inl
          (Subtype.ext <| funext fun i ↦ by fin_cases i <;> simp [stdS3E1, h0, h1, h2])
      · refine Or.inr <| Or.inr (Subtype.ext <| funext fun i ↦ ?_)
        fin_cases i
        · simp [stdS3E0, stdS3E1, h0]
        · simp only [Fin.mk_one, Submodule.coe_add, Pi.add_apply, stdS3E0, stdS3E1,
            Matrix.cons_val_one, Matrix.cons_val_zero, h1]; decide
        · simp [stdS3E0, stdS3E1, h2]
    have hswap02_e0 : stdS3Mod2Rep (Equiv.swap 0 2) stdS3E0 = stdS3E1 :=
      Subtype.ext <| funext fun i ↦ by fin_cases i <;> decide
    have hswap02_e1 : stdS3Mod2Rep (Equiv.swap 0 2) stdS3E1 = stdS3E0 :=
      Subtype.ext <| funext fun i ↦ by fin_cases i <;> decide
    have hswap01_sum : stdS3Mod2Rep (Equiv.swap 0 1) (stdS3E0 + stdS3E1) = stdS3E1 :=
      Subtype.ext <| funext fun i ↦ by fin_cases i <;> decide
    have hboth : stdS3E0 ∈ W ∧ stdS3E1 ∈ W := by
      rcases hcases with rfl | rfl | rfl
      · exact ⟨hvW, hswap02_e0 ▸ W.apply_mem_toSubmodule (Equiv.swap 0 2) hvW⟩
      · exact ⟨hswap02_e1 ▸ W.apply_mem_toSubmodule (Equiv.swap 0 2) hvW, hvW⟩
      · have he1 : stdS3E1 ∈ W := hswap01_sum ▸ W.apply_mem_toSubmodule (Equiv.swap 0 1) hvW
        exact ⟨hswap02_e1 ▸ W.apply_mem_toSubmodule (Equiv.swap 0 2) he1, he1⟩
    apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_top, eq_top_iff]
    intro x _; rw [stdS3_decomp x]
    exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem _ hboth.1)
      (W.toSubmodule.smul_mem _ hboth.2)

/-- `Representation.stdS3Mod2Rep` is semisimple over `ZMod 2`. -/
theorem isSemisimpleRepresentation_stdS3Mod2Rep :
    stdS3Mod2Rep.IsSemisimpleRepresentation := by
  have _ := isIrreducible_stdS3Mod2Rep
  infer_instance

private noncomputable def stdS3Pairing :
    stdS3Mod2Space ⊗[ZMod 2] stdS3Mod2Space →ₗ[ZMod 2] ZMod 2 :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ (ZMod 2)
    (fun u v ↦ ∑ i : Fin 3, u.val i * v.val i)
    (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [mul_left_comm, Finset.mul_sum])

private theorem stdS3Pairing_invariant (σ : Equiv.Perm (Fin 3))
    (z : stdS3Mod2Space ⊗[ZMod 2] stdS3Mod2Space) :
    stdS3Pairing ((stdS3Mod2Rep.tprod stdS3Mod2Rep) σ z) = stdS3Pairing z := by
  induction z using _root_.TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul u v =>
    rw [tprod_apply, _root_.TensorProduct.map_tmul]
    exact Equiv.sum_comp σ⁻¹ fun i ↦ u.val i * v.val i

private theorem stdS3Pairing_eq_zero_of_swap_fixed
    {z : stdS3Mod2Space ⊗[ZMod 2] stdS3Mod2Space}
    (hsz : (stdS3Mod2Rep.tprod stdS3Mod2Rep) (Equiv.swap 0 1) z = z) :
    stdS3Pairing z = 0 := by
  let b₂ := stdS3Basis.tensorProduct stdS3Basis
  let a := b₂.repr z (0, 0); let b := b₂.repr z (0, 1)
  let c := b₂.repr z (1, 0); let d := b₂.repr z (1, 1)
  have hbasis0 : stdS3Basis 0 = stdS3E0 := by simp [stdS3Basis]
  have hbasis1 : stdS3Basis 1 = stdS3E1 := by simp [stdS3Basis]
  have hz_exp : z = a • (stdS3E0 ⊗ₜ[ZMod 2] stdS3E0) + b • (stdS3E0 ⊗ₜ[ZMod 2] stdS3E1) +
      c • (stdS3E1 ⊗ₜ[ZMod 2] stdS3E0) + d • (stdS3E1 ⊗ₜ[ZMod 2] stdS3E1) := by
    have hsum := (b₂.sum_repr z).symm
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hsum
    simpa [b₂, a, b, c, d, Module.Basis.tensorProduct_apply, hbasis0, hbasis1, add_assoc] using hsum
  have hs_e0 : stdS3Mod2Rep (Equiv.swap 0 1) stdS3E0 = stdS3E0 :=
    Subtype.ext <| funext fun i ↦ by fin_cases i <;> decide
  have hs_e1 : stdS3Mod2Rep (Equiv.swap 0 1) stdS3E1 = stdS3E0 + stdS3E1 :=
    Subtype.ext <| funext fun i ↦ by fin_cases i <;> decide
  have hsz_exp : (stdS3Mod2Rep.tprod stdS3Mod2Rep) (Equiv.swap 0 1) z =
      (a + b + c + d) • (stdS3E0 ⊗ₜ[ZMod 2] stdS3E0) + (b + d) • (stdS3E0 ⊗ₜ[ZMod 2] stdS3E1) +
      (c + d) • (stdS3E1 ⊗ₜ[ZMod 2] stdS3E0) + d • (stdS3E1 ⊗ₜ[ZMod 2] stdS3E1) := by
    conv_lhs => rw [hz_exp]
    simp only [map_add, map_smul, tprod_apply, _root_.TensorProduct.map_tmul, hs_e0, hs_e1,
      _root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul, smul_add, add_smul]
    abel
  have hrepr_tmul (i j : Fin 2) :
      b₂.repr (stdS3Basis i ⊗ₜ[ZMod 2] stdS3Basis j) = Finsupp.single (i, j) 1 := by
    rw [← Module.Basis.tensorProduct_apply, b₂.repr_self]
  have hd : d = 0 := by
    have h01 := congrArg (fun x ↦ b₂.repr x (0, 1)) hsz
    rw [hsz_exp] at h01
    simp only [← hbasis0, ← hbasis1, map_add, map_smul, hrepr_tmul, add_apply,
      smul_apply, Finsupp.single_apply, smul_eq_mul, Prod.mk.injEq,
      zero_ne_one, one_ne_zero, and_false, false_and, and_self, ite_true, ite_false,
      mul_zero, mul_one, zero_add, add_zero] at h01
    exact (by decide : ∀ x y : ZMod 2, x + y = x → y = 0) b d h01
  have hbc : b + c = 0 := by
    have h00 := congrArg (fun x ↦ b₂.repr x (0, 0)) hsz
    rw [hsz_exp, hd] at h00
    simp only [← hbasis0, ← hbasis1, map_add, map_smul, hrepr_tmul, add_apply,
      smul_apply, Finsupp.single_apply, smul_eq_mul, Prod.mk.injEq,
      zero_ne_one, and_false, false_and, and_self, ite_true, ite_false,
      mul_zero, mul_one, add_zero] at h00
    exact (by decide : ∀ x y z : ZMod 2, x + y + z = x → y + z = 0) a b c h00
  rw [hz_exp]
  simp only [map_add, map_smul, smul_eq_mul]
  have h00 : stdS3Pairing (stdS3E0 ⊗ₜ[ZMod 2] stdS3E0) = 0 := by decide
  have h01 : stdS3Pairing (stdS3E0 ⊗ₜ[ZMod 2] stdS3E1) = 1 := by decide
  have h10 : stdS3Pairing (stdS3E1 ⊗ₜ[ZMod 2] stdS3E0) = 1 := by decide
  have h11 : stdS3Pairing (stdS3E1 ⊗ₜ[ZMod 2] stdS3E1) = 0 := by decide
  rw [h00, h01, h10, h11]
  simpa using hbc

/-- **Characteristic-`2` sharpness of Chevalley's theorem**: although `stdS3Mod2Rep` is a
`2`-dimensional irreducible (hence semisimple) representation of `Equiv.Perm (Fin 3)` over
`ZMod 2`, its tensor square `stdS3Mod2Rep.tprod stdS3Mod2Rep` is not semisimple. -/
theorem not_isSemisimpleRepresentation_stdS3Mod2Rep_tprod :
    ¬ (stdS3Mod2Rep.tprod stdS3Mod2Rep).IsSemisimpleRepresentation := by
  intro hss
  let K : Subrepresentation (stdS3Mod2Rep.tprod stdS3Mod2Rep) :=
    { toSubmodule := LinearMap.ker stdS3Pairing
      apply_mem_toSubmodule := fun σ z hz ↦ by
        rw [LinearMap.mem_ker, stdS3Pairing_invariant, LinearMap.mem_ker.mp hz] }
  let _ : ComplementedLattice (Subrepresentation (stdS3Mod2Rep.tprod stdS3Mod2Rep)) := hss
  obtain ⟨L, hL⟩ := exists_isCompl K
  have hcompl : IsCompl K.toSubmodule L.toSubmodule :=
    Subrepresentation.isCompl_toSubmodule.mpr hL
  have hL_ne_bot : L ≠ ⊥ := by
    intro hbot
    have hKtop : K = ⊤ := by simpa [hbot] using hL.codisjoint.eq_top
    have hmem : stdS3E0 ⊗ₜ[ZMod 2] stdS3E1 ∈ K.toSubmodule := by
      rw [hKtop, Subrepresentation.toSubmodule_top]; trivial
    exact (by decide : stdS3Pairing (stdS3E0 ⊗ₜ[ZMod 2] stdS3E1) ≠ 0) (LinearMap.mem_ker.mp hmem)
  have hex : ∃ z ∈ L.toSubmodule, z ≠ 0 := by
    by_contra h; push Not at h; apply hL_ne_bot; apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_bot, eq_bot_iff]
    exact fun z hz ↦ (Submodule.mem_bot (ZMod 2)).mpr (h z hz)
  obtain ⟨z, hzL, hz0⟩ := hex
  have hsz : (stdS3Mod2Rep.tprod stdS3Mod2Rep) (Equiv.swap 0 1) z = z := by
    have hdiffL : (stdS3Mod2Rep.tprod stdS3Mod2Rep) (Equiv.swap 0 1) z - z ∈ L.toSubmodule :=
      L.toSubmodule.sub_mem (L.apply_mem_toSubmodule (Equiv.swap 0 1) hzL) hzL
    have hdiffK : (stdS3Mod2Rep.tprod stdS3Mod2Rep) (Equiv.swap 0 1) z - z ∈ K.toSubmodule := by
      rw [LinearMap.mem_ker, map_sub, stdS3Pairing_invariant, sub_self]
    exact sub_eq_zero.mp ((Submodule.mem_bot (ZMod 2)).mp
      (hcompl.disjoint.le_bot ⟨hdiffK, hdiffL⟩))
  exact hz0 ((Submodule.mem_bot (ZMod 2)).mp (hcompl.disjoint.le_bot
    ⟨LinearMap.mem_ker.mpr (stdS3Pairing_eq_zero_of_swap_fixed hsz), hzL⟩))

end Witnesses

end Representation

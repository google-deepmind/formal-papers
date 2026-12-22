module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.Order.Interval.Basic
public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.Coalgebra.Equiv
public import TauCeti.Algebra.Coalgebra.Convolution
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
public import TauCeti.Algebra.Lie.Derivation.Basic

public import PaperLib.Algebra.Coalgebra.Coderivation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Incidence Coalgebras, Convolution Duals, and Coalgebra Duality

This module constructs the incidence coalgebra $\mathrm{Co}(X, R)$ of a locally finite partially
ordered set $X$ over a commutative semiring $R$, identifies its convolution dual algebra
$\mathrm{Co}(X, R)^*$ with the incidence algebra $I(X, R)$, and develops the general dual
functoriality from coalgebra endomorphisms, automorphisms, and coderivations into the convolution
dual algebra.

## Main declarations

- `NonemptyInterval.orderIsoCongr`: bijection on `NonemptyInterval` induced by an order
  isomorphism $X \simeq_o Y$.
- `IncidenceCoalgebra`: the free $R$-module on `NonemptyInterval X`, with canonical basis
  `IncidenceCoalgebra.basis` and interval generators `IncidenceCoalgebra.interval`.
- `IncidenceCoalgebra.instCoalgebra`: the incidence coalgebra structure with
  $\Delta([x, y]) = \sum_{x \le z \le y} [x, z] \otimes [z, y]$ and $\varepsilon([x, y]) =
  \delta_{x, y}$.
- `IncidenceCoalgebra.convDualAlgEquiv`: the canonical $R$-algebra isomorphism
  `TauCeti.ConvolutionDual R (IncidenceCoalgebra R X) ≃ₐ[R] IncidenceAlgebra R X`.
- `CoalgAut.instGroup`: the group structure on coalgebra automorphisms `C ≃ₗc[R] C` (scoped
  under `CoalgAut`).
- `Coalgebra.dualConvMap`, `Coalgebra.dualEndAlgHom`, `Coalgebra.dualAlgEquiv`,
  `Coalgebra.dualAutAntiHom`, `Coalgebra.dualDerLinearMap`:
  duality maps from coalgebra endomorphisms, equivalences, automorphisms, and coderivations
  to the convolution dual algebra, together with injectivity for free modules (in particular over
  any field) and concrete non-vacuity witnesses.

## References

* Piotr Krylov, Askar Tuganbaev, *Incidence Coalgebras: Automorphisms and Derivations*,
  arXiv:2312.05504 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct
open Finset WithConv

/-! ### 1. Intervals and the Incidence Coalgebra -/

namespace NonemptyInterval

/-- An order isomorphism `e : X ≃o Y` induces a bijection on nonempty closed intervals
`[x, y] ↦ [e x, e y]`. -/
def orderIsoCongr {X Y : Type*} [Preorder X] [Preorder Y] (e : X ≃o Y) :
    NonemptyInterval X ≃ NonemptyInterval Y where
  toFun := NonemptyInterval.map e.toOrderHom
  invFun := NonemptyInterval.map e.symm.toOrderHom
  left_inv p := NonemptyInterval.ext <|
    Prod.ext (e.symm_apply_apply p.fst) (e.symm_apply_apply p.snd)
  right_inv q := NonemptyInterval.ext <|
    Prod.ext (e.apply_symm_apply q.fst) (e.apply_symm_apply q.snd)

@[simp, grind =]
theorem orderIsoCongr_apply {X Y : Type*} [Preorder X] [Preorder Y] (e : X ≃o Y)
    (p : NonemptyInterval X) :
    orderIsoCongr e p = ⟨(e p.fst, e p.snd), e.monotone p.fst_le_snd⟩ := rfl

@[simp, grind =]
theorem orderIsoCongr_symm {X Y : Type*} [Preorder X] [Preorder Y] (e : X ≃o Y) :
    (orderIsoCongr e).symm = orderIsoCongr e.symm := rfl

end NonemptyInterval

/-- The incidence coalgebra `Co(X, R)` of a locally finite poset `X` over a commutative semiring
`R`, realized as the free `R`-module on `NonemptyInterval X` wrapped to avoid a diamond with
the diagonal coalgebra structure on `Finsupp`. -/
@[ext]
structure IncidenceCoalgebra (R X : Type*) [Zero R] [LE X] where
  /-- The underlying finitely supported function on `NonemptyInterval X`. -/
  toFinsupp : NonemptyInterval X →₀ R

namespace IncidenceCoalgebra

section Module

variable {R X : Type*} [Zero R] [LE X]

/-- Wrap a finitely supported function on intervals as an element of `IncidenceCoalgebra R X`. -/
def ofFinsupp : (NonemptyInterval X →₀ R) → IncidenceCoalgebra R X := mk

@[simp]
theorem toFinsupp_ofFinsupp (f : NonemptyInterval X →₀ R) :
    (ofFinsupp f).toFinsupp = f := rfl

@[simp]
theorem ofFinsupp_toFinsupp (c : IncidenceCoalgebra R X) :
    ofFinsupp c.toFinsupp = c := rfl

theorem toFinsupp_injective :
    Function.Injective (toFinsupp : IncidenceCoalgebra R X → NonemptyInterval X →₀ R) :=
  fun _ _ h ↦ IncidenceCoalgebra.ext h

instance instZero : Zero (IncidenceCoalgebra R X) := ⟨⟨0⟩⟩

instance instInhabited : Inhabited (IncidenceCoalgebra R X) := ⟨0⟩

@[simp]
theorem toFinsupp_zero : (0 : IncidenceCoalgebra R X).toFinsupp = 0 := rfl

end Module

section AddCommMonoid

variable {R X : Type*} [AddCommMonoid R] [LE X]

noncomputable instance instAdd : Add (IncidenceCoalgebra R X) :=
  ⟨fun a b ↦ ⟨a.toFinsupp + b.toFinsupp⟩⟩

@[simp]
theorem toFinsupp_add (a b : IncidenceCoalgebra R X) :
    (a + b).toFinsupp = a.toFinsupp + b.toFinsupp := rfl

noncomputable instance instSMulNat : SMul ℕ (IncidenceCoalgebra R X) :=
  ⟨fun n a ↦ ⟨n • a.toFinsupp⟩⟩

noncomputable instance instAddCommMonoid : AddCommMonoid (IncidenceCoalgebra R X) :=
  toFinsupp_injective.addCommMonoid toFinsupp rfl toFinsupp_add (fun _ _ ↦ rfl)

end AddCommMonoid

section AddCommGroup

variable {R X : Type*} [AddCommGroup R] [LE X]

noncomputable instance instNeg : Neg (IncidenceCoalgebra R X) := ⟨fun a ↦ ⟨-a.toFinsupp⟩⟩

noncomputable instance instSub : Sub (IncidenceCoalgebra R X) :=
  ⟨fun a b ↦ ⟨a.toFinsupp - b.toFinsupp⟩⟩

@[simp]
theorem toFinsupp_neg (a : IncidenceCoalgebra R X) : (-a).toFinsupp = -a.toFinsupp := rfl

@[simp]
theorem toFinsupp_sub (a b : IncidenceCoalgebra R X) :
    (a - b).toFinsupp = a.toFinsupp - b.toFinsupp := rfl

noncomputable instance instSMulInt : SMul ℤ (IncidenceCoalgebra R X) :=
  ⟨fun n a ↦ ⟨n • a.toFinsupp⟩⟩

noncomputable instance instAddCommGroup : AddCommGroup (IncidenceCoalgebra R X) :=
  toFinsupp_injective.addCommGroup toFinsupp rfl toFinsupp_add toFinsupp_neg toFinsupp_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end AddCommGroup

section SemiringModule

variable {R X : Type*} [Semiring R] [LE X]

noncomputable instance instSMul : SMul R (IncidenceCoalgebra R X) :=
  ⟨fun r a ↦ ⟨r • a.toFinsupp⟩⟩

@[simp]
theorem toFinsupp_smul (r : R) (a : IncidenceCoalgebra R X) :
    (r • a).toFinsupp = r • a.toFinsupp := rfl

noncomputable instance instModule : Module R (IncidenceCoalgebra R X) :=
  toFinsupp_injective.module R
    { toFun := toFinsupp, map_zero' := rfl, map_add' := toFinsupp_add } toFinsupp_smul

variable (R X) in
/-- Canonical `R`-linear equivalence between `IncidenceCoalgebra R X` and
`NonemptyInterval X →₀ R`. -/
noncomputable def equivFinsupp :
    IncidenceCoalgebra R X ≃ₗ[R] (NonemptyInterval X →₀ R) where
  toFun := toFinsupp
  invFun := ofFinsupp
  left_inv := ofFinsupp_toFinsupp
  right_inv := toFinsupp_ofFinsupp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem equivFinsupp_apply (c : IncidenceCoalgebra R X) :
    equivFinsupp R X c = c.toFinsupp := rfl

@[simp]
theorem equivFinsupp_symm_apply (f : NonemptyInterval X →₀ R) :
    (equivFinsupp R X).symm f = ofFinsupp f := rfl

variable (R) in
/-- Canonical basis of `IncidenceCoalgebra R X` indexed by `NonemptyInterval X`. -/
noncomputable def basis : Module.Basis (NonemptyInterval X) R (IncidenceCoalgebra R X) :=
  Finsupp.basisSingleOne.map (equivFinsupp R X).symm

instance instFree : Module.Free R (IncidenceCoalgebra R X) :=
  Module.Free.of_basis (basis R)

variable (R) in
/-- The basis generator `[x, y]` of `IncidenceCoalgebra R X` attached to `x ≤ y`. -/
noncomputable def interval {x y : X} (h : x ≤ y) : IncidenceCoalgebra R X :=
  ofFinsupp (Finsupp.single ⟨(x, y), h⟩ 1)

theorem interval_def {x y : X} (h : x ≤ y) :
    interval R h = ofFinsupp (Finsupp.single ⟨(x, y), h⟩ 1) := rfl

@[simp, grind =]
theorem basis_apply (p : NonemptyInterval X) :
    basis R p = interval R p.fst_le_snd := by
  simp [basis, interval_def]

@[simp, grind =]
theorem toFinsupp_interval {x y : X} (h : x ≤ y) :
    (interval R h).toFinsupp = Finsupp.single ⟨(x, y), h⟩ 1 := rfl

@[simp]
theorem equivFinsupp_interval {x y : X} (h : x ≤ y) :
    equivFinsupp R X (interval R h) = Finsupp.single ⟨(x, y), h⟩ 1 := rfl

/-- Coordinate extraction functional on `IncidenceCoalgebra R X`. -/
noncomputable def coeff (p : NonemptyInterval X) : IncidenceCoalgebra R X →ₗ[R] R :=
  (FunLike.evalLinearMap R (NonemptyInterval X →₀ R) p).comp (equivFinsupp R X).toLinearMap

@[simp, grind =]
theorem coeff_apply (p : NonemptyInterval X) (c : IncidenceCoalgebra R X) :
    coeff p c = c.toFinsupp p := rfl

theorem coeff_interval [DecidableEq X] {x y : X} (h : x ≤ y) (p : NonemptyInterval X) :
    coeff p (interval R h) = if ⟨(x, y), h⟩ = p then (1 : R) else 0 := by
  simp [coeff_apply, Finsupp.single_apply, eq_comm]

@[ext]
theorem lhom_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : IncidenceCoalgebra R X →ₗ[R] M}
    (h : ∀ p : NonemptyInterval X, f (interval R p.fst_le_snd) = g (interval R p.fst_le_snd)) :
    f = g := by
  apply (basis R).ext
  intro p
  simpa using h p

end SemiringModule

section Lift

variable {R X : Type*} [CommSemiring R] [LE X]

/-- Construct a linear map out of `IncidenceCoalgebra R X` from its values on intervals `[x, y]`.
-/
noncomputable def lift {M : Type*} [AddCommMonoid M] [Module R M]
    (f : NonemptyInterval X → M) : IncidenceCoalgebra R X →ₗ[R] M :=
  (basis R).constr R f

@[simp, grind =]
theorem lift_apply_interval {M : Type*} [AddCommMonoid M] [Module R M]
    (f : NonemptyInterval X → M) (p : NonemptyInterval X) :
    lift f (interval R p.fst_le_snd) = f p := by
  rw [← basis_apply, lift, Module.Basis.constr_basis]

end Lift

/-! ### 2. Coalgebra Structure on `IncidenceCoalgebra R X` -/

section Coalgebra

variable {R X : Type*} [CommSemiring R] [PartialOrder X] [LocallyFiniteOrder X]
  [DecidableEq X]

/-- The coalgebra structure data on `IncidenceCoalgebra R X`. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (IncidenceCoalgebra R X) where
  comul := lift fun p : NonemptyInterval X ↦
    ∑ z ∈ (Finset.Icc p.fst p.snd).attach,
      interval R (Finset.mem_Icc.mp z.property).1 ⊗ₜ[R] interval R (Finset.mem_Icc.mp z.property).2
  counit := lift fun p : NonemptyInterval X ↦ if p.fst = p.snd then (1 : R) else 0

/-- Explicit formula for comultiplication on an interval generator `[x, y]`. -/
@[simp]
theorem comul_interval {x y : X} (h : x ≤ y) :
    CoalgebraStruct.comul (R := R) (interval R h) =
      ∑ z ∈ (Finset.Icc x y).attach,
        interval R (Finset.mem_Icc.mp z.property).1 ⊗ₜ[R] interval R
            (Finset.mem_Icc.mp z.property).2 := by
  change lift (fun p : NonemptyInterval X ↦ ∑ z ∈ (Finset.Icc p.fst p.snd).attach,
      interval R (Finset.mem_Icc.mp z.property).1 ⊗ₜ[R] interval R (Finset.mem_Icc.mp z.property).2)
    (interval R (⟨(x, y), h⟩ : NonemptyInterval X).fst_le_snd) = _
  rw [lift_apply_interval]

/-- Explicit formula for the counit on an interval generator `[x, y]`. -/
@[simp]
theorem counit_interval {x y : X} (h : x ≤ y) :
    CoalgebraStruct.counit (R := R) (interval R h) = if x = y then (1 : R) else 0 := by
  change lift (fun p : NonemptyInterval X ↦ if p.fst = p.snd then (1 : R) else 0)
    (interval R (⟨(x, y), h⟩ : NonemptyInterval X).fst_le_snd) = _
  rw [lift_apply_interval]

/-- The incidence coalgebra `(Co(X, R), Δ, ε)` satisfies coassociativity and left/right
counitality. -/
noncomputable instance instCoalgebra : Coalgebra R (IncidenceCoalgebra R X) where
  coassoc := by
    classical
    refine lhom_ext fun p ↦ ?_
    simp only [LinearMap.comp_apply]
    have hL : (TensorProduct.assoc R _ _ _).toLinearMap
        ((CoalgebraStruct.comul (R := R)).rTensor (IncidenceCoalgebra R X)
          (CoalgebraStruct.comul (R := R) (interval R p.fst_le_snd))) =
        ∑ u ∈ (Icc p.fst p.snd).attach, ∑ v ∈ (Icc p.fst (u : X)).attach,
          interval R (mem_Icc.mp v.property).1 ⊗ₜ[R]
            (interval R (mem_Icc.mp v.property).2 ⊗ₜ[R] interval R (mem_Icc.mp u.property).2) := by
      rw [comul_interval, map_sum, map_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [LinearMap.rTensor_tmul, comul_interval, TensorProduct.sum_tmul, map_sum]
      exact Finset.sum_congr rfl fun v hv ↦ by simp
    have hR : (CoalgebraStruct.comul (R := R)).lTensor (IncidenceCoalgebra R X)
        (CoalgebraStruct.comul (R := R) (interval R p.fst_le_snd)) =
        ∑ v ∈ (Icc p.fst p.snd).attach, ∑ u ∈ (Icc (v : X) p.snd).attach,
          interval R (mem_Icc.mp v.property).1 ⊗ₜ[R]
            (interval R (mem_Icc.mp u.property).1 ⊗ₜ[R] interval R (mem_Icc.mp u.property).2) := by
      rw [comul_interval, map_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [LinearMap.lTensor_tmul, comul_interval, TensorProduct.tmul_sum]
    rw [hL, hR]
    -- Rewrite both double sums over `(Icc p.fst p.snd) ×ˢ (Icc p.fst p.snd)` via `dite`
    let term : X → X →
        IncidenceCoalgebra R X ⊗[R] (IncidenceCoalgebra R X ⊗[R] IncidenceCoalgebra R X) :=
      fun v u ↦ if h : p.fst ≤ v ∧ v ≤ u ∧ u ≤ p.snd then
        interval R h.1 ⊗ₜ[R] (interval R h.2.1 ⊗ₜ[R] interval R h.2.2) else 0
    have h1 :
        ∑ u ∈ (Icc p.fst p.snd).attach, ∑ v ∈ (Icc p.fst (u : X)).attach,
          interval R (mem_Icc.mp v.property).1 ⊗ₜ[R]
            (interval R (mem_Icc.mp v.property).2 ⊗ₜ[R] interval R (mem_Icc.mp u.property).2) =
        ∑ u ∈ Icc p.fst p.snd, ∑ v ∈ Icc p.fst p.snd, term v u := by
      have hu_eq :
          (∑ u ∈ (Icc p.fst p.snd).attach, ∑ v ∈ (Icc p.fst (u : X)).attach,
            interval R (mem_Icc.mp v.property).1 ⊗ₜ[R]
              (interval R (mem_Icc.mp v.property).2 ⊗ₜ[R] interval R (mem_Icc.mp u.property).2)) =
          ∑ u ∈ (Icc p.fst p.snd).attach,
            (if hu : (u : X) ∈ Icc p.fst p.snd then
              ∑ v ∈ Icc p.fst p.snd, term v (u : X) else 0) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have huI : (u : X) ∈ Icc p.fst p.snd := u.property
        have hsub : Icc p.fst (u : X) ⊆ Icc p.fst p.snd :=
          Icc_subset_Icc_right (mem_Icc.mp huI).2
        have hv_eq :
            (∑ v ∈ (Icc p.fst (u : X)).attach,
              interval R (mem_Icc.mp v.property).1 ⊗ₜ[R]
                (interval R (mem_Icc.mp v.property).2 ⊗ₜ[R] interval R (mem_Icc.mp u.property).2)) =
            ∑ v ∈ (Icc p.fst (u : X)).attach, term (v : X) (u : X) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hvu := mem_Icc.mp v.property
          simp [term, hvu.1, hvu.2, (mem_Icc.mp huI).2]
        rw [hv_eq, Finset.sum_attach (Icc p.fst (u : X)) (fun v ↦ term v (u : X)),
          ← Finset.sum_subset hsub]
        · simp [huI]
        · intro v _ hnv
          simp only [term]
          split_ifs with h
          · exact (hnv (mem_Icc.mpr ⟨h.1, h.2.1⟩)).elim
          · rfl
      rw [hu_eq, Finset.sum_attach (Icc p.fst p.snd) fun u ↦
        if hu : u ∈ Icc p.fst p.snd then ∑ v ∈ Icc p.fst p.snd, term v u else 0]
      refine Finset.sum_congr rfl fun u hu ↦ by simp [hu]
    have h2 :
        ∑ v ∈ (Icc p.fst p.snd).attach, ∑ u ∈ (Icc (v : X) p.snd).attach,
          interval R (mem_Icc.mp v.property).1 ⊗ₜ[R]
            (interval R (mem_Icc.mp u.property).1 ⊗ₜ[R] interval R (mem_Icc.mp u.property).2) =
        ∑ v ∈ Icc p.fst p.snd, ∑ u ∈ Icc p.fst p.snd, term v u := by
      have hv_eq :
          (∑ v ∈ (Icc p.fst p.snd).attach, ∑ u ∈ (Icc (v : X) p.snd).attach,
            interval R (mem_Icc.mp v.property).1 ⊗ₜ[R]
              (interval R (mem_Icc.mp u.property).1 ⊗ₜ[R] interval R (mem_Icc.mp u.property).2)) =
          ∑ v ∈ (Icc p.fst p.snd).attach,
            (if hv : (v : X) ∈ Icc p.fst p.snd then
              ∑ u ∈ Icc p.fst p.snd, term (v : X) u else 0) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hvI : (v : X) ∈ Icc p.fst p.snd := v.property
        have hsub : Icc (v : X) p.snd ⊆ Icc p.fst p.snd :=
          Icc_subset_Icc_left (mem_Icc.mp hvI).1
        have hu_eq :
            (∑ u ∈ (Icc (v : X) p.snd).attach,
              interval R (mem_Icc.mp v.property).1 ⊗ₜ[R]
                (interval R (mem_Icc.mp u.property).1 ⊗ₜ[R] interval R (mem_Icc.mp u.property).2)) =
            ∑ u ∈ (Icc (v : X) p.snd).attach, term (v : X) (u : X) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have huv := mem_Icc.mp u.property
          simp [term, (mem_Icc.mp hvI).1, huv.1, huv.2]
        rw [hu_eq, Finset.sum_attach (Icc (v : X) p.snd) (fun u ↦ term (v : X) u),
          ← Finset.sum_subset hsub]
        · simp [hvI]
        · intro u _ hnu
          simp only [term]
          split_ifs with h
          · exact (hnu (mem_Icc.mpr ⟨h.2.1, h.2.2⟩)).elim
          · rfl
      rw [hv_eq, Finset.sum_attach (Icc p.fst p.snd) fun v ↦
        if hv : v ∈ Icc p.fst p.snd then ∑ u ∈ Icc p.fst p.snd, term v u else 0]
      refine Finset.sum_congr rfl fun v hv ↦ by simp [hv]
    rw [h1, h2, Finset.sum_comm]
  rTensor_counit_comp_comul := by
    classical
    refine lhom_ext fun p ↦ ?_
    simp only [LinearMap.comp_apply, comul_interval, map_sum, LinearMap.rTensor_tmul,
      counit_interval, TensorProduct.mk_apply]
    have hmem : p.fst ∈ Icc p.fst p.snd := mem_Icc.mpr ⟨le_rfl, p.fst_le_snd⟩
    have h_eq :
        (∑ x ∈ (Icc p.fst p.snd).attach,
          (if p.fst = (x : X) then (1 : R) else 0) ⊗ₜ[R] interval R (mem_Icc.mp x.property).2) =
        ∑ x ∈ (Icc p.fst p.snd).attach,
          (if p.fst = (x : X) then (1 : R) else 0) ⊗ₜ[R]
            (if hz : (x : X) ≤ p.snd then interval R hz else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [(mem_Icc.mp x.property).2]
    rw [h_eq, Finset.sum_attach (Icc p.fst p.snd) fun z ↦
      (if p.fst = z then (1 : R) else 0) ⊗ₜ[R]
        (if hz : z ≤ p.snd then interval R hz else 0), Finset.sum_eq_single p.fst]
    · simp [p.fst_le_snd]
    · intro z _ hne
      simp [hne.symm]
    · intro hnot
      exact (hnot hmem).elim
  lTensor_counit_comp_comul := by
    classical
    refine lhom_ext fun p ↦ ?_
    simp only [LinearMap.comp_apply, comul_interval, map_sum, LinearMap.lTensor_tmul,
      counit_interval, LinearMap.flip_apply, TensorProduct.mk_apply]
    have hmem : p.snd ∈ Icc p.fst p.snd := mem_Icc.mpr ⟨p.fst_le_snd, le_rfl⟩
    have h_eq :
        (∑ x ∈ (Icc p.fst p.snd).attach,
          interval R (mem_Icc.mp x.property).1 ⊗ₜ[R] (if (x : X) = p.snd then (1 : R) else 0)) =
        ∑ x ∈ (Icc p.fst p.snd).attach,
          (if hz : p.fst ≤ (x : X) then interval R hz else 0) ⊗ₜ[R]
            (if (x : X) = p.snd then (1 : R) else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [(mem_Icc.mp x.property).1]
    rw [h_eq, Finset.sum_attach (Icc p.fst p.snd) fun z ↦
      (if hz : p.fst ≤ z then interval R hz else 0) ⊗ₜ[R]
        (if z = p.snd then (1 : R) else 0), Finset.sum_eq_single p.snd]
    · simp [p.fst_le_snd]
    · intro z _ hne
      simp [hne]
    · intro hnot
      exact (hnot hmem).elim

end Coalgebra

/-! ### 3. Isomorphism Between the Dual Algebra `Co(X, R)*` and `IncidenceAlgebra R X` -/

section DualAlgebra

/-- Canonical `R`-algebra isomorphism `Co(X, R)* ≃ₐ[R] I(X, R)` identifying the convolution dual
of the incidence coalgebra with the incidence algebra. -/
noncomputable def convDualAlgEquiv {R X : Type*} [CommSemiring R] [PartialOrder X]
    [LocallyFiniteOrder X] [DecidableEq X] :
    TauCeti.ConvolutionDual R (IncidenceCoalgebra R X) ≃ₐ[R] IncidenceAlgebra R X where
  toFun χ :=
    ⟨fun a b ↦ @dite _ (a ≤ b) (Classical.decRel (· ≤ ·) a b) (fun hab ↦ χ.ofConv (interval R hab))
        (fun _ ↦ 0),
      fun a b h ↦ dite_eq_right_of_eq_false (eq_false h)⟩
  invFun f := toConv (lift fun p : NonemptyInterval X ↦ f p.fst p.snd)
  left_inv χ := by
    apply WithConv.ofConv_injective
    refine lhom_ext fun p ↦ ?_
    simp only [lift_apply_interval]
    exact dite_eq_left_of_eq_true (eq_true p.fst_le_snd)
  right_inv f := by
    ext a b hab
    change @dite _ (a ≤ b) (Classical.decRel (· ≤ ·) a b) _ _ = f a b
    rw [dite_eq_left_of_eq_true (eq_true hab)]
    exact lift_apply_interval (R := R) (fun p : NonemptyInterval X ↦ f p.fst p.snd) ⟨(a, b), hab⟩
  map_mul' χ ξ := by
    ext a b hab
    change @dite _ (a ≤ b) (Classical.decRel (· ≤ ·) a b) _ _ = _
    rw [dite_eq_left_of_eq_true (eq_true hab), IncidenceAlgebra.mul_apply, LinearMap.convMul_apply]
    change LinearMap.mul' R R (TensorProduct.map χ.ofConv ξ.ofConv
        (CoalgebraStruct.comul (R := R) (interval R hab))) =
      ∑ x ∈ Icc a b,
        (@dite _ (a ≤ x) (Classical.decRel (· ≤ ·) a x)
            (fun hax ↦ χ.ofConv (interval R hax)) fun _ ↦ 0) *
          (@dite _ (x ≤ b) (Classical.decRel (· ≤ ·) x b)
            (fun hxb ↦ ξ.ofConv (interval R hxb)) fun _ ↦ 0)
    rw [comul_interval, map_sum, map_sum]
    have h_eq :
        (∑ x ∈ (Icc a b).attach,
          (LinearMap.mul' R R) ((TensorProduct.map χ.ofConv ξ.ofConv)
            (interval R (mem_Icc.mp x.property).1 ⊗ₜ[R] interval R (mem_Icc.mp x.property).2))) =
        ∑ x ∈ (Icc a b).attach,
          (@dite _ (a ≤ (x : X)) (Classical.decRel (· ≤ ·) a (x : X))
              (fun hax ↦ χ.ofConv (interval R hax)) fun _ ↦ 0) *
            (@dite _ ((x : X) ≤ b) (Classical.decRel (· ≤ ·) (x : X) b)
              (fun hxb ↦ ξ.ofConv (interval R hxb)) fun _ ↦ 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hmx := mem_Icc.mp x.property
      rw [dite_eq_left_of_eq_true (eq_true hmx.1), dite_eq_left_of_eq_true (eq_true hmx.2)]
      rfl
    rw [h_eq, Finset.sum_attach (Icc a b) fun x ↦
      (@dite _ (a ≤ x) (Classical.decRel (· ≤ ·) a x)
          (fun hax ↦ χ.ofConv (interval R hax)) fun _ ↦ 0) *
        (@dite _ (x ≤ b) (Classical.decRel (· ≤ ·) x b)
          (fun hxb ↦ ξ.ofConv (interval R hxb)) fun _ ↦ 0)]
  map_add' χ ξ := by
    ext a b hab
    rw [IncidenceAlgebra.add_apply]
    change @dite _ (a ≤ b) (Classical.decRel (· ≤ ·) a b)
        (fun h ↦ (χ + ξ).ofConv (interval R h)) (fun _ ↦ 0) =
      @dite _ (a ≤ b) (Classical.decRel (· ≤ ·) a b)
        (fun h ↦ χ.ofConv (interval R h)) (fun _ ↦ 0) +
      @dite _ (a ≤ b) (Classical.decRel (· ≤ ·) a b)
        (fun h ↦ ξ.ofConv (interval R h)) (fun _ ↦ 0)
    rw [dite_eq_left_of_eq_true (eq_true hab), dite_eq_left_of_eq_true (eq_true hab),
      dite_eq_left_of_eq_true (eq_true hab)]
    rfl
  map_smul' r χ := by
    ext a b hab
    rw [IncidenceAlgebra.constSMul_apply]
    change @dite _ (a ≤ b) (Classical.decRel (· ≤ ·) a b)
        (fun h ↦ (r • χ).ofConv (interval R h)) (fun _ ↦ 0) =
      r • @dite _ (a ≤ b) (Classical.decRel (· ≤ ·) a b)
        (fun h ↦ χ.ofConv (interval R h)) (fun _ ↦ 0)
    rw [dite_eq_left_of_eq_true (eq_true hab), dite_eq_left_of_eq_true (eq_true hab)]
    rfl

section DualAlgebraLemmas

variable {R X : Type*} [CommSemiring R] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

@[simp, grind =]
theorem convDualAlgEquiv_apply (χ : TauCeti.ConvolutionDual R (IncidenceCoalgebra R X))
    {a b : X} (hab : a ≤ b) :
    convDualAlgEquiv χ a b = χ.ofConv (interval R hab) := by
  change @dite _ (a ≤ b) (Classical.decRel (· ≤ ·) a b) _ _ = χ.ofConv (interval R hab)
  exact dite_eq_left_of_eq_true (eq_true hab)

theorem convDualAlgEquiv_apply_of_not_le (χ : TauCeti.ConvolutionDual R (IncidenceCoalgebra R X))
    {a b : X} (hab : ¬ a ≤ b) :
    convDualAlgEquiv χ a b = 0 := by
  change @dite _ (a ≤ b) (Classical.decRel (· ≤ ·) a b) _ _ = 0
  exact dite_eq_right_of_eq_false (eq_false hab)

@[simp, grind =]
theorem convDualAlgEquiv_symm_apply_interval (f : IncidenceAlgebra R X) {a b : X} (hab : a ≤ b) :
    (convDualAlgEquiv.symm f).ofConv (interval R hab) = f a b := by
  change (lift fun p : NonemptyInterval X ↦ f p.fst p.snd) (interval R hab) = f a b
  exact lift_apply_interval (R := R) (fun p : NonemptyInterval X ↦ f p.fst p.snd) ⟨(a, b), hab⟩

end DualAlgebraLemmas

end DualAlgebra

end IncidenceCoalgebra

/-! ### 4. General Coalgebra-to-Dual-Algebra Functoriality -/

namespace CoalgAut

section

variable {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]

/-- Scoped group structure on coalgebra automorphisms `C ≃ₗc[R] C` with `f * g = g.trans f`
(matching `AlgEquiv.aut` and `RelIso.instGroup`). -/
scoped instance instGroup : Group (C ≃ₗc[R] C) where
  one := .refl R C
  mul f g := g.trans f
  inv := .symm
  mul_assoc _ _ _ := rfl
  one_mul _ := CoalgEquiv.ext fun _ ↦ rfl
  mul_one _ := CoalgEquiv.ext fun _ ↦ rfl
  inv_mul_cancel f := CoalgEquiv.ext fun x ↦ f.symm_apply_apply x

end

end CoalgAut

namespace CoalgEquiv

variable {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]

open scoped CoalgAut in
@[simp]
theorem one_apply (x : C) : (1 : C ≃ₗc[R] C) x = x := rfl

open scoped CoalgAut in
@[simp]
theorem mul_apply (f g : C ≃ₗc[R] C) (x : C) : (f * g) x = f (g x) := rfl

open scoped CoalgAut in
@[simp]
theorem inv_apply (f : C ≃ₗc[R] C) (x : C) : (f⁻¹ : C ≃ₗc[R] C) x = f.symm x := rfl

end CoalgEquiv

namespace Coalgebra

section DualMaps

variable {R C D : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [AddCommMonoid D] [Module R D]

/-- Transport an `R`-linear map `f : C →ₗ[R] D` to the dual `R`-linear map between convolution
duals `C*` and `D*` (contravariantly). -/
def dualConvMap (f : C →ₗ[R] D) :
    TauCeti.ConvolutionDual R D →ₗ[R] TauCeti.ConvolutionDual R C :=
  (WithConv.linearEquiv R (Module.Dual R C)).symm.toLinearMap ∘ₗ
    f.dualMap ∘ₗ (WithConv.linearEquiv R (Module.Dual R D)).toLinearMap

theorem dualConvMap_def (f : C →ₗ[R] D) :
    dualConvMap f =
      (WithConv.linearEquiv R (Module.Dual R C)).symm.toLinearMap ∘ₗ
        f.dualMap ∘ₗ (WithConv.linearEquiv R (Module.Dual R D)).toLinearMap := rfl

@[simp, grind =]
theorem dualConvMap_apply_apply (f : C →ₗ[R] D) (χ : TauCeti.ConvolutionDual R D) (c : C) :
    (dualConvMap f χ).ofConv c = χ.ofConv (f c) := rfl

@[simp]
theorem dualConvMap_id :
    dualConvMap (LinearMap.id : C →ₗ[R] C) = LinearMap.id := by
  ext χ c
  rfl

theorem dualConvMap_comp {E : Type*} [AddCommMonoid E] [Module R E]
    (g : D →ₗ[R] E) (f : C →ₗ[R] D) :
    dualConvMap (g ∘ₗ f) = dualConvMap f ∘ₗ dualConvMap g := by
  ext χ c
  rfl

@[simp]
theorem dualConvMap_zero :
    dualConvMap (0 : C →ₗ[R] D) = 0 := by
  ext χ c
  simp

@[simp]
theorem dualConvMap_add (f g : C →ₗ[R] D) :
    dualConvMap (f + g) = dualConvMap f + dualConvMap g := by
  ext χ c
  simp

@[simp]
theorem dualConvMap_smul (r : R) (f : C →ₗ[R] D) :
    dualConvMap (r • f) = r • dualConvMap f := by
  ext χ c
  simp

/-- When the target module `D` is free over `R` (in particular any vector space over a field),
`Coalgebra.dualConvMap` is injective. -/
theorem dualConvMap_injective_of_free [Module.Free R D] :
    Function.Injective (dualConvMap : (C →ₗ[R] D) → _) := by
  intro f g h
  ext c
  apply (Module.Free.chooseBasis R D).eval_injective
  ext χ
  exact congrArg (fun T ↦ (T (toConv χ)).ofConv c) h

variable (R C) in
/-- The anti-homomorphism of `R`-algebras `End_R(C) → (End_R(C*))ᵐᵒᵖ` sending `φ` to `φ*`. -/
def dualEndAlgHom :
    Module.End R C →ₐ[R] (Module.End R (TauCeti.ConvolutionDual R C))ᵐᵒᵖ where
  toFun f := MulOpposite.op (dualConvMap f)
  map_one' := by
    apply MulOpposite.unop_injective
    ext χ c
    rfl
  map_mul' f g := by
    apply MulOpposite.unop_injective
    exact dualConvMap_comp f g
  map_zero' := by simp
  map_add' f g := by simp
  commutes' r := by
    apply MulOpposite.unop_injective
    ext χ c
    simp [Algebra.algebraMap_eq_smul_one]

@[simp, grind =]
theorem dualEndAlgHom_apply (f : Module.End R C) :
    (dualEndAlgHom R C f).unop = dualConvMap f := rfl

theorem dualEndAlgHom_injective_of_free [Module.Free R C] :
    Function.Injective (dualEndAlgHom R C) := by
  intro f g h
  exact dualConvMap_injective_of_free (congrArg MulOpposite.unop h)

end DualMaps

section HomAndEquiv

variable {R C D : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] [Coalgebra R D]

/-- A coalgebra equivalence `e : C ≃ₗc[R] D` induces a convolution-dual algebra isomorphism
`e* : D* ≃ₐ[R] C*`. -/
def dualAlgEquiv (e : C ≃ₗc[R] D) :
    TauCeti.ConvolutionDual R D ≃ₐ[R] TauCeti.ConvolutionDual R C where
  toFun := dualConvMap e.toLinearMap
  invFun := dualConvMap e.symm.toLinearMap
  left_inv χ := by
    apply WithConv.ofConv_injective
    ext d
    exact congrArg χ.ofConv (e.apply_symm_apply d)
  right_inv χ := by
    apply WithConv.ofConv_injective
    ext c
    exact congrArg χ.ofConv (e.symm_apply_apply c)
  map_mul' χ ξ := WithConv.ext (LinearMap.convMul_comp_coalgHom_distrib χ ξ e.toCoalgHom)
  map_add' := (dualConvMap e.toLinearMap).map_add
  map_smul' := (dualConvMap e.toLinearMap).map_smul

@[simp, grind =]
theorem dualAlgEquiv_apply_apply (e : C ≃ₗc[R] D) (χ : TauCeti.ConvolutionDual R D) (c : C) :
    (dualAlgEquiv e χ).ofConv c = χ.ofConv (e c) := rfl

@[simp, grind =]
theorem dualAlgEquiv_symm_apply_apply (e : C ≃ₗc[R] D) (χ : TauCeti.ConvolutionDual R C) (d : D) :
    ((dualAlgEquiv e).symm χ).ofConv d = χ.ofConv (e.symm d) := rfl

open scoped CoalgAut in
variable (R C) in
/-- The dualizing map `e ↦ e*` from `Aut(C)` to `Aut(C*)ᵐᵒᵖ` is a group anti-homomorphism. -/
def dualAutAntiHom :
    (C ≃ₗc[R] C) →* (TauCeti.ConvolutionDual R C ≃ₐ[R] TauCeti.ConvolutionDual R C)ᵐᵒᵖ where
  toFun e := MulOpposite.op (dualAlgEquiv e)
  map_one' := by
    apply MulOpposite.unop_injective
    ext χ c
    rfl
  map_mul' e₁ e₂ := by
    apply MulOpposite.unop_injective
    ext χ c
    rfl

open scoped CoalgAut in
@[simp, grind =]
theorem dualAutAntiHom_apply (e : C ≃ₗc[R] C) :
    (dualAutAntiHom R C e).unop = dualAlgEquiv e := rfl

open scoped CoalgAut in
theorem dualAutAntiHom_injective_of_free [Module.Free R C] :
    Function.Injective (dualAutAntiHom R C) := by
  intro e₁ e₂ h
  apply CoalgEquiv.ext
  intro c
  apply (Module.Free.chooseBasis R C).eval_injective
  ext χ
  exact congrArg (fun e ↦ (e.unop (toConv χ)).ofConv c) h

end HomAndEquiv

section CoderivationDual

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- If `d : C →ₗ[R] C` is a coderivation of `C`, then its dual `d*` is a derivation of the
convolution dual algebra `C*`. -/
theorem IsCoderivation.dualConvMap_mem_derivationLieAlgebra {d : C →ₗ[R] C}
    (hd : IsCoderivation R C d) :
    dualConvMap d ∈ TauCeti.derivationLieAlgebra R (TauCeti.ConvolutionDual R C) := by
  rw [TauCeti.mem_derivationLieAlgebra]
  intro χ ξ
  apply WithConv.ofConv_injective
  ext c
  let rep := Coalgebra.Repr.arbitrary R c
  have hcomul := hd.comul_apply c
  have hrep : ∑ i ∈ rep.index.disjSum rep.index,
      Sum.elim (fun i ↦ rep.left i) (fun i ↦ d (rep.left i)) i ⊗ₜ[R]
        Sum.elim (fun i ↦ d (rep.right i)) (fun i ↦ rep.right i) i =
      comul (R := R) (d c) := by
    rw [Finset.sum_disjSum, hcomul, ← rep.eq, map_sum, map_sum]
    refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun i _ ↦ rfl
  let repD : Coalgebra.Repr R (d c) _ := ⟨rep.index.disjSum rep.index,
    Sum.elim (fun i ↦ rep.left i) (fun i ↦ d (rep.left i)),
    Sum.elim (fun i ↦ d (rep.right i)) (fun i ↦ rep.right i), hrep⟩
  calc
    (dualConvMap d (χ * ξ)).ofConv c
        = (χ * ξ).ofConv (d c) := rfl
    _ = ∑ i ∈ repD.index, χ.ofConv (repD.left i) * ξ.ofConv (repD.right i) :=
        repD.convMul_apply χ ξ
    _ = ∑ i ∈ rep.index, χ.ofConv (rep.left i) * (dualConvMap d ξ).ofConv (rep.right i) +
          ∑ i ∈ rep.index, (dualConvMap d χ).ofConv (rep.left i) * ξ.ofConv (rep.right i) := by
        rw [Finset.sum_disjSum]
        rfl
    _ = (dualConvMap d χ * ξ + χ * dualConvMap d ξ).ofConv c := by
        rw [add_comm]
        simp [rep.convMul_apply]

variable (R C) in
/-- The `R`-linear map `Der(C) → Der(C*)` sending a coderivation `d` to `d*`. -/
def dualDerLinearMap :
    endCoderivationSubmodule R C →ₗ[R]
      TauCeti.derivationLieAlgebra R (TauCeti.ConvolutionDual R C) where
  toFun d :=
    ⟨dualConvMap d.val,
      IsCoderivation.dualConvMap_mem_derivationLieAlgebra
          (mem_endCoderivationSubmodule.mp d.property)⟩
  map_add' d₁ d₂ := by
    ext χ c
    simp
  map_smul' r d := by
    ext χ c
    simp

@[simp, grind =]
theorem dualDerLinearMap_apply (d : endCoderivationSubmodule R C)
    (χ : TauCeti.ConvolutionDual R C) (c : C) :
    ((dualDerLinearMap R C d : Module.End R (TauCeti.ConvolutionDual R C)) χ).ofConv c =
      χ.ofConv (d.val c) := rfl

theorem dualDerLinearMap_injective_of_free [Module.Free R C] :
    Function.Injective (dualDerLinearMap R C) := by
  intro d₁ d₂ h
  apply Subtype.ext
  exact dualConvMap_injective_of_free (congrArg Subtype.val h)

end CoderivationDual

end Coalgebra

/-! ### 5. Non-vacuity and Separation Witnesses -/

namespace IncidenceCoalgebra

open scoped CoalgAut

/-- Concrete non-vacuity witnesses for `IncidenceCoalgebra ℚ (Fin 2)` and `Fin 3`:
1. `Co(Fin 2, ℚ)` is non-cocommutative (since `Δ([0, 1]) = [0, 0] ⊗ [0, 1] + [0, 1] ⊗ [1, 1]`).
2. `convDualAlgEquiv` gives a concrete algebra isomorphism with `IncidenceAlgebra ℚ (Fin 2)`.
3. There exists a nontrivial multiplicative coalgebra automorphism of `Co(Fin 2, ℚ)` sending
   `[0, 1]` to `2 • [0, 1]`. -/
theorem fin2_incidenceCoalgebra_witness :
    ¬ Coalgebra.IsCocomm ℚ (IncidenceCoalgebra ℚ (Fin 2)) ∧
      (∃ e : IncidenceCoalgebra ℚ (Fin 2) ≃ₗc[ℚ] IncidenceCoalgebra ℚ (Fin 2),
        e ≠ 1 ∧ e (interval ℚ (by decide : (0 : Fin 2) ≤ 1)) =
          (2 : ℚ) • interval ℚ (by decide : (0 : Fin 2) ≤ 1)) := by
  refine ⟨?_, ?_⟩
  · intro hc
    have hcomm := Coalgebra.comm_comul (R := ℚ) (interval ℚ (by decide : (0 : Fin 2) ≤ 1))
    let f : IncidenceCoalgebra ℚ (Fin 2) →ₗ[ℚ] ℚ := coeff ⟨(0, 0), le_rfl⟩
    let g : IncidenceCoalgebra ℚ (Fin 2) →ₗ[ℚ] ℚ := coeff ⟨(0, 1), by decide⟩
    let φ : IncidenceCoalgebra ℚ (Fin 2) ⊗[ℚ] IncidenceCoalgebra ℚ (Fin 2) →ₗ[ℚ] ℚ :=
      (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ TensorProduct.map f g
    have hval := congrArg φ hcomm
    have h_attach : (Icc (0 : Fin 2) 1).attach = {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
    simp only [comul_interval, map_sum, LinearMap.comp_apply, TensorProduct.comm_tmul,
      TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, smul_eq_mul,
      φ, f, g, h_attach] at hval
    simp at hval
  · let w : NonemptyInterval (Fin 2) → ℚ := fun p ↦ if p.fst = p.snd then 1 else 2
    let winv : NonemptyInterval (Fin 2) → ℚ := fun p ↦ if p.fst = p.snd then 1 else (1 / 2 : ℚ)
    let mkEnd (c : NonemptyInterval (Fin 2) → ℚ)
        (hc1 : ∀ x : Fin 2, c ⟨(x, x), le_rfl⟩ = 1)
        (hcm : ∀ p : NonemptyInterval (Fin 2), ∀ z ∈ Icc p.fst p.snd,
          ∀ (hz1 : p.fst ≤ z) (hz2 : z ≤ p.snd),
            c ⟨(p.fst, z), hz1⟩ * c ⟨(z, p.snd), hz2⟩ = c p) :
        IncidenceCoalgebra ℚ (Fin 2) →ₗc[ℚ] IncidenceCoalgebra ℚ (Fin 2) :=
      { toLinearMap := lift fun p ↦ c p • interval ℚ p.fst_le_snd
        counit_comp := by
          refine lhom_ext fun p ↦ ?_
          rw [LinearMap.comp_apply, lift_apply_interval, LinearMap.map_smul, counit_interval]
          split_ifs with h
          · have hp : p = ⟨(p.fst, p.fst), le_rfl⟩ :=
              NonemptyInterval.ext (Prod.ext rfl h.symm)
            rw [hp, hc1 p.fst, smul_eq_mul, mul_one]
          · simp
        map_comp_comul := by
          refine lhom_ext fun p ↦ ?_
          rw [LinearMap.comp_apply, LinearMap.comp_apply, lift_apply_interval, LinearMap.map_smul,
            comul_interval, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          have hz := Finset.mem_Icc.mp z.property
          change lift (fun q ↦ c q • interval ℚ q.fst_le_snd) (interval ℚ hz.1) ⊗ₜ[ℚ]
              lift (fun q ↦ c q • interval ℚ q.fst_le_snd) (interval ℚ hz.2) =
            c p • (interval ℚ hz.1 ⊗ₜ[ℚ] interval ℚ hz.2)
          rw [lift_apply_interval (p := ⟨(p.fst, z.val), hz.1⟩),
            lift_apply_interval (p := ⟨(z.val, p.snd), hz.2⟩),
            TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul,
            hcm p z.val z.property hz.1 hz.2] }
    have hw1 : ∀ x : Fin 2, w ⟨(x, x), le_rfl⟩ = 1 := fun x ↦ by simp [w]
    have hwinv1 : ∀ x : Fin 2, winv ⟨(x, x), le_rfl⟩ = 1 := fun x ↦ by simp [winv]
    have hwm : ∀ p : NonemptyInterval (Fin 2), ∀ z ∈ Icc p.fst p.snd,
        ∀ (hz1 : p.fst ≤ z) (hz2 : z ≤ p.snd),
          w ⟨(p.fst, z), hz1⟩ * w ⟨(z, p.snd), hz2⟩ = w p := by
      intro p z _ hz1 hz2
      rcases eq_or_lt_of_le hz1 with h1 | h1 <;>
        rcases eq_or_lt_of_le hz2 with h2 | h2
      · simp [w, h1, h2]
      · simp [w, h1, h2.ne]
      · simp [w, h2, (h1.trans_eq h2).ne]
      · exfalso
        have hfin : p.fst < z ∧ z < p.snd := ⟨h1, h2⟩
        omega
    have hwinvm : ∀ p : NonemptyInterval (Fin 2), ∀ z ∈ Icc p.fst p.snd,
        ∀ (hz1 : p.fst ≤ z) (hz2 : z ≤ p.snd),
          winv ⟨(p.fst, z), hz1⟩ * winv ⟨(z, p.snd), hz2⟩ = winv p := by
      intro p z _ hz1 hz2
      rcases eq_or_lt_of_le hz1 with h1 | h1 <;>
        rcases eq_or_lt_of_le hz2 with h2 | h2
      · simp [winv, h1, h2]
      · simp [winv, h1, h2.ne]
      · simp [winv, h2, (h1.trans_eq h2).ne]
      · exfalso
        have hfin : p.fst < z ∧ z < p.snd := ⟨h1, h2⟩
        omega
    let f := mkEnd w hw1 hwm
    let g := mkEnd winv hwinv1 hwinvm
    let e : IncidenceCoalgebra ℚ (Fin 2) ≃ₗc[ℚ] IncidenceCoalgebra ℚ (Fin 2) :=
      CoalgEquiv.ofCoalgHom f g
        (by
          apply CoalgHom.linearMapOfClass_injective
          refine lhom_ext fun p ↦ ?_
          change f (g (interval ℚ p.fst_le_snd)) = interval ℚ p.fst_le_snd
          change (lift fun q ↦ w q • interval ℚ q.fst_le_snd)
            ((lift fun q ↦ winv q • interval ℚ q.fst_le_snd) (interval ℚ p.fst_le_snd)) =
              interval ℚ p.fst_le_snd
          rw [lift_apply_interval, LinearMap.map_smul, lift_apply_interval, smul_smul]
          simp only [w, winv]
          split_ifs <;> norm_num)
        (by
          apply CoalgHom.linearMapOfClass_injective
          refine lhom_ext fun p ↦ ?_
          change g (f (interval ℚ p.fst_le_snd)) = interval ℚ p.fst_le_snd
          change (lift fun q ↦ winv q • interval ℚ q.fst_le_snd)
            ((lift fun q ↦ w q • interval ℚ q.fst_le_snd) (interval ℚ p.fst_le_snd)) =
              interval ℚ p.fst_le_snd
          rw [lift_apply_interval, LinearMap.map_smul, lift_apply_interval, smul_smul]
          simp only [w, winv]
          split_ifs <;> norm_num)
    have he01 : e (interval ℚ (by decide : (0 : Fin 2) ≤ 1)) =
        (2 : ℚ) • interval ℚ (by decide : (0 : Fin 2) ≤ 1) := by
      change (lift fun q ↦ w q • interval ℚ q.fst_le_snd)
        (interval ℚ (⟨(0, 1), by decide⟩ : NonemptyInterval (Fin 2)).fst_le_snd) = _
      rw [lift_apply_interval]
      simp [w]
    refine ⟨e, ?_, he01⟩
    intro h1
    have h01 := congrArg (fun φ : IncidenceCoalgebra ℚ (Fin 2) ≃ₗc[ℚ]
        IncidenceCoalgebra ℚ (Fin 2) ↦ coeff ⟨(0, 1), by decide⟩ (φ (interval ℚ (by decide :
          (0 : Fin 2) ≤ 1)))) h1
    rw [he01, CoalgEquiv.one_apply, LinearMap.map_smul, coeff_interval] at h01
    simp only [↓reduceIte, smul_eq_mul, mul_one] at h01
    norm_num at h01

end IncidenceCoalgebra

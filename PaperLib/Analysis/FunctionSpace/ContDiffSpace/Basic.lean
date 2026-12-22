module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Data.Sym.Card

/-!
# Normed Spaces of `C^m` Maps on Compact Domains and Multi-Index Calculus

For a natural number `m : ℕ`, a real normed space `E`, a subset `U : Set E`, and a real normed
space `F`, `PaperLib.ContDiffCompactMap m U F` bundles functions `U → F` whose canonical
zero-extension to `E` is `C^m` on `U`. Under `[CompactSpace U]` and
`[Fact (m = 0 ∨ UniqueDiffOn ℝ U)]`, the sum of supremum norms of iterated Fréchet derivatives up
to order `m`,
`‖f‖ = ∑ k ∈ Finset.range (m + 1), sSup ((fun u : U ↦ ‖f.derivWithin k u‖) '' Set.univ)`,
equips `PaperLib.ContDiffCompactMap m U F` with a `NormedAddCommGroup` and `NormedSpace ℝ`
structure (completeness on compact convex domains is established in
`PaperLib.Analysis.FunctionSpace.ContDiffSpace.Completeness`).

For Euclidean domains `U : Set (EuclideanSpace ℝ (Fin d))`, canonical multi-index words
`PaperLib.ContDiffCompactMap.wordOfMultiIndex` and coordinate partial derivatives
`PaperLib.ContDiffCompactMap.multiIndexDerivWithin` are developed together with the
stars-and-bars dimension identity `PaperLib.ContDiffCompactMap.card_multiIndex_le`.

## Main definitions

* `PaperLib.ContDiffCompactMap`: bundled `C^m` maps on `U : Set E` valued in `F`.
* `PaperLib.ContDiffCompactMap.toContinuousMap`,
  `PaperLib.ContDiffCompactMap.mkOfContDiffOn`,
  `PaperLib.ContDiffCompactMap.mkOfContDiff`,
  `PaperLib.ContDiffCompactMap.ofLe`: forgetful map to `C(U, F)`, constructors from
  `ContDiffOn`/`ContDiff`, and order-lowering inclusion.
* `PaperLib.ContDiffCompactMap.derivWithin`: the `k`-th iterated Fréchet derivative within `U`.
* `PaperLib.ContDiffCompactMap.instNorm`,
  `PaperLib.ContDiffCompactMap.instNormedAddCommGroup`,
  `PaperLib.ContDiffCompactMap.instNormedSpace`: `C^m` norm and normed vector space instances.
* `PaperLib.ContDiffCompactMap.toContinuousMapCLM`,
  `PaperLib.ContDiffCompactMap.ofLeCLM`: continuous linear inclusion into `C(U, F)` and
  order-lowering continuous linear map.
* `PaperLib.ContDiffCompactMap.wordOfMultiIndex`,
  `PaperLib.ContDiffCompactMap.multiIndexDerivWithin`: canonical coordinate words and
  multi-index partial derivatives on Euclidean domains.

## Main results

* `PaperLib.ContDiffCompactMap.derivWithin_add`,
  `PaperLib.ContDiffCompactMap.derivWithin_neg`,
  `PaperLib.ContDiffCompactMap.derivWithin_sub`,
  `PaperLib.ContDiffCompactMap.derivWithin_smul`,
  `PaperLib.ContDiffCompactMap.continuous_derivWithin`: linearity and continuity of `derivWithin`.
* `PaperLib.ContDiffCompactMap.norm_derivWithin_le`,
  `PaperLib.ContDiffCompactMap.norm_apply_le`,
  `PaperLib.ContDiffCompactMap.norm_le_sum_bound`,
  `PaperLib.ContDiffCompactMap.continuous_eval`,
  `PaperLib.ContDiffCompactMap.continuous_derivWithin_prod`: norm bounds and joint continuity of
  evaluation and iterated derivatives.
* `PaperLib.ContDiffCompactMap.card_multiIndex_le`: stars-and-bars multi-index count
  `Nat.choose (m + d) d`.

## References

* H. Whitney, *Analytic extensions of differentiable functions defined in closed sets*, Trans.
  Amer. Math. Soc. 36 (1934), 63–89, doi:10.1090/s0002-9947-1934-1501735-3.
* H. Brézis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, doi:10.1007/978-0-387-70914-7.
* K. Yosida, *Functional Analysis*, Springer, 1965, doi:10.1007/978-3-642-52814-9.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003,
  doi:10.1007/978-3-642-61497-2.
* Jochen Schmid, Miltiadis Poursanidis, *Approximate solutions of convex semi-infinite
  optimization problems in finitely many iterations*, arXiv:2105.08417 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff

namespace PaperLib

/-- Bundled `C^m` maps on a subset `U : Set E` valued in `F`, defined by `ContDiffOn ℝ m` of the
canonical zero-extension `Function.extend Subtype.val toFun 0`. -/
structure ContDiffCompactMap (m : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The underlying function on `U`. Use coercion `⇑f` instead. -/
  toFun : U → F
  /-- `C^m` regularity on `U` of the zero-extended map. -/
  contDiffOn' : ContDiffOn ℝ m (Function.extend Subtype.val toFun 0) U

namespace ContDiffCompactMap

section Basic

variable {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `FunLike` coercion of a `ContDiffCompactMap m U F` to a function `U → F`. -/
instance instFunLike : FunLike (ContDiffCompactMap m U F) U F where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Agreement between the structure projection `toFun` and `FunLike` coercion. -/
theorem toFun_eq_coe (f : ContDiffCompactMap m U F) : f.toFun = ⇑f :=
  rfl

/-- Extensionality by pointwise equality on `U`. -/
@[ext]
theorem ext {f g : ContDiffCompactMap m U F} (h : ∀ u : U, f u = g u) : f = g :=
  DFunLike.ext f g h

/-- The canonical zero-extension of `f` to `E` is `C^m` on `U`. -/
protected theorem contDiffOn (f : ContDiffCompactMap m U F) :
    ContDiffOn ℝ m (Function.extend Subtype.val f 0) U :=
  f.contDiffOn'

/-- Every `ContDiffCompactMap` is continuous on `U`. -/
@[fun_prop]
protected theorem continuous (f : ContDiffCompactMap m U F) : Continuous f := by
  have hc : Continuous (fun u : U ↦ Function.extend Subtype.val f 0 u.val) :=
    continuousOn_iff_continuous_domRestrict.mp f.contDiffOn.continuousOn
  simpa only [Subtype.val_injective.extend_apply] using hc

/-- The underlying continuous map `U → F`. -/
@[expose] def toContinuousMap (f : ContDiffCompactMap m U F) : C(U, F) :=
  ⟨f, f.continuous⟩

@[simp]
theorem coe_toContinuousMap (f : ContDiffCompactMap m U F) :
    (f.toContinuousMap : U → F) = f :=
  rfl

theorem toContinuousMap_apply (f : ContDiffCompactMap m U F) (u : U) :
    f.toContinuousMap u = f u :=
  rfl

/-- Construct a `ContDiffCompactMap` from an ambient map `g : E → F` that is `C^m` on `U`. -/
@[expose] def mkOfContDiffOn (m : ℕ) (U : Set E) {g : E → F} (hg : ContDiffOn ℝ m g U) :
    ContDiffCompactMap m U F where
  toFun u := g u.val
  contDiffOn' := hg.congr fun x hx ↦
    Subtype.val_injective.extend_apply (fun u : U ↦ g u.val) 0 ⟨x, hx⟩

@[simp]
theorem coe_mkOfContDiffOn (m : ℕ) (U : Set E) {g : E → F} (hg : ContDiffOn ℝ m g U) :
    ((mkOfContDiffOn m U hg : ContDiffCompactMap m U F) : U → F) = fun u : U ↦ g u.val :=
  rfl

theorem mkOfContDiffOn_apply (m : ℕ) (U : Set E) {g : E → F} (hg : ContDiffOn ℝ m g U) (u : U) :
    mkOfContDiffOn m U hg u = g u.val :=
  rfl

/-- Construct a `ContDiffCompactMap` from a globally `C^m` map `g : E → F`. -/
@[expose] def mkOfContDiff (m : ℕ) (U : Set E) {g : E → F} (hg : ContDiff ℝ m g) :
    ContDiffCompactMap m U F :=
  mkOfContDiffOn m U hg.contDiffOn

@[simp]
theorem coe_mkOfContDiff (m : ℕ) (U : Set E) {g : E → F} (hg : ContDiff ℝ m g) :
    ((mkOfContDiff m U hg : ContDiffCompactMap m U F) : U → F) = fun u : U ↦ g u.val :=
  rfl

theorem mkOfContDiff_apply (m : ℕ) (U : Set E) {g : E → F} (hg : ContDiff ℝ m g) (u : U) :
    mkOfContDiff m U hg u = g u.val :=
  rfl

/-- Lower the differentiability order of a `ContDiffCompactMap` along `m ≤ n`. -/
@[expose] def ofLe (hmn : m ≤ n) (f : ContDiffCompactMap n U F) : ContDiffCompactMap m U F where
  toFun := f
  contDiffOn' := f.contDiffOn.of_le (by exact_mod_cast hmn)

@[simp]
theorem coe_ofLe (hmn : m ≤ n) (f : ContDiffCompactMap n U F) :
    ((ofLe hmn f : ContDiffCompactMap m U F) : U → F) = f :=
  rfl

theorem ofLe_apply (hmn : m ≤ n) (f : ContDiffCompactMap n U F) (u : U) :
    ofLe hmn f u = f u :=
  rfl

/-- The order-lowering inclusion `ofLe hmn` is injective. -/
theorem ofLe_injective (hmn : m ≤ n) :
    Function.Injective (ofLe (U := U) (F := F) hmn) :=
  fun _ _ h ↦ ext fun u ↦ DFunLike.congr_fun h u

end Basic

section Algebra

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem extend_add_eqOn (f g : ContDiffCompactMap m U F) :
    EqOn (Function.extend Subtype.val (⇑f + ⇑g) 0)
      (Function.extend Subtype.val ⇑f 0 + Function.extend Subtype.val ⇑g 0) U := fun x hx ↦ by
  simp [Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩]

private theorem extend_neg_eqOn (f : ContDiffCompactMap m U F) :
    EqOn (Function.extend Subtype.val (-⇑f) 0) (-Function.extend Subtype.val ⇑f 0) U :=
  fun x hx ↦ by simp [Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩]

private theorem extend_sub_eqOn (f g : ContDiffCompactMap m U F) :
    EqOn (Function.extend Subtype.val (⇑f - ⇑g) 0)
      (Function.extend Subtype.val ⇑f 0 - Function.extend Subtype.val ⇑g 0) U := fun x hx ↦ by
  simp [Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩]

private theorem extend_smul_eqOn {R : Type*} [SMul R F] (c : R) (f : ContDiffCompactMap m U F) :
    EqOn (Function.extend Subtype.val (c • ⇑f) 0) (c • Function.extend Subtype.val ⇑f 0) U :=
  fun x hx ↦ by simp [Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩]

/-- Pointwise zero map in `ContDiffCompactMap m U F`. -/
instance instZero : Zero (ContDiffCompactMap m U F) where
  zero :=
    ⟨0, (contDiffOn_const (c := (0 : F))).congr fun x hx ↦ by
      simp [Subtype.val_injective.extend_apply (0 : U → F) 0 ⟨x, hx⟩]⟩

/-- Pointwise addition of `ContDiffCompactMap`s. -/
instance instAdd : Add (ContDiffCompactMap m U F) where
  add f g :=
    ⟨f + g, (ContDiffOn.add f.contDiffOn g.contDiffOn).congr fun x hx ↦ by
      simp [Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩]⟩

/-- Pointwise negation of a `ContDiffCompactMap`. -/
instance instNeg : Neg (ContDiffCompactMap m U F) where
  neg f :=
    ⟨-f, (ContDiffOn.neg f.contDiffOn).congr fun x hx ↦ by
      simp [Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩]⟩

/-- Pointwise subtraction of `ContDiffCompactMap`s. -/
instance instSub : Sub (ContDiffCompactMap m U F) where
  sub f g :=
    ⟨f - g, (ContDiffOn.sub f.contDiffOn g.contDiffOn).congr fun x hx ↦ by
      simp [Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩]⟩

/-- Pointwise `ℝ`-scalar multiplication on `ContDiffCompactMap m U F`. -/
instance instSMulReal : SMul ℝ (ContDiffCompactMap m U F) where
  smul c f :=
    ⟨c • ⇑f, (ContDiffOn.const_smul c f.contDiffOn).congr fun x hx ↦ by
      simp [Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩]⟩

/-- Pointwise `ℕ`-scalar multiplication on `ContDiffCompactMap m U F`. -/
instance instSMulNat : SMul ℕ (ContDiffCompactMap m U F) where
  smul k f :=
    ⟨k • ⇑f, by
      have hc : ContDiffOn ℝ m ((k : ℝ) • Function.extend Subtype.val ⇑f 0) U :=
        ContDiffOn.const_smul (k : ℝ) f.contDiffOn
      refine hc.congr fun x hx ↦ ?_
      simp [Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩, Nat.cast_smul_eq_nsmul]⟩

/-- Pointwise `ℤ`-scalar multiplication on `ContDiffCompactMap m U F`. -/
instance instSMulInt : SMul ℤ (ContDiffCompactMap m U F) where
  smul k f :=
    ⟨k • ⇑f, by
      have hc : ContDiffOn ℝ m ((k : ℝ) • Function.extend Subtype.val ⇑f 0) U :=
        ContDiffOn.const_smul (k : ℝ) f.contDiffOn
      refine hc.congr fun x hx ↦ ?_
      simp [Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩, Int.cast_smul_eq_zsmul]⟩

@[simp]
theorem coe_zero : ((0 : ContDiffCompactMap m U F) : U → F) = 0 :=
  rfl

@[simp]
theorem zero_apply (u : U) : (0 : ContDiffCompactMap m U F) u = 0 :=
  rfl

/-- Coercion of `f + g` to `U → F` is pointwise addition. -/
theorem coe_add (f g : ContDiffCompactMap m U F) : (⇑(f + g) : U → F) = ⇑f + ⇑g :=
  rfl

@[simp]
theorem add_apply (f g : ContDiffCompactMap m U F) (u : U) : (f + g) u = f u + g u :=
  rfl

/-- Coercion of `-f` to `U → F` is pointwise negation. -/
theorem coe_neg (f : ContDiffCompactMap m U F) : (⇑(-f) : U → F) = -⇑f :=
  rfl

@[simp]
theorem neg_apply (f : ContDiffCompactMap m U F) (u : U) : (-f) u = -f u :=
  rfl

/-- Coercion of `f - g` to `U → F` is pointwise subtraction. -/
theorem coe_sub (f g : ContDiffCompactMap m U F) : (⇑(f - g) : U → F) = ⇑f - ⇑g :=
  rfl

@[simp]
theorem sub_apply (f g : ContDiffCompactMap m U F) (u : U) : (f - g) u = f u - g u :=
  rfl

/-- Coercion of `c • f` to `U → F` is pointwise scalar multiplication. -/
theorem coe_smul (c : ℝ) (f : ContDiffCompactMap m U F) : (⇑(c • f) : U → F) = c • ⇑f :=
  rfl

@[simp]
theorem smul_apply (c : ℝ) (f : ContDiffCompactMap m U F) (u : U) : (c • f) u = c • f u :=
  rfl

/-- Pointwise additive commutative group structure on `ContDiffCompactMap m U F`. -/
instance instAddCommGroup : AddCommGroup (ContDiffCompactMap m U F) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise `ℝ`-module structure on `ContDiffCompactMap m U F`. -/
instance instModule : Module ℝ (ContDiffCompactMap m U F) :=
  DFunLike.coe_injective.module ℝ
    ({ toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } :
      ContDiffCompactMap m U F →+ (U → F))
    coe_smul

end Algebra

section DerivWithin

variable {m n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Automatic `Fact (0 = 0 ∨ UniqueDiffOn ℝ U)` instance at order `m = 0`. -/
scoped instance instFactZeroOrUniqueDiffOnZero (U : Set E) :
    Fact ((0 : ℕ) = 0 ∨ UniqueDiffOn ℝ U) :=
  ⟨Or.inl rfl⟩

/-- Lift `Fact (UniqueDiffOn ℝ U)` to `Fact (m = 0 ∨ UniqueDiffOn ℝ U)` for any `m : ℕ`. -/
scoped instance instFactZeroOrUniqueDiffOnOfUniqueDiffOn (m : ℕ) (U : Set E)
    [hU : Fact (UniqueDiffOn ℝ U)] : Fact (m = 0 ∨ UniqueDiffOn ℝ U) :=
  ⟨Or.inr hU.out⟩

/-- Synthesize `Fact (m = 0 ∨ UniqueDiffOn ℝ U)` on convex sets with nonempty interior for `m ≥ 1`.
-/
scoped instance instFactZeroOrUniqueDiffOnOfConvex (m : ℕ) (U : Set E)
    [hconv : Fact (Convex ℝ U)] [hint : Fact (m = 0 ∨ (interior U).Nonempty)] :
    Fact (m = 0 ∨ UniqueDiffOn ℝ U) :=
  ⟨hint.out.imp id fun h ↦ uniqueDiffOn_convex hconv.out h⟩

/-- Lift `Fact (interior U).Nonempty` to `Fact (m = 0 ∨ (interior U).Nonempty)` for any `m : ℕ`. -/
scoped instance instFactZeroOrNonemptyInteriorOfNonemptyInterior (m : ℕ) (U : Set E)
    [hint : Fact (interior U).Nonempty] : Fact (m = 0 ∨ (interior U).Nonempty) :=
  ⟨Or.inr hint.out⟩

/-- The `k`-th iterated Fréchet derivative of `f` within `U` at `u : U`, defined via the canonical
zero extension `Function.extend Subtype.val f 0`. -/
@[expose] def derivWithin (f : ContDiffCompactMap m U F) (k : ℕ) (u : U) : E [×k]→L[ℝ] F :=
  iteratedFDerivWithin ℝ k (Function.extend Subtype.val f 0) U u

/-- Definitional expansion of `ContDiffCompactMap.derivWithin`. -/
theorem derivWithin_def (f : ContDiffCompactMap m U F) (k : ℕ) (u : U) :
    f.derivWithin k u = iteratedFDerivWithin ℝ k (Function.extend Subtype.val f 0) U u :=
  rfl

@[simp]
theorem derivWithin_zero_apply (f : ContDiffCompactMap m U F) (u : U) (v : Fin 0 → E) :
    f.derivWithin 0 u v = f u := by
  simp [derivWithin]

@[simp]
theorem norm_derivWithin_zero (f : ContDiffCompactMap m U F) (u : U) :
    ‖f.derivWithin 0 u‖ = ‖f u‖ := by
  rw [derivWithin_def, norm_iteratedFDerivWithin_zero, Subtype.val_injective.extend_apply]

/-- For any ambient function `g : E → F` agreeing with `f` on `U`, `f.derivWithin k u` coincides
with `iteratedFDerivWithin ℝ k g U u`. -/
theorem derivWithin_eq_iteratedFDerivWithin (f : ContDiffCompactMap m U F) {g : E → F}
    (hg : ∀ u : U, g u = f u) (k : ℕ) (u : U) :
    f.derivWithin k u = iteratedFDerivWithin ℝ k g U u :=
  iteratedFDerivWithin_congr (fun x hx ↦ by
    rw [Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩]
    exact (hg ⟨x, hx⟩).symm) u.property k

@[simp]
theorem derivWithin_mkOfContDiffOn (m : ℕ) (U : Set E) {g : E → F} (hg : ContDiffOn ℝ m g U)
    (k : ℕ) (u : U) :
    (mkOfContDiffOn m U hg).derivWithin k u = iteratedFDerivWithin ℝ k g U u :=
  derivWithin_eq_iteratedFDerivWithin _ (fun _ ↦ rfl) k u

/-- For a globally `C^m` map `g : E → F` and `k ≤ m` under `m = 0 ∨ UniqueDiffOn ℝ U`,
`(mkOfContDiff m U hg).derivWithin k u` coincides with the ambient `iteratedFDeriv ℝ k g u`. -/
theorem derivWithin_mkOfContDiff [hU : Fact (m = 0 ∨ UniqueDiffOn ℝ U)] (hk : k ≤ m)
    {g : E → F} (hg : ContDiff ℝ m g) (u : U) :
    (mkOfContDiff m U hg).derivWithin k u = iteratedFDeriv ℝ k g u := by
  rw [mkOfContDiff, derivWithin_mkOfContDiffOn]
  rcases hU.out with rfl | hU'
  · obtain rfl : k = 0 := Nat.le_zero.mp hk
    rfl
  · exact iteratedFDerivWithin_eq_iteratedFDeriv hU' (hg.contDiffAt.of_le (by exact_mod_cast hk))
      u.property

@[simp]
theorem derivWithin_ofLe (hmn : m ≤ n) (f : ContDiffCompactMap n U F) (k : ℕ) (u : U) :
    (ofLe hmn f).derivWithin k u = f.derivWithin k u :=
  rfl

@[simp]
theorem derivWithin_zero_eq (k : ℕ) (u : U) :
    (0 : ContDiffCompactMap m U F).derivWithin k u = 0 := by
  rw [derivWithin_eq_iteratedFDerivWithin (0 : ContDiffCompactMap m U F) (g := 0)
    (fun _ ↦ rfl) k u, iteratedFDerivWithin_zero, Pi.zero_apply]

/-- Additivity of `derivWithin k` for `k ≤ m` under `m = 0 ∨ UniqueDiffOn ℝ U`. -/
theorem derivWithin_add [hU : Fact (m = 0 ∨ UniqueDiffOn ℝ U)] (hk : k ≤ m)
    (f g : ContDiffCompactMap m U F) (u : U) :
    (f + g).derivWithin k u = f.derivWithin k u + g.derivWithin k u := by
  rcases hU.out with rfl | hU'
  · obtain rfl : k = 0 := Nat.le_zero.mp hk
    ext v; simp
  · rw [derivWithin_def, coe_add, iteratedFDerivWithin_congr (extend_add_eqOn f g) u.property,
      iteratedFDerivWithin_add_apply ((f.contDiffOn u u.property).of_le (by exact_mod_cast hk))
        ((g.contDiffOn u u.property).of_le (by exact_mod_cast hk)) hU' u.property]
    rfl

/-- Compatibility of `derivWithin k` with negation for `k ≤ m` under `m = 0 ∨ UniqueDiffOn ℝ U`. -/
theorem derivWithin_neg [hU : Fact (m = 0 ∨ UniqueDiffOn ℝ U)] (hk : k ≤ m)
    (f : ContDiffCompactMap m U F) (u : U) :
    (-f).derivWithin k u = -f.derivWithin k u := by
  rcases hU.out with rfl | hU'
  · obtain rfl : k = 0 := Nat.le_zero.mp hk
    ext v; simp
  · rw [derivWithin_def, coe_neg, iteratedFDerivWithin_congr (extend_neg_eqOn f) u.property,
      iteratedFDerivWithin_neg_apply hU' u.property]
    rfl

/-- Compatibility of `derivWithin k` with subtraction for `k ≤ m` under `m = 0 ∨ UniqueDiffOn ℝ U`.
-/
theorem derivWithin_sub [hU : Fact (m = 0 ∨ UniqueDiffOn ℝ U)] (hk : k ≤ m)
    (f g : ContDiffCompactMap m U F) (u : U) :
    (f - g).derivWithin k u = f.derivWithin k u - g.derivWithin k u := by
  rcases hU.out with rfl | hU'
  · obtain rfl : k = 0 := Nat.le_zero.mp hk
    ext v; simp
  · rw [derivWithin_def, coe_sub, iteratedFDerivWithin_congr (extend_sub_eqOn f g) u.property,
      iteratedFDerivWithin_sub_apply ((f.contDiffOn u u.property).of_le (by exact_mod_cast hk))
        ((g.contDiffOn u u.property).of_le (by exact_mod_cast hk)) hU' u.property]
    rfl

/-- Scalar homogeneity of `derivWithin k` for `k ≤ m` under `m = 0 ∨ UniqueDiffOn ℝ U`. -/
theorem derivWithin_smul [hU : Fact (m = 0 ∨ UniqueDiffOn ℝ U)] (hk : k ≤ m)
    (c : ℝ) (f : ContDiffCompactMap m U F) (u : U) :
    (c • f).derivWithin k u = c • f.derivWithin k u := by
  rcases hU.out with rfl | hU'
  · obtain rfl : k = 0 := Nat.le_zero.mp hk
    ext v; simp
  · rw [derivWithin_def, coe_smul, iteratedFDerivWithin_congr (extend_smul_eqOn c f) u.property,
      iteratedFDerivWithin_const_smul_apply ((f.contDiffOn u u.property).of_le
        (by exact_mod_cast hk))
        hU' u.property]
    rfl

/-- Each iterated derivative field `u ↦ f.derivWithin k u` of order `k ≤ m` is continuous on `U`.
-/
@[fun_prop]
theorem continuous_derivWithin [hU : Fact (m = 0 ∨ UniqueDiffOn ℝ U)] (hk : k ≤ m)
    (f : ContDiffCompactMap m U F) : Continuous (fun u : U ↦ f.derivWithin k u) := by
  rcases hU.out with rfl | hU'
  · obtain rfl : k = 0 := Nat.le_zero.mp hk
    have h0 : (fun u : U ↦ f.derivWithin 0 u) =
        (continuousMultilinearCurryFin0 ℝ E F).symm ∘ f := by
      ext u v; simp
    rw [h0]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp f.continuous
  · exact continuousOn_iff_continuous_domRestrict.mp
      (f.contDiffOn.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hU')

end DerivWithin

section NormedSpace

variable {m n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `C^m(U, F)` norm: sum over `0 ≤ k ≤ m` of the supremum operator norms of `derivWithin k`.
-/
instance instNorm : Norm (ContDiffCompactMap m U F) where
  norm f := ∑ k ∈ Finset.range (m + 1), sSup ((fun u : U ↦ ‖f.derivWithin k u‖) '' Set.univ)

/-- Definitional expansion of the `C^m(U, F)` norm on `ContDiffCompactMap m U F`. -/
theorem norm_def (f : ContDiffCompactMap m U F) :
    ‖f‖ = ∑ k ∈ Finset.range (m + 1), sSup ((fun u : U ↦ ‖f.derivWithin k u‖) '' Set.univ) :=
  rfl

/-- If `‖f.derivWithin k u‖ ≤ C k` uniformly on `U` with `0 ≤ C k` for all `k ≤ m`, then
`‖f‖ ≤ ∑ k ∈ Finset.range (m + 1), C k`. -/
theorem norm_le_sum_bound (f : ContDiffCompactMap m U F) {C : ℕ → ℝ}
    (hC0 : ∀ k ≤ m, 0 ≤ C k) (hC : ∀ k ≤ m, ∀ u : U, ‖f.derivWithin k u‖ ≤ C k) :
    ‖f‖ ≤ ∑ k ∈ Finset.range (m + 1), C k := by
  rw [norm_def]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases isEmpty_or_nonempty U with hU | ⟨⟨u₀⟩⟩
  · simp [Set.univ_eq_empty_iff.mpr hU, hC0 k hkm]
  · refine csSup_le ⟨‖f.derivWithin k u₀‖, u₀, Set.mem_univ _, rfl⟩ ?_
    rintro _ ⟨u, -, rfl⟩
    exact hC k hkm u

private theorem sSup_derivWithin_nonneg [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    (f : ContDiffCompactMap m U F) {k : ℕ} (hk : k ≤ m) :
    0 ≤ sSup ((fun u : U ↦ ‖f.derivWithin k u‖) '' Set.univ) := by
  rcases isEmpty_or_nonempty U with hU | ⟨⟨u₀⟩⟩
  · simp [Set.univ_eq_empty_iff.mpr hU]
  · exact (norm_nonneg _).trans (le_csSup
      ((isCompact_univ.image (f.continuous_derivWithin hk).norm).bddAbove)
      ⟨u₀, Set.mem_univ _, rfl⟩)

/-- On `m = 0`, the `ContDiffCompactMap` norm agrees with the uniform norm on `C(U, F)`. -/
theorem norm_zero_order_eq_toContinuousMap [CompactSpace U]
    (f : ContDiffCompactMap 0 U F) : ‖f‖ = ‖f.toContinuousMap‖ := by
  rw [norm_def, Finset.range_one, Finset.sum_singleton, ContinuousMap.norm_eq_iSup_norm]
  rcases isEmpty_or_nonempty U with hU | ⟨⟨u₀⟩⟩
  · simp [Set.range_eq_empty, iSup]
  · have heq : (fun u : U ↦ ‖f.derivWithin 0 u‖) '' Set.univ =
        Set.range (fun u : U ↦ ‖f.toContinuousMap u‖) := by
      ext y; simp [toContinuousMap_apply]
    rw [heq, iSup]

variable [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]

/-- `NormedAddCommGroup` structure on `ContDiffCompactMap m U F` induced by the sum of supremum
operator norms of `derivWithin k` for `0 ≤ k ≤ m`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ContDiffCompactMap m U F) :=
  have hnonneg (f : ContDiffCompactMap m U F) {j : ℕ} (hj : j ≤ m) :
      0 ≤ sSup ((fun u : U ↦ ‖f.derivWithin j u‖) '' Set.univ) := by
    rcases isEmpty_or_nonempty U with hU | ⟨⟨u₀⟩⟩
    · simp [Set.univ_eq_empty_iff.mpr hU]
    · exact (norm_nonneg _).trans (le_csSup
        ((isCompact_univ.image (f.continuous_derivWithin hj).norm).bddAbove)
        ⟨u₀, Set.mem_univ _, rfl⟩)
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun f ↦ Finset.sum_nonneg fun j hj ↦
        hnonneg f (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      norm_smul := fun c f ↦ by
        simp only [norm_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rcases isEmpty_or_nonempty U with hU | ⟨⟨u₀⟩⟩
        · simp [Set.univ_eq_empty_iff.mpr hU]
        · have hbdd : BddAbove ((fun u : U ↦ ‖f.derivWithin j u‖) '' Set.univ) :=
            (isCompact_univ.image (f.continuous_derivWithin hjm).norm).bddAbove
          have hbdd_c : BddAbove ((fun u : U ↦ ‖(c • f).derivWithin j u‖) '' Set.univ) :=
            (isCompact_univ.image ((c • f).continuous_derivWithin hjm).norm).bddAbove
          have hne : ((fun u : U ↦ ‖f.derivWithin j u‖) '' Set.univ).Nonempty :=
            ⟨‖f.derivWithin j u₀‖, u₀, Set.mem_univ _, rfl⟩
          rcases eq_or_lt_of_le (norm_nonneg c) with hc0 | hcpos
          · have hcz : c = 0 := norm_eq_zero.mp hc0.symm
            subst hcz
            rw [zero_smul, norm_zero, zero_mul]
            have himg : ((fun u : U ↦ ‖(0 : ContDiffCompactMap m U F).derivWithin j u‖) ''
                Set.univ) = {0} := by
              ext y
              simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff,
                derivWithin_zero_eq, norm_zero]
              exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨u₀, h.symm⟩⟩
            rw [himg, csSup_singleton]
          · refine le_antisymm ?_ ?_
            · refine csSup_le ⟨‖(c • f).derivWithin j u₀‖, u₀, Set.mem_univ _, rfl⟩ ?_
              rintro _ ⟨u, -, rfl⟩
              dsimp only
              rw [derivWithin_smul hjm, norm_smul]
              exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨u, Set.mem_univ _, rfl⟩) hcpos.le
            · rw [← le_div_iff₀' hcpos]
              refine csSup_le hne ?_
              rintro _ ⟨u, -, rfl⟩
              rw [le_div_iff₀' hcpos]
              have hpt : ‖(c • f).derivWithin j u‖ ≤
                  sSup ((fun v : U ↦ ‖(c • f).derivWithin j v‖) '' Set.univ) :=
                le_csSup hbdd_c ⟨u, Set.mem_univ _, rfl⟩
              rwa [derivWithin_smul hjm, norm_smul] at hpt
      norm_triangle := fun f g ↦ by
        simp only [norm_def, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rcases isEmpty_or_nonempty U with hU | ⟨⟨u₀⟩⟩
        · simp [Set.univ_eq_empty_iff.mpr hU]
        · have hbdd_f : BddAbove ((fun u : U ↦ ‖f.derivWithin j u‖) '' Set.univ) :=
            (isCompact_univ.image (f.continuous_derivWithin hjm).norm).bddAbove
          have hbdd_g : BddAbove ((fun u : U ↦ ‖g.derivWithin j u‖) '' Set.univ) :=
            (isCompact_univ.image (g.continuous_derivWithin hjm).norm).bddAbove
          refine csSup_le ⟨‖(f + g).derivWithin j u₀‖, u₀, Set.mem_univ _, rfl⟩ ?_
          rintro _ ⟨u, -, rfl⟩
          dsimp only
          rw [derivWithin_add hjm]
          exact (norm_add_le _ _).trans (add_le_add
            (le_csSup hbdd_f ⟨u, Set.mem_univ _, rfl⟩)
            (le_csSup hbdd_g ⟨u, Set.mem_univ _, rfl⟩))
      norm_eq_zero_iff := fun f ↦ by
        refine ⟨fun hf ↦ ext fun u ↦ ?_, fun hf ↦ ?_⟩
        · have h0 : sSup ((fun v : U ↦ ‖f.derivWithin 0 v‖) '' Set.univ) ≤ ‖f‖ :=
            Finset.single_le_sum (fun j hj ↦
              hnonneg f (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
              (Finset.mem_range.mpr (Nat.succ_pos m))
          have hle : ‖f u‖ ≤ ‖f‖ := by
            rw [← norm_derivWithin_zero f u]
            exact (le_csSup ((isCompact_univ.image (f.continuous_derivWithin
              (Nat.zero_le m)).norm).bddAbove) ⟨u, Set.mem_univ _, rfl⟩).trans h0
          rw [zero_apply]
          exact norm_eq_zero.mp (le_antisymm (hle.trans_eq hf) (norm_nonneg _))
        · subst hf
          simp only [norm_def, derivWithin_zero_eq, norm_zero]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rcases isEmpty_or_nonempty U with hU | ⟨⟨u₀⟩⟩
          · simp [Set.univ_eq_empty_iff.mpr hU]
          · have himg : ((fun _ : U ↦ (0 : ℝ)) '' Set.univ) = {0} := by
              ext y
              simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
              exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨u₀, h.symm⟩⟩
            simp [himg] }

/-- `NormedSpace ℝ` structure on `ContDiffCompactMap m U F`. -/
instance instNormedSpace : NormedSpace ℝ (ContDiffCompactMap m U F) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases isEmpty_or_nonempty U with hU | ⟨⟨u₀⟩⟩
    · simp [Set.univ_eq_empty_iff.mpr hU]
    · refine csSup_le ⟨‖(c • f).derivWithin k u₀‖, u₀, Set.mem_univ _, rfl⟩ ?_
      rintro _ ⟨u, -, rfl⟩
      dsimp only
      rw [derivWithin_smul hkm, norm_smul]
      exact mul_le_mul_of_nonneg_left
        (le_csSup ((isCompact_univ.image (f.continuous_derivWithin hkm).norm).bddAbove)
          ⟨u, Set.mem_univ _, rfl⟩)
        (norm_nonneg c)

/-- Each iterated derivative of order `k ≤ m` at any point `u : U` is bounded in operator norm
by `‖f‖`. -/
theorem norm_derivWithin_le (f : ContDiffCompactMap m U F) (hk : k ≤ m) (u : U) :
    ‖f.derivWithin k u‖ ≤ ‖f‖ := by
  have h1 : ‖f.derivWithin k u‖ ≤ sSup ((fun v : U ↦ ‖f.derivWithin k v‖) '' Set.univ) :=
    le_csSup ((isCompact_univ.image (f.continuous_derivWithin hk).norm).bddAbove)
      ⟨u, Set.mem_univ _, rfl⟩
  have h2 : sSup ((fun v : U ↦ ‖f.derivWithin k v‖) '' Set.univ) ≤ ‖f‖ :=
    Finset.single_le_sum (fun j hj ↦
      sSup_derivWithin_nonneg f (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  exact h1.trans h2

/-- Pointwise evaluation `‖f u‖` is bounded by `‖f‖`. -/
theorem norm_apply_le (f : ContDiffCompactMap m U F) (u : U) : ‖f u‖ ≤ ‖f‖ := by
  simpa only [norm_derivWithin_zero] using f.norm_derivWithin_le (Nat.zero_le m) u

/-- Joint continuity of `(f, u) ↦ f.derivWithin k u` on `(ContDiffCompactMap m U F) × U` for
`k ≤ m`. -/
@[fun_prop]
theorem continuous_derivWithin_prod (hk : k ≤ m) :
    Continuous (fun p : ContDiffCompactMap m U F × U ↦ p.1.derivWithin k p.2) := by
  refine continuous_prod_of_continuous_lipschitzWith
    (fun p : ContDiffCompactMap m U F × U ↦ p.1.derivWithin k p.2) 1
    (fun f ↦ f.continuous_derivWithin hk) fun u ↦ LipschitzWith.mk_one fun f g ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← derivWithin_sub hk]
  exact (f - g).norm_derivWithin_le hk u

/-- Joint continuity of evaluation `(f, u) ↦ f u` on `(ContDiffCompactMap m U F) × U`. -/
@[fun_prop]
theorem continuous_eval :
    Continuous (fun p : ContDiffCompactMap m U F × U ↦ p.1 p.2) := by
  have heq : (fun p : ContDiffCompactMap m U F × U ↦ p.1 p.2) =
      (continuousMultilinearCurryFin0 ℝ E F) ∘
        (fun p : ContDiffCompactMap m U F × U ↦ p.1.derivWithin 0 p.2) := by
    ext p; simp [continuousMultilinearCurryFin0_apply]
  rw [heq]
  exact (continuousMultilinearCurryFin0 ℝ E F).continuous.comp
    (continuous_derivWithin_prod (Nat.zero_le m))

/-- Continuous linear inclusion `ContDiffCompactMap m U F →L[ℝ] C(U, F)` with operator norm at
most `1`. -/
@[expose] def toContinuousMapCLM : ContDiffCompactMap m U F →L[ℝ] C(U, F) :=
  LinearMap.mkContinuous
    { toFun := toContinuousMap
      map_add' := fun f g ↦ by ext u; rfl
      map_smul' := fun c f ↦ by ext u; rfl }
    1 fun f ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun u ↦ f.norm_apply_le u

@[simp]
theorem toContinuousMapCLM_apply (f : ContDiffCompactMap m U F) :
    toContinuousMapCLM f = f.toContinuousMap :=
  rfl

/-- Operator norm bound `‖toContinuousMapCLM‖ ≤ 1`. -/
theorem norm_toContinuousMapCLM_le_one :
    ‖(toContinuousMapCLM (m := m) (U := U) (F := F))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Continuous linear order-lowering map `ContDiffCompactMap n U F →L[ℝ] ContDiffCompactMap m U F`
for `m ≤ n`, with operator norm at most `1`. -/
@[expose] def ofLeCLM (hmn : m ≤ n) [Fact (n = 0 ∨ UniqueDiffOn ℝ U)] :
    ContDiffCompactMap n U F →L[ℝ] ContDiffCompactMap m U F :=
  LinearMap.mkContinuous
    { toFun := ofLe hmn
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul, norm_def, norm_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hmn 1))
        fun j hj _ ↦ ?_
      have hjm : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases isEmpty_or_nonempty U with hU | ⟨⟨u₀⟩⟩
      · simp [Set.univ_eq_empty_iff.mpr hU]
      · exact (norm_nonneg _).trans (le_csSup
          ((isCompact_univ.image (f.continuous_derivWithin hjm).norm).bddAbove)
          ⟨u₀, Set.mem_univ _, rfl⟩)

@[simp]
theorem ofLeCLM_apply (hmn : m ≤ n) [Fact (n = 0 ∨ UniqueDiffOn ℝ U)]
    (f : ContDiffCompactMap n U F) :
    ofLeCLM hmn f = ofLe hmn f :=
  rfl

/-- Pointwise coercion identity for `ContDiffCompactMap.ofLeCLM`. -/
theorem coe_ofLeCLM (hmn : m ≤ n) [Fact (n = 0 ∨ UniqueDiffOn ℝ U)]
    (f : ContDiffCompactMap n U F) :
    ((ofLeCLM hmn f : ContDiffCompactMap m U F) : U → F) = f :=
  rfl

/-- Operator norm bound `‖ofLeCLM hmn‖ ≤ 1`. -/
theorem norm_ofLeCLM_le_one (hmn : m ≤ n) [Fact (n = 0 ∨ UniqueDiffOn ℝ U)] :
    ‖(ofLeCLM (U := U) (F := F) hmn)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end NormedSpace

section MultiIndex

variable {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Canonical coordinate word `[0, ..., 0, 1, ..., 1, ...]` repeating index `j : Fin d` exactly
`α j` times. -/
@[expose] def wordOfMultiIndex {d : ℕ} (α : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap (fun j ↦ List.replicate (α j) j)

/-- Definitional expansion of `ContDiffCompactMap.wordOfMultiIndex`. -/
theorem wordOfMultiIndex_def {d : ℕ} (α : Fin d → ℕ) :
    wordOfMultiIndex α = (List.finRange d).flatMap (fun j ↦ List.replicate (α j) j) :=
  rfl

/-- Length of `ContDiffCompactMap.wordOfMultiIndex α` equals total degree `∑ j, α j`. -/
theorem length_wordOfMultiIndex {d : ℕ} (α : Fin d → ℕ) :
    (wordOfMultiIndex α).length = ∑ j : Fin d, α j := by
  simp [wordOfMultiIndex, List.length_flatMap, Fin.sum_univ_def]

/-- Multi-index partial derivative of `f` within `U` along the canonical coordinate word
`wordOfMultiIndex α`. -/
@[expose] def multiIndexDerivWithin (f : ContDiffCompactMap m U F) (α : Fin d → ℕ) (u : U) : F :=
  f.derivWithin (wordOfMultiIndex α).length u
    (fun i ↦ EuclideanSpace.single ((wordOfMultiIndex α).get i) (1 : ℝ))

/-- Definitional expansion of `ContDiffCompactMap.multiIndexDerivWithin`. -/
theorem multiIndexDerivWithin_def (f : ContDiffCompactMap m U F) (α : Fin d → ℕ) (u : U) :
    f.multiIndexDerivWithin α u = f.derivWithin (wordOfMultiIndex α).length u
      (fun i ↦ EuclideanSpace.single ((wordOfMultiIndex α).get i) (1 : ℝ)) :=
  rfl

@[simp]
theorem multiIndexDerivWithin_zero (f : ContDiffCompactMap m U F) (u : U) :
    f.multiIndexDerivWithin 0 u = f u := by
  have hlen : (wordOfMultiIndex (0 : Fin d → ℕ)).length = 0 := by
    simp [length_wordOfMultiIndex]
  have h0 : ∀ (k : ℕ) (hk : k = 0) (v : Fin k → EuclideanSpace ℝ (Fin d)),
      f.derivWithin k u v = f u := by
    rintro k rfl v
    exact f.derivWithin_zero_apply u v
  exact h0 _ hlen _

/-- Additivity of `multiIndexDerivWithin α` for `∑ j, α j ≤ m`. -/
theorem multiIndexDerivWithin_add [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    {α : Fin d → ℕ} (hα : ∑ j, α j ≤ m) (f g : ContDiffCompactMap m U F) (u : U) :
    (f + g).multiIndexDerivWithin α u =
      f.multiIndexDerivWithin α u + g.multiIndexDerivWithin α u := by
  simp only [multiIndexDerivWithin_def,
    derivWithin_add ((length_wordOfMultiIndex α).symm ▸ hα), _root_.add_apply]

/-- Compatibility of `multiIndexDerivWithin α` with negation for `∑ j, α j ≤ m`. -/
theorem multiIndexDerivWithin_neg [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    {α : Fin d → ℕ} (hα : ∑ j, α j ≤ m) (f : ContDiffCompactMap m U F) (u : U) :
    (-f).multiIndexDerivWithin α u = -f.multiIndexDerivWithin α u := by
  simp only [multiIndexDerivWithin_def,
    derivWithin_neg ((length_wordOfMultiIndex α).symm ▸ hα), _root_.neg_apply]

/-- Compatibility of `multiIndexDerivWithin α` with subtraction for `∑ j, α j ≤ m`. -/
theorem multiIndexDerivWithin_sub [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    {α : Fin d → ℕ} (hα : ∑ j, α j ≤ m) (f g : ContDiffCompactMap m U F) (u : U) :
    (f - g).multiIndexDerivWithin α u =
      f.multiIndexDerivWithin α u - g.multiIndexDerivWithin α u := by
  simp only [multiIndexDerivWithin_def,
    derivWithin_sub ((length_wordOfMultiIndex α).symm ▸ hα), _root_.sub_apply]

/-- Scalar homogeneity of `multiIndexDerivWithin α` for `∑ j, α j ≤ m`. -/
theorem multiIndexDerivWithin_smul [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    {α : Fin d → ℕ} (hα : ∑ j, α j ≤ m) (c : ℝ) (f : ContDiffCompactMap m U F) (u : U) :
    (c • f).multiIndexDerivWithin α u = c • f.multiIndexDerivWithin α u := by
  simp only [multiIndexDerivWithin_def,
    derivWithin_smul ((length_wordOfMultiIndex α).symm ▸ hα), _root_.smul_apply]

/-- Uniform bound `‖f.multiIndexDerivWithin α u‖ ≤ ‖f‖` for `∑ j, α j ≤ m`. -/
theorem norm_multiIndexDerivWithin_le [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    {α : Fin d → ℕ} (hα : ∑ j, α j ≤ m) (f : ContDiffCompactMap m U F) (u : U) :
    ‖f.multiIndexDerivWithin α u‖ ≤ ‖f‖ := by
  rw [multiIndexDerivWithin_def]
  have hle := (f.derivWithin (wordOfMultiIndex α).length u).le_opNorm
    (fun i ↦ EuclideanSpace.single ((wordOfMultiIndex α).get i) (1 : ℝ))
  have hprod : ∏ i : Fin (wordOfMultiIndex α).length,
      ‖EuclideanSpace.single ((wordOfMultiIndex α).get i) (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  rw [hprod, mul_one] at hle
  exact hle.trans (f.norm_derivWithin_le ((length_wordOfMultiIndex α).symm ▸ hα) u)

/-- Joint continuity of `(f, u) ↦ f.multiIndexDerivWithin α u` on `ContDiffCompactMap m U F × U`
for `∑ j, α j ≤ m`. -/
@[fun_prop]
theorem continuous_multiIndexDerivWithin_prod [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)]
    {α : Fin d → ℕ} (hα : ∑ j, α j ≤ m) :
    Continuous (fun p : ContDiffCompactMap m U F × U ↦ p.1.multiIndexDerivWithin α p.2) := by
  let v : Fin (wordOfMultiIndex α).length → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ EuclideanSpace.single ((wordOfMultiIndex α).get i) (1 : ℝ)
  exact (ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin (wordOfMultiIndex α).length ↦ EuclideanSpace ℝ (Fin d)) F v).continuous.comp
    (continuous_derivWithin_prod ((length_wordOfMultiIndex α).symm ▸ hα))

/-- Finite type structure on multi-indices `α : Fin d → ℕ` of total degree `∑ j, α j ≤ m`. -/
scoped instance instFintypeMultiIndexLe (d m : ℕ) : Fintype {α : Fin d → ℕ // ∑ j, α j ≤ m} :=
  Fintype.ofEquiv {α : Fin d → Fin (m + 1) // ∑ j, (α j : ℕ) ≤ m}
    { toFun := fun α ↦ ⟨fun j ↦ (α.val j : ℕ), α.property⟩
      invFun := fun α ↦
        ⟨fun j ↦ ⟨α.val j, Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans α.property)⟩,
          α.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private def multiIndexLeEquivNatSum (d m : ℕ) :
    {α : Fin d → ℕ // ∑ j, α j ≤ m} ≃ {P : Fin (d + 1) → ℕ // ∑ i, P i = m} where
  toFun α :=
    ⟨Fin.cons (m - ∑ j, α.val j) α.val, by
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      exact Nat.sub_add_cancel α.property⟩
  invFun P :=
    ⟨Fin.tail P.val, by
      have h := P.property
      rw [Fin.sum_univ_succ] at h
      change P.val 0 + ∑ j, (Fin.tail P.val) j = m at h
      omega⟩
  left_inv α := Subtype.ext (by ext j; simp)
  right_inv P := by
    ext i
    refine Fin.cases ?_ (fun j ↦ by simp [Fin.tail]) i
    have h := P.property
    rw [Fin.sum_univ_succ] at h
    change P.val 0 + ∑ j, (Fin.tail P.val) j = m at h
    simp only [Fin.cons_zero]
    omega

/-- Exact number of multi-indices `α : Fin d → ℕ` of total order `∑ j, α j ≤ m`:
`Nat.choose (m + d) d`. -/
theorem card_multiIndex_le (d m : ℕ) :
    Fintype.card {α : Fin d → ℕ // ∑ j, α j ≤ m} = Nat.choose (m + d) d := by
  have he : Fintype.card {α : Fin d → ℕ // ∑ j, α j ≤ m} = Fintype.card (Sym (Fin (d + 1)) m) :=
    Fintype.card_congr
      ((multiIndexLeEquivNatSum d m).trans (Sym.equivNatSumOfFintype (Fin (d + 1)) m).symm)
  rw [he, Sym.card_sym_eq_choose, Fintype.card_fin]
  have hsub : d + 1 + m - 1 = m + d := by omega
  rw [hsub, Nat.choose_symm_add]

end MultiIndex

end ContDiffCompactMap

end PaperLib

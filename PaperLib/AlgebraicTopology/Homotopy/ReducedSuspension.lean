module

public import PaperLib.AlgebraicTopology.Homotopy.PointedHomotopySet
public import TauCeti.Topology.WedgeSum

import PaperLib.AlgebraicTopology.Homotopy.Basic

/-!
# Reduced Suspensions, Loop-Suspension Adjunction, and Suspension Cogroup Structure

For a based topological space `(X, x₀)`, `TauCeti.ReducedSuspension X x₀` (`Σ(X, x₀)`) is the
quotient of `I × X` collapsing `({0, 1} × X) ∪ (I × {x₀})` to `ReducedSuspension.basepoint x₀`,
with unconditional quotient map `ReducedSuspension.mk x₀ : C(I × X, ReducedSuspension X x₀)` and
universal lift `ReducedSuspension.lift` (plus `ReducedSuspension.liftProd` over locally compact
parameter spaces). Functoriality `ReducedSuspension.map` respects identity, composition, and
pointed homotopies relative to `{x₀}`.

Currying in the interval coordinate yields `ReducedSuspension.basedMapCurryEquiv :
BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀ ≃ BasedMap X (Ω Z z₀) x₀ (.refl z₀)` and
descends to `ReducedSuspension.loopAdjunctionEquiv :
PointedHomotopySet (ReducedSuspension X x₀) (basepoint x₀) Z z₀ ≃ PointedHomotopySet X x₀ (Ω Z z₀)
(.refl z₀)`, natural in both variables. Transporting the loop-concatenation group structure along
`loopAdjunctionEquiv` equips `[Σ X, Z]_*` with `Group`
(`PointedHomotopySet.instGroupReducedSuspension`)
and `[Σ(Σ X), Z]_*` with `CommGroup` (`PointedHomotopySet.instCommGroupDoubleReducedSuspension`),
matching pinch-and-fold comultiplication along `ReducedSuspension.comul` and time-reversal
coinversion `ReducedSuspension.coinv`.

## Main declarations

* `TauCeti.ReducedSuspension`, `TauCeti.ReducedSuspension.basepoint`,
  `TauCeti.ReducedSuspension.mk`,
  `TauCeti.ReducedSuspension.isQuotientMap_mk`, `TauCeti.ReducedSuspension.lift`,
  `TauCeti.ReducedSuspension.liftProd`, `TauCeti.ReducedSuspension.map`,
  `TauCeti.ReducedSuspension.map_homotopicRel`: reduced suspension, universal properties, and
  pointed-homotopy functoriality.
* `TauCeti.ReducedSuspension.curry`, `TauCeti.ReducedSuspension.uncurry`,
  `TauCeti.ReducedSuspension.basedMapCurryEquiv`,
  `TauCeti.ReducedSuspension.curry_homotopicRel_iff`,
  `TauCeti.ReducedSuspension.loopAdjunctionEquiv`: loop-suspension currying on based maps and
  natural pointed-homotopy adjunction bijection.
* `TauCeti.ReducedSuspension.comul`, `TauCeti.ReducedSuspension.coinv`,
  `TauCeti.ReducedSuspension.coinvHomeomorph`, `TauCeti.ReducedSuspension.wedgeMul`,
  `TauCeti.ReducedSuspension.curry_wedgeMul`, `TauCeti.ReducedSuspension.curry_precomp_coinv`:
  explicit pinch comultiplication and time-reversal coinversion.
* `TauCeti.PointedHomotopySet.instGroupReducedSuspension`,
  `TauCeti.PointedHomotopySet.suspensionLoopMulEquiv`,
  `TauCeti.PointedHomotopySet.suspensionMapLeftHom`,
  `TauCeti.PointedHomotopySet.suspensionMapRightHom`,
  `TauCeti.PointedHomotopySet.mul_reducedSuspension_eq_loopMul`,
  `TauCeti.PointedHomotopySet.doubleSuspensionDoubleLoopMulEquiv`,
  `TauCeti.PointedHomotopySet.instCommGroupDoubleReducedSuspension`: group and abelian group
  structures on `[Σ X, Z]_*` and `[Σ(Σ X), Z]_*` with functorial group homomorphisms.
-/

public section

noncomputable section

open Function Set Topology Topology.Homotopy unitInterval

namespace TauCeti

/-! ### 1. Reduced suspensions -/

private def reducedSuspNormalize {X : Type*} (x₀ : X) (p : I × X) : I × X := by
  classical
  exact if p.1 = 0 ∨ p.1 = 1 ∨ p.2 = x₀ then (0, x₀) else p

/-- The reduced suspension `Σ(X, x₀)` of a pointed type `(X, x₀)`, formed as the quotient of
`I × X` collapsing `({0, 1} × X) ∪ (I × {x₀})` to `ReducedSuspension.basepoint x₀`. -/
def ReducedSuspension (X : Type*) (x₀ : X) :=
  Quotient (Setoid.ker (reducedSuspNormalize x₀))

namespace ReducedSuspension

/-- Canonical basepoint `⋆_{Σ X}` of `ReducedSuspension X x₀`. -/
def basepoint {X : Type*} (x₀ : X) : ReducedSuspension X x₀ :=
  Quotient.mk _ (0, x₀)

/-- `ReducedSuspension X x₀` is inhabited by `ReducedSuspension.basepoint x₀`. -/
instance instInhabited {X : Type*} (x₀ : X) : Inhabited (ReducedSuspension X x₀) :=
  ⟨basepoint x₀⟩

/-- Quotient topology on `ReducedSuspension X x₀`. -/
@[no_expose] instance instTopologicalSpace (X : Type*) [TopologicalSpace X] (x₀ : X) :
    TopologicalSpace (ReducedSuspension X x₀) :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.ker (reducedSuspNormalize x₀))))

section Basic
variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- Canonical quotient map `q_{Σ X} : C(I × X, ReducedSuspension X x₀)`. -/
def mk (x₀ : X) : C(I × X, ReducedSuspension X x₀) :=
  ⟨Quotient.mk _, continuous_quot_mk⟩

/-- `ReducedSuspension.mk x₀` is a surjective quotient map `I × X → ReducedSuspension X x₀`. -/
theorem isQuotientMap_mk (x₀ : X) : IsQuotientMap (mk x₀) :=
  isQuotientMap_quot_mk

/-- Surjectivity of `ReducedSuspension.mk x₀`. -/
theorem mk_surjective (x₀ : X) : Surjective (mk x₀) :=
  Quotient.mk_surjective

private theorem mk_eq_mk_iff' {p q : I × X} :
    mk x₀ p = mk x₀ q ↔ reducedSuspNormalize x₀ p = reducedSuspNormalize x₀ q :=
  Quotient.eq (r := Setoid.ker (reducedSuspNormalize x₀))

/-- The bottom face `(0, x)` collapses to `basepoint x₀` in `ReducedSuspension X x₀`. -/
@[simp, grind =] theorem mk_zero (x₀ x : X) : mk x₀ (0, x) = basepoint x₀ :=
  mk_eq_mk_iff'.2 (by simp [reducedSuspNormalize])

/-- The top face `(1, x)` collapses to `basepoint x₀` in `ReducedSuspension X x₀`. -/
@[simp, grind =] theorem mk_one (x₀ x : X) : mk x₀ (1, x) = basepoint x₀ :=
  mk_eq_mk_iff'.2 (by simp [reducedSuspNormalize])

/-- The basepoint slice `(t, x₀)` collapses to `basepoint x₀` in `ReducedSuspension X x₀`. -/
@[simp, grind =] theorem mk_basepoint (x₀ : X) (t : I) : mk x₀ (t, x₀) = basepoint x₀ :=
  mk_eq_mk_iff'.2 (by simp [reducedSuspNormalize])

/-- Characterization of when `mk x₀ (t, x)` equals `basepoint x₀`. -/
@[simp, grind =] theorem mk_eq_basepoint_iff {t : I} {x : X} :
    mk x₀ (t, x) = basepoint x₀ ↔ t = 0 ∨ t = 1 ∨ x = x₀ := by
  change mk x₀ (t, x) = mk x₀ (0, x₀) ↔ _
  rw [mk_eq_mk_iff']
  have hrhs : reducedSuspNormalize x₀ (0, x₀) = (0, x₀) := by simp [reducedSuspNormalize]
  rw [hrhs]
  simp only [reducedSuspNormalize]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · refine ⟨fun heq ↦ absurd (Or.inl (congrArg Prod.fst heq)) h, fun h' ↦ absurd h' h⟩

/-- Characterization of equality `mk x₀ (s, x₁) = mk x₀ (t, x₂)` in `ReducedSuspension X x₀`. -/
theorem mk_eq_mk_iff {s t : I} {x₁ x₂ : X} :
    mk x₀ (s, x₁) = mk x₀ (t, x₂) ↔
      (s = t ∧ x₁ = x₂) ∨
        ((s = 0 ∨ s = 1 ∨ x₁ = x₀) ∧ (t = 0 ∨ t = 1 ∨ x₂ = x₀)) := by
  rw [mk_eq_mk_iff']
  simp only [reducedSuspNormalize]
  split_ifs with hs ht ht
  · exact ⟨fun _ ↦ .inr ⟨hs, ht⟩, fun _ ↦ rfl⟩
  · refine ⟨fun h ↦ absurd (Or.inl (congrArg Prod.fst h.symm)) ht, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨-, h⟩)
    · exact absurd hs ht
    · exact absurd h ht
  · refine ⟨fun h ↦ absurd (Or.inl (congrArg Prod.fst h)) hs, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨h, -⟩)
    · exact absurd ht hs
    · exact absurd h hs
  · simp [Prod.ext_iff, hs, ht]

/-- Induction principle for points of `ReducedSuspension X x₀`. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : ReducedSuspension X x₀ → Prop}
    (hmk : ∀ p : I × X, motive (mk x₀ p))
    (s : ReducedSuspension X x₀) : motive s :=
  Quotient.ind hmk s

/-- Universal property of `ReducedSuspension X x₀`: a continuous map `g : C(I × X, Z)` constant at
`z₀` along `({0, 1} × X) ∪ (I × {x₀})` descends to `C(ReducedSuspension X x₀, Z)`. -/
def lift {x₀ : X} (g : C(I × X, Z)) (z₀ : Z)
    (h0 : ∀ x, g (0, x) = z₀) (h1 : ∀ x, g (1, x) = z₀) (hx : ∀ t, g (t, x₀) = z₀) :
    C(ReducedSuspension X x₀, Z) :=
  ⟨Quotient.lift g fun p q hpq ↦ by
      have hnorm (r : I × X) : g (reducedSuspNormalize x₀ r) = g r := by
        rcases r with ⟨t, x⟩
        simp only [reducedSuspNormalize]
        split_ifs with h
        · rcases h with ht0 | ht1 | hxx
          · rw [ht0, h0, h0]
          · rw [ht1, h1, h0]
          · rw [h0, hxx, hx]
        · rfl
      rw [← hnorm p, ← hnorm q, hpq],
    Continuous.quotient_lift g.continuous _⟩

/-- Evaluation of `ReducedSuspension.lift` on `mk x₀ p`. -/
@[simp, grind =] theorem lift_mk {x₀ : X} (g : C(I × X, Z)) (z₀ : Z)
    (h0 : ∀ x, g (0, x) = z₀) (h1 : ∀ x, g (1, x) = z₀) (hx : ∀ t, g (t, x₀) = z₀)
    (p : I × X) :
    lift (x₀ := x₀) g z₀ h0 h1 hx (mk x₀ p) = g p := by
  rw [lift, mk]; rfl

/-- Evaluation of `ReducedSuspension.lift` at `basepoint x₀`. -/
@[simp, grind =] theorem lift_basepoint {x₀ : X} (g : C(I × X, Z)) (z₀ : Z)
    (h0 : ∀ x, g (0, x) = z₀) (h1 : ∀ x, g (1, x) = z₀) (hx : ∀ t, g (t, x₀) = z₀) :
    lift (x₀ := x₀) g z₀ h0 h1 hx (basepoint x₀) = z₀ := by
  rw [← mk_zero x₀ x₀, lift_mk, h0]

/-- Extensionality for continuous maps out of `ReducedSuspension X x₀`. -/
@[ext] theorem hom_ext {F G : C(ReducedSuspension X x₀, Z)}
    (hmk : ∀ p : I × X, F (mk x₀ p) = G (mk x₀ p)) : F = G := by
  refine ContinuousMap.ext fun s ↦ ?_
  induction s with | hmk p => exact hmk p

/-- Universal property for maps out of `W × ReducedSuspension X x₀` when `W` is locally compact
(in particular `W = I` for homotopies). -/
def liftProd [LocallyCompactSpace W] {x₀ : X} (H : C(W × (I × X), Z)) (g : C(W, Z))
    (h0 : ∀ w x, H (w, (0, x)) = g w)
    (h1 : ∀ w x, H (w, (1, x)) = g w)
    (hx : ∀ w t, H (w, (t, x₀)) = g w) :
    C(W × ReducedSuspension X x₀, Z) :=
  (ContinuousMap.uncurry (lift (x₀ := x₀)
    ((H.comp ContinuousMap.prodSwap).curry) g
    (fun x ↦ ContinuousMap.ext fun w ↦ h0 w x)
    (fun x ↦ ContinuousMap.ext fun w ↦ h1 w x)
    (fun t ↦ ContinuousMap.ext fun w ↦ hx w t))).comp ContinuousMap.prodSwap

/-- Evaluation of `ReducedSuspension.liftProd` on `(w, mk x₀ p)`. -/
@[simp, grind =]
theorem liftProd_mk [LocallyCompactSpace W] {x₀ : X} (H : C(W × (I × X), Z)) (g : C(W, Z))
    (h0 : ∀ w x, H (w, (0, x)) = g w)
    (h1 : ∀ w x, H (w, (1, x)) = g w)
    (hx : ∀ w t, H (w, (t, x₀)) = g w)
    (w : W) (p : I × X) :
    liftProd (x₀ := x₀) H g h0 h1 hx (w, mk x₀ p) = H (w, p) := by
  rw [liftProd]; simp

/-- Evaluation of `ReducedSuspension.liftProd` at `(w, basepoint x₀)`. -/
@[simp, grind =]
theorem liftProd_basepoint [LocallyCompactSpace W] {x₀ : X} (H : C(W × (I × X), Z)) (g : C(W, Z))
    (h0 : ∀ w x, H (w, (0, x)) = g w)
    (h1 : ∀ w x, H (w, (1, x)) = g w)
    (hx : ∀ w t, H (w, (t, x₀)) = g w)
    (w : W) :
    liftProd (x₀ := x₀) H g h0 h1 hx (w, basepoint x₀) = g w := by
  rw [← mk_zero x₀ x₀, liftProd_mk, h0]

/-- Functorial reduced suspension map `Σ f : C(ReducedSuspension X x₀, ReducedSuspension Y y₀)`
sending `q_{Σ X}(t, x)` to `q_{Σ Y}(t, f x)`. -/
def map (f : C(X, Y)) (hf : f x₀ = y₀) :
    C(ReducedSuspension X x₀, ReducedSuspension Y y₀) :=
  lift (x₀ := x₀) ((mk y₀).comp (ContinuousMap.prodMap (ContinuousMap.id I) f)) (basepoint y₀)
    (fun x ↦ by simp)
    (fun x ↦ by simp)
    (fun t ↦ by simp [hf])

/-- Evaluation of `ReducedSuspension.map f hf` on `mk x₀ (t, x)`. -/
@[simp, grind =] theorem map_mk (f : C(X, Y)) (hf : f x₀ = y₀) (t : I) (x : X) :
    map f hf (mk x₀ (t, x)) = mk y₀ (t, f x) := by
  rw [map, lift_mk]; simp

/-- `ReducedSuspension.map f hf` preserves the basepoint. -/
@[simp, grind =] theorem map_basepoint (f : C(X, Y)) (hf : f x₀ = y₀) :
    map f hf (basepoint x₀) = basepoint y₀ := by
  rw [map, lift_basepoint]

/-- Identity law for `ReducedSuspension.map`. -/
@[simp, grind =]
theorem map_id (x₀ : X) : map (ContinuousMap.id X) (rfl : ContinuousMap.id X x₀ = x₀) = .id _ := by
  refine hom_ext fun ⟨t, x⟩ ↦ ?_
  rw [map_mk]; rfl

/-- Composition law for `ReducedSuspension.map`. -/
@[simp, grind =] theorem map_comp {V : Type*} [TopologicalSpace V] {v₀ : V}
    (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(V, Y)) (hf : f v₀ = y₀) :
    (map g hg).comp (map f hf) =
      map (g.comp f) ((ContinuousMap.comp_apply g f v₀).trans ((congrArg g hf).trans hg)) := by
  refine hom_ext fun ⟨t, v⟩ ↦ ?_
  simp

/-- Pointed-homotopic based maps `f₀ ≃_* f₁` induce pointed-homotopic suspension maps
`Σ f₀ ≃_* Σ f₁`. -/
theorem map_homotopicRel {f₀ f₁ : C(X, Y)} (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₀)
    (h : f₀.HomotopicRel f₁ {x₀}) :
    (map f₀ hf₀).HomotopicRel (map f₁ hf₁) {basepoint x₀} := by
  obtain ⟨H⟩ := h
  let K : C(I × (I × X), ReducedSuspension Y y₀) :=
    ⟨fun sp ↦ mk y₀ (sp.2.1, H (sp.1, sp.2.2)),
      (mk y₀).continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))⟩
  have hK0 (s : I) (x : X) : K (s, (0, x)) = ContinuousMap.const I (basepoint y₀) s :=
    mk_zero y₀ (H (s, x))
  have hK1 (s : I) (x : X) : K (s, (1, x)) = ContinuousMap.const I (basepoint y₀) s :=
    mk_one y₀ (H (s, x))
  have hKx (s t : I) : K (s, (t, x₀)) = ContinuousMap.const I (basepoint y₀) s := by
    change mk y₀ (t, H (s, x₀)) = basepoint y₀
    rw [H.eq_fst s (mem_singleton x₀), hf₀, mk_basepoint]
  refine ⟨{
    toContinuousMap := liftProd (x₀ := x₀) K (ContinuousMap.const I (basepoint y₀)) hK0 hK1 hKx
    map_zero_left c := by
      induction c with
      | hmk p =>
        rcases p with ⟨t, x⟩
        change liftProd (x₀ := x₀) K _ hK0 hK1 hKx (0, mk x₀ (t, x)) = map f₀ hf₀ (mk x₀ (t, x))
        rw [liftProd_mk, map_mk]
        exact congrArg (fun y ↦ mk y₀ (t, y)) (H.apply_zero x)
    map_one_left c := by
      induction c with
      | hmk p =>
        rcases p with ⟨t, x⟩
        change liftProd (x₀ := x₀) K _ hK0 hK1 hKx (1, mk x₀ (t, x)) = map f₁ hf₁ (mk x₀ (t, x))
        rw [liftProd_mk, map_mk]
        exact congrArg (fun y ↦ mk y₀ (t, y)) (H.apply_one x)
    prop' s c hc := by
      rw [mem_singleton_iff.mp hc]
      change liftProd (x₀ := x₀) K _ hK0 hK1 hKx (s, basepoint x₀) = map f₀ hf₀ (basepoint x₀)
      rw [liftProd_basepoint, ContinuousMap.const_apply, map_basepoint] }⟩

end Basic

end ReducedSuspension

/-! ### 2. Loop-suspension currying, adjunction, and cogroup structure -/

namespace ReducedSuspension

section LoopAdjunction
variable {V W X Y Z : Type*} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]
  {v₀ : V} {w₀ : W} {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- Loop-suspension currying `Φ ↦ Φ̃` sending a based map
`Φ : BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀` to its adjoint
`Φ̃ : BasedMap X (Ω Z z₀) x₀ (Path.refl z₀)` defined by `Φ̃(x)(t) = Φ(q_{Σ X}(t, x))`. -/
def curry (Φ : BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀) :
    BasedMap X (Ω Z z₀) x₀ (Path.refl z₀) :=
  ⟨⟨fun x ↦
      { toFun t := Φ.val (mk x₀ (t, x))
        continuous_toFun := Φ.val.continuous.comp
          ((mk x₀).continuous.comp (continuous_id.prodMk continuous_const))
        source' := (congrArg Φ.val (mk_zero x₀ x)).trans Φ.property
        target' := (congrArg Φ.val (mk_one x₀ x)).trans Φ.property },
    Path.continuous_uncurry_iff.1 <| Φ.val.continuous.comp
      ((mk x₀).continuous.comp (continuous_snd.prodMk continuous_fst))⟩,
    Path.ext <| funext fun t ↦ (congrArg Φ.val (mk_basepoint x₀ t)).trans Φ.property⟩

/-- Pointwise evaluation of `ReducedSuspension.curry Φ`. -/
@[simp, grind =]
theorem curry_apply (Φ : BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀) (x : X) (t : I) :
    (curry Φ).val x t = Φ.val (mk x₀ (t, x)) := by
  rw [curry]; rfl

/-- Loop-suspension uncurrying sending `Ψ : BasedMap X (Ω Z z₀) x₀ (Path.refl z₀)` to the based map
`BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀` evaluating `q_{Σ X}(t, x) ↦ Ψ(x)(t)`. -/
def uncurry (Ψ : BasedMap X (Ω Z z₀) x₀ (Path.refl z₀)) :
    BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀ :=
  ⟨lift (x₀ := x₀)
    ⟨fun p : I × X ↦ Ψ.val p.2 p.1,
      (Path.continuous_uncurry_iff.2 Ψ.val.continuous).comp (continuous_snd.prodMk continuous_fst)⟩
    z₀
    (fun x ↦ (Ψ.val x).source)
    (fun x ↦ (Ψ.val x).target)
    (fun t ↦ by change Ψ.val x₀ t = z₀; rw [Ψ.property]; rfl),
    lift_basepoint _ _ _ _ _⟩

/-- Pointwise evaluation of `ReducedSuspension.uncurry Ψ` on `mk x₀ (t, x)`. -/
@[simp, grind =] theorem uncurry_mk (Ψ : BasedMap X (Ω Z z₀) x₀ (Path.refl z₀)) (t : I) (x : X) :
    (uncurry Ψ).val (mk x₀ (t, x)) = Ψ.val x t := by
  rw [uncurry, lift_mk]; rfl

/-- Left inverse law `uncurry (curry Φ) = Φ`. -/
@[simp, grind =] theorem uncurry_curry (Φ : BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀) :
    uncurry (curry Φ) = Φ := by
  apply Subtype.ext; refine hom_ext fun ⟨t, x⟩ ↦ ?_; simp

/-- Right inverse law `curry (uncurry Ψ) = Ψ`. -/
@[simp, grind =] theorem curry_uncurry (Ψ : BasedMap X (Ω Z z₀) x₀ (Path.refl z₀)) :
    curry (uncurry Ψ) = Ψ := by
  apply Subtype.ext; ext x t; simp

end LoopAdjunction

/-- Loop-suspension currying bijection
`BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀ ≃ BasedMap X (Ω Z z₀) x₀ (Path.refl z₀)`. -/
def basedMapCurryEquiv (X : Type*) [TopologicalSpace X] (x₀ : X)
    (Z : Type*) [TopologicalSpace Z] (z₀ : Z) :
    BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀ ≃
      BasedMap X (Ω Z z₀) x₀ (Path.refl z₀) where
  toFun := curry
  invFun := uncurry
  left_inv := uncurry_curry
  right_inv := curry_uncurry

section LoopAdjunctionMore
variable {V W X Y Z : Type*} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]
  {v₀ : V} {w₀ : W} {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- Forward evaluation of `basedMapCurryEquiv` equals `ReducedSuspension.curry`. -/
@[simp, grind =] theorem basedMapCurryEquiv_apply
    (Φ : BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀) :
    basedMapCurryEquiv X x₀ Z z₀ Φ = curry Φ := by
  rw [basedMapCurryEquiv]; rfl

/-- Inverse evaluation of `basedMapCurryEquiv` equals `ReducedSuspension.uncurry`. -/
@[simp, grind =] theorem basedMapCurryEquiv_symm_apply
    (Ψ : BasedMap X (Ω Z z₀) x₀ (Path.refl z₀)) :
    (basedMapCurryEquiv X x₀ Z z₀).symm Ψ = uncurry Ψ := by
  rw [basedMapCurryEquiv]; rfl

/-- Naturality of `ReducedSuspension.curry` in the source `(X, x₀)`. -/
theorem curry_precomp_map (e : C(V, X)) (he : e v₀ = x₀)
    (Φ : BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀) :
    curry ⟨Φ.val.comp (map e he),
      (ContinuousMap.comp_apply Φ.val (map e he) (basepoint v₀)).trans
        ((congrArg Φ.val (map_basepoint e he)).trans Φ.property)⟩ =
      ⟨(curry Φ).val.comp e,
        (ContinuousMap.comp_apply (curry Φ).val e v₀).trans
          ((congrArg (curry Φ).val he).trans (curry Φ).property)⟩ := by
  apply Subtype.ext; ext v t; simp

/-- Naturality of `ReducedSuspension.curry` in the target `(Z, z₀)`. -/
theorem curry_postcomp (g : C(Y, Z)) (hg : g y₀ = z₀)
    (Φ : BasedMap (ReducedSuspension X x₀) Y (basepoint x₀) y₀) :
    curry (BasedMap.map g hg Φ) =
      BasedMap.map (g.loopMap hg) (g.loopMap_refl hg) (curry Φ) := by
  apply Subtype.ext; ext x t; simp

/-- Two based maps `Σ(X, x₀) → (Z, z₀)` are pointed-homotopic iff their adjoint loop maps
`(X, x₀) → Ω(Z, z₀)` are pointed-homotopic. -/
theorem curry_homotopicRel_iff
    {Φ₀ Φ₁ : BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀} :
    (curry Φ₀).val.HomotopicRel (curry Φ₁).val {x₀} ↔
      Φ₀.val.HomotopicRel Φ₁.val {basepoint x₀} := by
  constructor
  · rintro ⟨H⟩
    have hH_eval : Continuous fun p : I × (I × X) ↦ H (p.1, p.2.2) p.2.1 :=
      (Path.continuous_uncurry_iff.2 H.continuous).comp
        ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
          (continuous_fst.comp continuous_snd))
    let K : C(I × (I × X), Z) := ⟨fun p ↦ H (p.1, p.2.2) p.2.1, hH_eval⟩
    have hK0 (s : I) (x : X) : K (s, (0, x)) = ContinuousMap.const I z₀ s :=
      (H (s, x)).source
    have hK1 (s : I) (x : X) : K (s, (1, x)) = ContinuousMap.const I z₀ s :=
      (H (s, x)).target
    have hKx (s t : I) : K (s, (t, x₀)) = ContinuousMap.const I z₀ s := by
      change H (s, x₀) t = z₀
      rw [H.eq_fst s (mem_singleton x₀), curry_apply, mk_basepoint, Φ₀.property]
    refine ⟨{
      toContinuousMap := liftProd (x₀ := x₀) K (ContinuousMap.const I z₀) hK0 hK1 hKx
      map_zero_left c := by
        induction c with
        | hmk p =>
          rcases p with ⟨t, x⟩
          change liftProd (x₀ := x₀) K _ hK0 hK1 hKx (0, mk x₀ (t, x)) = Φ₀.val (mk x₀ (t, x))
          rw [liftProd_mk]
          exact congrArg (· t) (H.apply_zero x)
      map_one_left c := by
        induction c with
        | hmk p =>
          rcases p with ⟨t, x⟩
          change liftProd (x₀ := x₀) K _ hK0 hK1 hKx (1, mk x₀ (t, x)) = Φ₁.val (mk x₀ (t, x))
          rw [liftProd_mk]
          exact congrArg (· t) (H.apply_one x)
      prop' s c hc := by
        rw [mem_singleton_iff.mp hc]
        change liftProd (x₀ := x₀) K _ hK0 hK1 hKx (s, basepoint x₀) = Φ₀.val (basepoint x₀)
        rw [liftProd_basepoint, ContinuousMap.const_apply, Φ₀.property] }⟩
  · rintro ⟨F⟩
    refine ⟨{
      toFun sx :=
        { toFun t := F (sx.1, mk x₀ (t, sx.2))
          continuous_toFun := F.continuous.comp
            (continuous_const.prodMk ((mk x₀).continuous.comp
              (continuous_id.prodMk continuous_const)))
          source' := by
            rw [mk_zero, F.eq_fst sx.1 (mem_singleton (basepoint x₀)), Φ₀.property]
          target' := by
            rw [mk_one, F.eq_fst sx.1 (mem_singleton (basepoint x₀)), Φ₀.property] }
      continuous_toFun := Path.continuous_uncurry_iff.1 <| F.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((mk x₀).continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
      map_zero_left x := Path.ext <| funext fun t ↦ F.apply_zero (mk x₀ (t, x))
      map_one_left x := Path.ext <| funext fun t ↦ F.apply_one (mk x₀ (t, x))
      prop' s x hx := by
        rw [mem_singleton_iff.mp hx]; ext t
        change F (s, mk x₀ (t, x₀)) = (curry Φ₀).val x₀ t
        rw [curry_apply, mk_basepoint, F.eq_fst s (mem_singleton (basepoint x₀))] }⟩

end LoopAdjunctionMore

/-- Natural loop-suspension adjunction bijection on pointed homotopy sets
`[Σ(X, x₀), (Z, z₀)]_* ≃ [(X, x₀), Ω(Z, z₀)]_*`. -/
def loopAdjunctionEquiv (X : Type*) [TopologicalSpace X] (x₀ : X)
    (Z : Type*) [TopologicalSpace Z] (z₀ : Z) :
    PointedHomotopySet (ReducedSuspension X x₀) (basepoint x₀) Z z₀ ≃
      PointedHomotopySet X x₀ (Ω Z z₀) (Path.refl z₀) where
  toFun := Quotient.map (sa := pointedHomotopySetoid (basepoint x₀) z₀)
    (sb := pointedHomotopySetoid x₀ (Path.refl z₀)) curry fun _ _ h ↦
      pointedHomotopySetoid_iff.mpr (curry_homotopicRel_iff.mpr (pointedHomotopySetoid_iff.mp h))
  invFun := Quotient.map (sa := pointedHomotopySetoid x₀ (Path.refl z₀))
    (sb := pointedHomotopySetoid (basepoint x₀) z₀) uncurry fun Ψ₀ Ψ₁ h ↦
      pointedHomotopySetoid_iff.mpr <| curry_homotopicRel_iff.mp <| by
        rw [curry_uncurry, curry_uncurry]
        exact pointedHomotopySetoid_iff.mp h
  left_inv c := by
    induction c with
    | hmk Φ =>
      rw [PointedHomotopySet.mk_def, Quotient.map_mk, Quotient.map_mk, uncurry_curry]
  right_inv c := by
    induction c with
    | hmk Ψ =>
      rw [PointedHomotopySet.mk_def, Quotient.map_mk, Quotient.map_mk, curry_uncurry]

section LoopAdjunctionEquivMk
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {x₀ : X} {z₀ : Z}

/-- Forward representative evaluation of `loopAdjunctionEquiv`. -/
@[simp, grind =] theorem loopAdjunctionEquiv_mk
    (Φ : BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀) :
    loopAdjunctionEquiv X x₀ Z z₀ (PointedHomotopySet.mk Φ) =
      PointedHomotopySet.mk (curry Φ) := by
  rw [loopAdjunctionEquiv, PointedHomotopySet.mk_def, PointedHomotopySet.mk_def]; rfl

end LoopAdjunctionEquivMk

/-- `loopAdjunctionEquiv` sends the constant class `const` to `const`. -/
@[grind =] theorem loopAdjunctionEquiv_const (X : Type*) [TopologicalSpace X] (x₀ : X)
    (Z : Type*) [TopologicalSpace Z] (z₀ : Z) :
    loopAdjunctionEquiv X x₀ Z z₀
        (PointedHomotopySet.const (ReducedSuspension X x₀) (basepoint x₀) Z z₀) =
      PointedHomotopySet.const X x₀ (Ω Z z₀) (Path.refl z₀) := by
  rw [PointedHomotopySet.const_def, loopAdjunctionEquiv_mk, PointedHomotopySet.const_def]
  congr 1

section LoopAdjunctionCogroup
variable {V W X Y Z : Type*} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]
  {v₀ : V} {w₀ : W} {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- Inverse representative evaluation of `loopAdjunctionEquiv`. -/
@[simp, grind =] theorem loopAdjunctionEquiv_symm_mk
    (Ψ : BasedMap X (Ω Z z₀) x₀ (Path.refl z₀)) :
    (loopAdjunctionEquiv X x₀ Z z₀).symm (PointedHomotopySet.mk Ψ) =
      PointedHomotopySet.mk (uncurry Ψ) := by
  apply (loopAdjunctionEquiv X x₀ Z z₀).injective
  rw [Equiv.apply_symm_apply, loopAdjunctionEquiv_mk, curry_uncurry]

/-- Naturality of `loopAdjunctionEquiv` in the source `(X, x₀)`. -/
theorem loopAdjunctionEquiv_naturality_left (e : C(V, X)) (he : e v₀ = x₀)
    (c : PointedHomotopySet (ReducedSuspension X x₀) (basepoint x₀) Z z₀) :
    loopAdjunctionEquiv V v₀ Z z₀
        (PointedHomotopySet.mapLeft (map e he) (map_basepoint e he) c) =
      PointedHomotopySet.mapLeft e he (loopAdjunctionEquiv X x₀ Z z₀ c) := by
  induction c with
  | hmk Φ =>
    rw [PointedHomotopySet.mapLeft_mk, loopAdjunctionEquiv_mk, loopAdjunctionEquiv_mk,
      PointedHomotopySet.mapLeft_mk, curry_precomp_map]

/-- Naturality of `loopAdjunctionEquiv` in the target `(Z, z₀)`. -/
theorem loopAdjunctionEquiv_naturality_right (g : C(Y, Z)) (hg : g y₀ = z₀)
    (c : PointedHomotopySet (ReducedSuspension X x₀) (basepoint x₀) Y y₀) :
    loopAdjunctionEquiv X x₀ Z z₀ (PointedHomotopySet.mapRight g hg c) =
      PointedHomotopySet.loopMapRight g hg (loopAdjunctionEquiv X x₀ Y y₀ c) := by
  induction c with
  | hmk Φ =>
    rw [PointedHomotopySet.mapRight_mk, loopAdjunctionEquiv_mk, loopAdjunctionEquiv_mk,
      PointedHomotopySet.loopMapRight_mk, curry_postcomp]

private def comulCyl (x₀ : X) :
    C(I × X, WedgeSum (fun _ : Bool ↦ basepoint x₀)) := by
  classical
  exact
    ⟨fun p ↦
      if (p.1 : ℝ) ≤ 1 / 2 then
        WedgeSum.incl (fun _ : Bool ↦ basepoint x₀) false
          (mk x₀ (unitInterval.firstHalf p.1, p.2))
      else
        WedgeSum.incl (fun _ : Bool ↦ basepoint x₀) true
          (mk x₀ (unitInterval.secondHalf p.1, p.2)),
      Continuous.if_le
        ((WedgeSum.incl _ false).continuous.comp ((mk x₀).continuous.comp
          ((unitInterval.firstHalf.continuous.comp continuous_fst).prodMk continuous_snd)))
        ((WedgeSum.incl _ true).continuous.comp ((mk x₀).continuous.comp
          ((unitInterval.secondHalf.continuous.comp continuous_fst).prodMk continuous_snd)))
        (continuous_subtypeVal.comp continuous_fst) continuous_const
        fun p hp ↦ by
          rw [unitInterval.firstHalf_of_ge_half hp.symm.le,
            unitInterval.secondHalf_of_le_half hp.le, mk_one, mk_zero,
            WedgeSum.incl_apply_self, WedgeSum.incl_apply_self]⟩

/-- Based pinch comultiplication
`c_X : C(ReducedSuspension X x₀, WedgeSum (fun _ : Bool ↦ basepoint x₀))` pinching `t = 1 / 2` to
the wedge point, traversing the `false` summand on `[0, 1 / 2]` and the `true` summand on
`[1 / 2, 1]`. -/
def comul (x₀ : X) :
    C(ReducedSuspension X x₀, WedgeSum (fun _ : Bool ↦ basepoint x₀)) :=
  lift (x₀ := x₀) (comulCyl x₀) (WedgeSum.base (fun _ : Bool ↦ basepoint x₀))
    (fun x ↦ by
      change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) h,
        unitInterval.firstHalf_zero, mk_zero, WedgeSum.incl_apply_self])
    (fun x ↦ by
      change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ (((1 : I) : ℝ) ≤ 1 / 2)),
        unitInterval.secondHalf_one, mk_one, WedgeSum.incl_apply_self])
    (fun t ↦ by
      change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
      split_ifs <;> rw [mk_basepoint, WedgeSum.incl_apply_self])

/-- `ReducedSuspension.comul x₀` preserves the basepoint. -/
@[simp, grind =] theorem comul_basepoint (x₀ : X) :
    comul x₀ (basepoint x₀) = WedgeSum.base (fun _ : Bool ↦ basepoint x₀) := by
  rw [comul, lift_basepoint]

/-- Lower-half evaluation (`t ≤ 1/2`) of `ReducedSuspension.comul x₀` on `mk x₀ (t, x)`. -/
theorem comul_mk_of_le {t : I} (ht : (t : ℝ) ≤ 1 / 2) (x : X) :
    comul x₀ (mk x₀ (t, x)) =
      WedgeSum.incl (fun _ : Bool ↦ basepoint x₀) false
        (mk x₀ (projIcc 0 1 zero_le_one (2 * (t : ℝ)), x)) := by
  rw [comul, lift_mk]
  change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, unitInterval.firstHalf_def]

/-- Upper-half evaluation (`¬ t ≤ 1/2`) of `ReducedSuspension.comul x₀` on `mk x₀ (t, x)`. -/
theorem comul_mk_of_not_le {t : I} (ht : ¬ (t : ℝ) ≤ 1 / 2) (x : X) :
    comul x₀ (mk x₀ (t, x)) =
      WedgeSum.incl (fun _ : Bool ↦ basepoint x₀) true
        (mk x₀ (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1), x)) := by
  rw [comul, lift_mk]
  change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht, unitInterval.secondHalf_def]

/-- Explicit piecewise formula for `ReducedSuspension.comul` on cylinder coordinates `(t, x)`. -/
theorem comul_def (x₀ : X) (t : I) (x : X) :
    comul x₀ (mk x₀ (t, x)) =
      if (t : ℝ) ≤ 1 / 2 then
        WedgeSum.incl (fun _ : Bool ↦ basepoint x₀) false
          (mk x₀ (projIcc 0 1 zero_le_one (2 * (t : ℝ)), x))
      else
        WedgeSum.incl (fun _ : Bool ↦ basepoint x₀) true
          (mk x₀ (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1), x)) := by
  split_ifs with ht
  · exact comul_mk_of_le ht x
  · exact comul_mk_of_not_le ht x

/-- Based time-reversal coinversion `r_X : C(ReducedSuspension X x₀, ReducedSuspension X x₀)`
sending `q_{Σ X}(t, x)` to `q_{Σ X}(σ t, x)`. -/
def coinv (x₀ : X) : C(ReducedSuspension X x₀, ReducedSuspension X x₀) :=
  lift (x₀ := x₀)
    ⟨fun p : I × X ↦ mk x₀ (σ p.1, p.2),
      (mk x₀).continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        continuous_snd)⟩
    (basepoint x₀)
    (fun x ↦ by change mk x₀ (σ 0, x) = basepoint x₀; rw [symm_zero, mk_one])
    (fun x ↦ by change mk x₀ (σ 1, x) = basepoint x₀; rw [symm_one, mk_zero])
    (fun t ↦ mk_basepoint x₀ (σ t))

/-- Evaluation of `ReducedSuspension.coinv x₀` on `mk x₀ (t, x)`. -/
@[simp, grind =] theorem coinv_mk (x₀ : X) (t : I) (x : X) :
    coinv x₀ (mk x₀ (t, x)) = mk x₀ (σ t, x) := by
  rw [coinv, lift_mk]; rfl

/-- `ReducedSuspension.coinv x₀` preserves `basepoint x₀`. -/
@[simp, grind =] theorem coinv_basepoint (x₀ : X) :
    coinv x₀ (basepoint x₀) = basepoint x₀ := by
  rw [coinv, lift_basepoint]

/-- Pointwise involution law `coinv x₀ (coinv x₀ c) = c`. -/
@[simp, grind =] theorem coinv_coinv (x₀ : X) (c : ReducedSuspension X x₀) :
    coinv x₀ (coinv x₀ c) = c := by
  induction c with | hmk p => rcases p with ⟨t, x⟩; simp

/-- Composition involution law `(coinv x₀).comp (coinv x₀) = id`. -/
@[simp, grind =] theorem coinv_comp_coinv (x₀ : X) :
    (coinv x₀).comp (coinv x₀) = ContinuousMap.id _ := by
  refine hom_ext fun ⟨t, x⟩ ↦ ?_; simp

/-- `ReducedSuspension.coinv x₀` as an involutive self-homeomorphism of `ReducedSuspension X x₀`. -/
def coinvHomeomorph (x₀ : X) : ReducedSuspension X x₀ ≃ₜ ReducedSuspension X x₀ where
  toFun := coinv x₀
  invFun := coinv x₀
  left_inv := coinv_coinv x₀
  right_inv := coinv_coinv x₀
  continuous_toFun := (coinv x₀).continuous
  continuous_invFun := (coinv x₀).continuous

/-- Forward evaluation of `coinvHomeomorph x₀` agrees with `coinv x₀`. -/
@[simp, grind =] theorem coinvHomeomorph_apply (x₀ : X) (c : ReducedSuspension X x₀) :
    coinvHomeomorph x₀ c = coinv x₀ c := by
  rw [coinvHomeomorph]; rfl

/-- `coinvHomeomorph x₀` is self-inverse. -/
@[simp, grind =] theorem coinvHomeomorph_symm (x₀ : X) :
    (coinvHomeomorph x₀).symm = coinvHomeomorph x₀ := by
  ext c; rw [coinvHomeomorph]; rfl

/-- Fold-and-pinch binary product of based maps `Σ(X, x₀) → (Z, z₀)` along `comul x₀`. -/
def wedgeMul (Φ₁ Φ₂ : BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀) :
    BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀ :=
  ⟨(WedgeSum.lift (x := fun _ : Bool ↦ basepoint x₀)
      (fun b ↦ Bool.rec Φ₁.val Φ₂.val b) z₀
      (fun b ↦ by cases b <;> [exact Φ₁.property; exact Φ₂.property])).comp (comul x₀),
    by simp⟩

/-- Underlying continuous map of `ReducedSuspension.wedgeMul Φ₁ Φ₂`. -/
theorem wedgeMul_def (Φ₁ Φ₂ : BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀) :
    (wedgeMul Φ₁ Φ₂).val =
      (WedgeSum.lift (x := fun _ : Bool ↦ basepoint x₀)
        (fun b ↦ Bool.rec Φ₁.val Φ₂.val b) z₀
        (fun b ↦ by cases b <;> [exact Φ₁.property; exact Φ₂.property])).comp (comul x₀) := by
  rw [wedgeMul]

/-- Under loop-suspension currying, `wedgeMul Φ₁ Φ₂` corresponds strictly to pointwise loop
concatenation `BasedMap.loopTrans (curry Φ₁) (curry Φ₂)`. -/
@[simp, grind =]
theorem curry_wedgeMul (Φ₁ Φ₂ : BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀) :
    curry (wedgeMul Φ₁ Φ₂) = BasedMap.loopTrans (curry Φ₁) (curry Φ₂) := by
  apply Subtype.ext; ext x t
  rw [curry_apply, BasedMap.loopTrans_apply, Path.trans_apply, wedgeMul_def,
    ContinuousMap.comp_apply]
  split_ifs with ht
  · rw [comul_mk_of_le ht, WedgeSum.lift_incl, curry_apply]
    refine congrArg (fun u : I ↦ Φ₁.val (mk x₀ (u, x))) (Subtype.ext ?_)
    rw [coe_projIcc]
    have hlo : (0 : ℝ) ≤ 2 * (t : ℝ) := mul_nonneg zero_le_two t.property.1
    have hhi : 2 * (t : ℝ) ≤ 1 := by linarith
    rw [min_eq_right hhi, max_eq_right hlo]
  · rw [comul_mk_of_not_le ht, WedgeSum.lift_incl, curry_apply]
    refine congrArg (fun u : I ↦ Φ₂.val (mk x₀ (u, x))) (Subtype.ext ?_)
    rw [coe_projIcc]
    have ht' : 1 / 2 < (t : ℝ) := not_le.mp ht
    have hlo : (0 : ℝ) ≤ 2 * (t : ℝ) - 1 := by linarith
    have hhi : 2 * (t : ℝ) - 1 ≤ 1 := by linarith [t.property.2]
    rw [min_eq_right hhi, max_eq_right hlo]

/-- Under loop-suspension currying, precomposing with `coinv x₀` corresponds strictly to pointwise
loop reversal `BasedMap.loopSymm`. -/
@[simp, grind =]
theorem curry_precomp_coinv (Φ : BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀) :
    curry ⟨Φ.val.comp (coinv x₀),
      (ContinuousMap.comp_apply Φ.val (coinv x₀) (basepoint x₀)).trans
        ((congrArg Φ.val (coinv_basepoint x₀)).trans Φ.property)⟩ =
      BasedMap.loopSymm (curry Φ) := by
  apply Subtype.ext; ext x t; simp

end LoopAdjunctionCogroup

end ReducedSuspension

namespace PointedHomotopySet

section SuspensionGroup
variable {V W X Y Z : Type*} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]
  {v₀ : V} {w₀ : W} {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- Multiplication on `[Σ(X, x₀), (Z, z₀)]_*` transported from `[X, Ω Z]_*` along
`ReducedSuspension.loopAdjunctionEquiv`. -/
@[expose, instance_reducible] def instMulReducedSuspension :
    Mul (PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀) :=
  ⟨fun a b ↦ (ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀).symm
    (ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀ a *
      ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀ b)⟩
attribute [instance] instMulReducedSuspension

/-- Identity element `1 = const` on `[Σ(X, x₀), (Z, z₀)]_*`. -/
@[expose, instance_reducible] def instOneReducedSuspension :
    One (PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀) :=
  ⟨const (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀⟩
attribute [instance] instOneReducedSuspension

/-- Inversion on `[Σ(X, x₀), (Z, z₀)]_*` transported from `[X, Ω Z]_*` along
`ReducedSuspension.loopAdjunctionEquiv`. -/
@[expose, instance_reducible] def instInvReducedSuspension :
    Inv (PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀) :=
  ⟨fun a ↦ (ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀).symm
    (ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀ a)⁻¹⟩
attribute [instance] instInvReducedSuspension

/-- The identity element `1` of `[Σ(X, x₀), (Z, z₀)]_*` is `const`. -/
theorem one_reducedSuspension_def :
    (1 : PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀) =
      const (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀ := rfl

/-- The constant class `const` in `[Σ(X, x₀), (Z, z₀)]_*` equals `1`. -/
@[simp, grind =] theorem const_eq_one_reducedSuspension :
    const (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀ =
      (1 : PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀) :=
  rfl

private theorem loopAdjunctionEquiv_mul
    (a b : PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀) :
    ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀
        (instMulReducedSuspension.mul a b) =
      ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀ a *
        ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀ b :=
  Equiv.apply_symm_apply _ _

private theorem loopAdjunctionEquiv_inv
    (a : PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀) :
    ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀
        (instInvReducedSuspension.inv a) =
      (ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀ a)⁻¹ :=
  Equiv.apply_symm_apply _ _

/-- Group structure on `[Σ(X, x₀), (Z, z₀)]_*` transported along the loop-suspension adjunction. -/
instance instGroupReducedSuspension :
    Group (PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀) where
  mul := instMulReducedSuspension.mul
  one := instOneReducedSuspension.one
  inv := instInvReducedSuspension.inv
  mul_assoc a b c := by
    apply (ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀).injective
    change ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀
        (instMulReducedSuspension.mul (instMulReducedSuspension.mul a b) c) =
      ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀
        (instMulReducedSuspension.mul a (instMulReducedSuspension.mul b c))
    rw [loopAdjunctionEquiv_mul, loopAdjunctionEquiv_mul, loopAdjunctionEquiv_mul,
      loopAdjunctionEquiv_mul, mul_assoc]
  one_mul a := by
    apply (ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀).injective
    change ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀
        (instMulReducedSuspension.mul (const _ _ _ _) a) = _
    rw [loopAdjunctionEquiv_mul, ReducedSuspension.loopAdjunctionEquiv_const,
      const_eq_one_loop, one_mul]
  mul_one a := by
    apply (ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀).injective
    change ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀
        (instMulReducedSuspension.mul a (const _ _ _ _)) = _
    rw [loopAdjunctionEquiv_mul, ReducedSuspension.loopAdjunctionEquiv_const,
      const_eq_one_loop, mul_one]
  inv_mul_cancel a := by
    apply (ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀).injective
    change ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀
        (instMulReducedSuspension.mul (instInvReducedSuspension.inv a) a) =
      ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀ (const _ _ _ _)
    rw [loopAdjunctionEquiv_mul, loopAdjunctionEquiv_inv,
      ReducedSuspension.loopAdjunctionEquiv_const, const_eq_one_loop, inv_mul_cancel]

/-- Multiplication in `[Σ(X, x₀), (Z, z₀)]_*` coincides on representatives with pinch-and-fold
comultiplication `ReducedSuspension.wedgeMul` along `ReducedSuspension.comul x₀`. -/
@[simp, grind =] theorem mk_mul_mk_reducedSuspension
    (Φ₁ Φ₂ : BasedMap (ReducedSuspension X x₀) Z (ReducedSuspension.basepoint x₀) z₀) :
    mk Φ₁ * mk Φ₂ = mk (ReducedSuspension.wedgeMul Φ₁ Φ₂) := by
  apply (ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀).injective
  rw [show mk Φ₁ * mk Φ₂ = instMulReducedSuspension.mul (mk Φ₁) (mk Φ₂) from rfl,
    loopAdjunctionEquiv_mul, ReducedSuspension.loopAdjunctionEquiv_mk,
    ReducedSuspension.loopAdjunctionEquiv_mk, ReducedSuspension.loopAdjunctionEquiv_mk,
    mk_mul_mk_loop, ReducedSuspension.curry_wedgeMul]

/-- Inversion in `[Σ(X, x₀), (Z, z₀)]_*` coincides with precomposition along the time-reversal
coinversion `ReducedSuspension.coinv x₀`. -/
@[simp, grind =] theorem inv_eq_mapLeft_coinv
    (a : PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀) :
    a⁻¹ = mapLeft (ReducedSuspension.coinv x₀) (ReducedSuspension.coinv_basepoint x₀) a := by
  induction a with
  | hmk Φ =>
    apply (ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀).injective
    rw [show (mk Φ)⁻¹ = instInvReducedSuspension.inv (mk Φ) from rfl,
      loopAdjunctionEquiv_inv, mapLeft_mk, ReducedSuspension.loopAdjunctionEquiv_mk,
      ReducedSuspension.loopAdjunctionEquiv_mk, inv_mk_loop,
      ReducedSuspension.curry_precomp_coinv]

end SuspensionGroup

/-- Natural group isomorphism `[Σ(X, x₀), (Z, z₀)]_* ≃* [(X, x₀), Ω(Z, z₀)]_*` upgrading
`ReducedSuspension.loopAdjunctionEquiv`. -/
def suspensionLoopMulEquiv (X : Type*) [TopologicalSpace X] (x₀ : X)
    (Z : Type*) [TopologicalSpace Z] (z₀ : Z) :
    PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀ ≃*
      PointedHomotopySet X x₀ (Ω Z z₀) (Path.refl z₀) where
  toEquiv := ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀
  map_mul' := loopAdjunctionEquiv_mul

section SuspensionGroupHom
variable {V W X Y Z : Type*} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]
  {v₀ : V} {w₀ : W} {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- Forward evaluation of `suspensionLoopMulEquiv`. -/
@[simp, grind =] theorem suspensionLoopMulEquiv_apply
    (a : PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀) :
    suspensionLoopMulEquiv X x₀ Z z₀ a = ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀ a := by
  rw [suspensionLoopMulEquiv]; rfl

/-- Inverse evaluation of `suspensionLoopMulEquiv`. -/
@[simp, grind =] theorem suspensionLoopMulEquiv_symm_apply
    (b : PointedHomotopySet X x₀ (Ω Z z₀) (Path.refl z₀)) :
    (suspensionLoopMulEquiv X x₀ Z z₀).symm b =
      (ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀).symm b := by
  rw [suspensionLoopMulEquiv]; rfl

/-- Contravariant functoriality `(Σ e)^* : [Σ X, Z]_* →* [Σ V, Z]_*` is a group homomorphism. -/
def suspensionMapLeftHom (e : C(V, X)) (he : e v₀ = x₀) :
    PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀ →*
      PointedHomotopySet (ReducedSuspension V v₀) (ReducedSuspension.basepoint v₀) Z z₀ where
  toFun := mapLeft (ReducedSuspension.map e he) (ReducedSuspension.map_basepoint e he)
  map_one' := mapLeft_const _ _
  map_mul' a b := by
    apply (ReducedSuspension.loopAdjunctionEquiv V v₀ Z z₀).injective
    rw [show mapLeft (ReducedSuspension.map e he) _ a *
        mapLeft (ReducedSuspension.map e he) _ b =
        instMulReducedSuspension.mul _ _ from rfl,
      loopAdjunctionEquiv_mul,
      ReducedSuspension.loopAdjunctionEquiv_naturality_left,
      ReducedSuspension.loopAdjunctionEquiv_naturality_left,
      ReducedSuspension.loopAdjunctionEquiv_naturality_left,
      show a * b = instMulReducedSuspension.mul a b from rfl,
      loopAdjunctionEquiv_mul,
      ← loopMapLeftHom_apply e he, ← loopMapLeftHom_apply e he, ← loopMapLeftHom_apply e he,
      map_mul]

/-- Underlying function of `suspensionMapLeftHom e he`. -/
theorem suspensionMapLeftHom_def (e : C(V, X)) (he : e v₀ = x₀) :
    (suspensionMapLeftHom e he :
      PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀ →
        PointedHomotopySet (ReducedSuspension V v₀) (ReducedSuspension.basepoint v₀) Z z₀) =
      mapLeft (ReducedSuspension.map e he) (ReducedSuspension.map_basepoint e he) := by
  rw [suspensionMapLeftHom]; rfl

/-- Evaluation of `suspensionMapLeftHom e he`. -/
@[simp, grind =] theorem suspensionMapLeftHom_apply (e : C(V, X)) (he : e v₀ = x₀)
    (a : PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀) :
    suspensionMapLeftHom e he a =
      mapLeft (ReducedSuspension.map e he) (ReducedSuspension.map_basepoint e he) a := by
  rw [suspensionMapLeftHom_def]

/-- Covariant functoriality `g_* : [Σ X, Y]_* →* [Σ X, Z]_*` is a group homomorphism. -/
def suspensionMapRightHom (g : C(Y, Z)) (hg : g y₀ = z₀) :
    PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Y y₀ →*
      PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀ where
  toFun := mapRight g hg
  map_one' := mapRight_const _ _
  map_mul' a b := by
    apply (ReducedSuspension.loopAdjunctionEquiv X x₀ Z z₀).injective
    rw [show mapRight g hg a * mapRight g hg b =
        instMulReducedSuspension.mul _ _ from rfl,
      loopAdjunctionEquiv_mul,
      ReducedSuspension.loopAdjunctionEquiv_naturality_right,
      ReducedSuspension.loopAdjunctionEquiv_naturality_right,
      ReducedSuspension.loopAdjunctionEquiv_naturality_right,
      show a * b = instMulReducedSuspension.mul a b from rfl,
      loopAdjunctionEquiv_mul,
      ← loopMapRightHom_apply g hg, ← loopMapRightHom_apply g hg, ← loopMapRightHom_apply g hg,
      map_mul]

/-- Underlying function of `suspensionMapRightHom g hg`. -/
theorem suspensionMapRightHom_def (g : C(Y, Z)) (hg : g y₀ = z₀) :
    (suspensionMapRightHom g hg :
      PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Y y₀ →
        PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀) =
      mapRight g hg := by
  rw [suspensionMapRightHom]; rfl

/-- Evaluation of `suspensionMapRightHom g hg`. -/
@[simp, grind =] theorem suspensionMapRightHom_apply (g : C(Y, Z)) (hg : g y₀ = z₀)
    (a : PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Y y₀) :
    suspensionMapRightHom g hg a = mapRight g hg a := by
  rw [suspensionMapRightHom_def]

private theorem wedgeMul_loopTrans_interchange
    (a b c d : BasedMap (ReducedSuspension X x₀) (Ω Z z₀)
      (ReducedSuspension.basepoint x₀) (Path.refl z₀)) :
    ReducedSuspension.wedgeMul (BasedMap.loopTrans a b) (BasedMap.loopTrans c d) =
      BasedMap.loopTrans (ReducedSuspension.wedgeMul a c) (ReducedSuspension.wedgeMul b d) := by
  apply Subtype.ext
  refine ReducedSuspension.hom_ext fun ⟨s, x⟩ ↦ Path.ext <| funext fun t ↦ ?_
  rw [BasedMap.loopTrans_apply, ReducedSuspension.wedgeMul_def, ReducedSuspension.wedgeMul_def,
    ReducedSuspension.wedgeMul_def, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
    ContinuousMap.comp_apply]
  rcases le_or_gt (s : ℝ) (1 / 2) with hs | hs
  · rw [ReducedSuspension.comul_mk_of_le hs, WedgeSum.lift_incl, WedgeSum.lift_incl,
      WedgeSum.lift_incl]
    exact congrArg (· t) (BasedMap.loopTrans_apply a b _)
  · have hs' : ¬ (s : ℝ) ≤ 1 / 2 := not_le.mpr hs
    rw [ReducedSuspension.comul_mk_of_not_le hs', WedgeSum.lift_incl, WedgeSum.lift_incl,
      WedgeSum.lift_incl]
    exact congrArg (· t) (BasedMap.loopTrans_apply c d _)

/-- On `[Σ(X, x₀), Ω(Z, z₀)]_*`, the source suspension multiplication `instMulReducedSuspension`
coincides with the target loop multiplication `loopMul` (`instMulLoop`) by Eckmann--Hilton
interchange. -/
theorem mul_reducedSuspension_eq_loopMul
    (a b : PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀)
      (Ω Z z₀) (Path.refl z₀)) :
    instMulReducedSuspension.mul a b = loopMul a b := by
  let e := const (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) (Ω Z z₀) (Path.refl z₀)
  let m₁ : PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀)
      (Ω Z z₀) (Path.refl z₀) →
      PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀)
        (Ω Z z₀) (Path.refl z₀) →
      PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀)
        (Ω Z z₀) (Path.refl z₀) := instMulReducedSuspension.mul
  let m₂ := loopMul (W := ReducedSuspension X x₀) (w₀ := ReducedSuspension.basepoint x₀)
    (X := Z) (x₀ := z₀)
  have hu₁ : EckmannHilton.IsUnital m₁ e :=
    { left_id := instGroupReducedSuspension.one_mul
      right_id := instGroupReducedSuspension.mul_one }
  have hu₂ : EckmannHilton.IsUnital m₂ e :=
    { left_id := instGroupLoop.one_mul
      right_id := instGroupLoop.mul_one }
  have hdistrib : ∀ p q r s, m₁ (m₂ p q) (m₂ r s) = m₂ (m₁ p r) (m₁ q s) := by
    intro p q r s
    induction p with | hmk ua => induction q with | hmk ub =>
    induction r with | hmk uc => induction s with | hmk ud =>
    dsimp only [m₁, m₂]
    rw [loopMul_def, loopMul_def,
      show instMulReducedSuspension.mul (mk (BasedMap.loopTrans ua ub))
        (mk (BasedMap.loopTrans uc ud)) =
        mk (BasedMap.loopTrans ua ub) * mk (BasedMap.loopTrans uc ud) from rfl,
      show instMulReducedSuspension.mul (mk ua) (mk uc) = mk ua * mk uc from rfl,
      show instMulReducedSuspension.mul (mk ub) (mk ud) = mk ub * mk ud from rfl,
      mk_mul_mk_reducedSuspension, mk_mul_mk_reducedSuspension, mk_mul_mk_reducedSuspension,
      loopMul_def, wedgeMul_loopTrans_interchange]
  exact congrFun₂ (EckmannHilton.mul hu₁ hu₂ hdistrib) a b

end SuspensionGroupHom

/-- Iterated group isomorphism `[Σ(Σ(X, x₀)), (Z, z₀)]_* ≃* [(X, x₀), Ω(Ω(Z, z₀))]_*`. -/
def doubleSuspensionDoubleLoopMulEquiv (X : Type*) [TopologicalSpace X] (x₀ : X)
    (Z : Type*) [TopologicalSpace Z] (z₀ : Z) :
    PointedHomotopySet
        (ReducedSuspension (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀))
        (ReducedSuspension.basepoint (ReducedSuspension.basepoint x₀)) Z z₀ ≃*
      PointedHomotopySet X x₀ (Ω (Ω Z z₀) (Path.refl z₀)) (Path.refl (Path.refl z₀)) where
  toEquiv :=
    (ReducedSuspension.loopAdjunctionEquiv (ReducedSuspension X x₀)
      (ReducedSuspension.basepoint x₀) Z z₀).trans
      (ReducedSuspension.loopAdjunctionEquiv X x₀ (Ω Z z₀) (Path.refl z₀))
  map_mul' a b := by
    change ReducedSuspension.loopAdjunctionEquiv X x₀ (Ω Z z₀) (Path.refl z₀)
        (ReducedSuspension.loopAdjunctionEquiv (ReducedSuspension X x₀)
          (ReducedSuspension.basepoint x₀) Z z₀ (instMulReducedSuspension.mul a b)) =
      ReducedSuspension.loopAdjunctionEquiv X x₀ (Ω Z z₀) (Path.refl z₀)
        (ReducedSuspension.loopAdjunctionEquiv (ReducedSuspension X x₀)
          (ReducedSuspension.basepoint x₀) Z z₀ a) *
      ReducedSuspension.loopAdjunctionEquiv X x₀ (Ω Z z₀) (Path.refl z₀)
        (ReducedSuspension.loopAdjunctionEquiv (ReducedSuspension X x₀)
          (ReducedSuspension.basepoint x₀) Z z₀ b)
    rw [loopAdjunctionEquiv_mul,
      show @HMul.hMul _ _ _ (@instHMul _ instMulLoop) _ _ = loopMul _ _ from rfl,
      ← mul_reducedSuspension_eq_loopMul, loopAdjunctionEquiv_mul]

section DoubleSuspensionCommGroup
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {x₀ : X} {z₀ : Z}

/-- Forward evaluation of `doubleSuspensionDoubleLoopMulEquiv`. -/
@[simp, grind =] theorem doubleSuspensionDoubleLoopMulEquiv_apply
    (a : PointedHomotopySet
      (ReducedSuspension (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀))
      (ReducedSuspension.basepoint (ReducedSuspension.basepoint x₀)) Z z₀) :
    doubleSuspensionDoubleLoopMulEquiv X x₀ Z z₀ a =
      ReducedSuspension.loopAdjunctionEquiv X x₀ (Ω Z z₀) (Path.refl z₀)
        (ReducedSuspension.loopAdjunctionEquiv (ReducedSuspension X x₀)
          (ReducedSuspension.basepoint x₀) Z z₀ a) := by
  rw [doubleSuspensionDoubleLoopMulEquiv]; rfl

/-- Multiplication in `[Σ(Σ(X, x₀)), (Z, z₀)]_*` is commutative via the double-loop adjunction
isomorphism onto `[X, Ω(Ω Z)]_*`. -/
theorem mul_comm_doubleReducedSuspension
    (a b : PointedHomotopySet
      (ReducedSuspension (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀))
      (ReducedSuspension.basepoint (ReducedSuspension.basepoint x₀)) Z z₀) :
    a * b = b * a := by
  apply (doubleSuspensionDoubleLoopMulEquiv X x₀ Z z₀).injective
  rw [map_mul, map_mul, mul_comm]

/-- Abelian group structure on `[Σ(Σ(X, x₀)), (Z, z₀)]_*`. -/
instance instCommGroupDoubleReducedSuspension :
    CommGroup (PointedHomotopySet
      (ReducedSuspension (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀))
      (ReducedSuspension.basepoint (ReducedSuspension.basepoint x₀)) Z z₀) :=
  { instGroupReducedSuspension with mul_comm := mul_comm_doubleReducedSuspension }

end DoubleSuspensionCommGroup

end PointedHomotopySet

end TauCeti

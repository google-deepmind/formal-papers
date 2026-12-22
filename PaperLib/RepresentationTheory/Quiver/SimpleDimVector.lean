/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Quiver.BurnsideDensity
public import PaperLib.RepresentationTheory.Quiver.StrongConnectivity
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic

import PaperLib.RepresentationTheory.Quiver.ArrowContraction
import PaperLib.RepresentationTheory.Quiver.SimpleDimNecessity
import PaperLib.RepresentationTheory.Quiver.SimpleDimReduction

/-!
# Classification of Dimension Vectors of Simple Quiver Representations

This module completes the proof of **Le Bruyn--Procesi's Theorem 1** (Le Bruyn and Procesi, 1990),
combining `SimpleDimNecessity`, `BurnsideDensity`, `ArrowContraction`, and `SimpleDimReduction`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

A dimension vector `d : Q → ℕ` on a finite quiver `Q` is the dimension vector of a simple
representation of `Q` over an algebraically closed field `k` if and only if
`Quiver.IsSimpleDimVector Q d` holds, i.e., one of:

1. `d = Pi.single i 1` for a loopless vertex `i : Q` (`IsEmpty (i ⟶ i)`);
2. `Quiver.dimSupport d` is an oriented cycle `Quiver.IsOrientedCycleOn Q (Quiver.dimSupport d)` and
   `d i = 1` for every `i ∈ Quiver.dimSupport d`; or
3. `Quiver.dimSupport d` is nonempty, strongly connected, not an oriented cycle, and satisfies the
   Euler inequalities `⟨d, s_i⟩ ≤ 0` and `⟨s_i, d⟩ ≤ 0` for all `i : Q`.

Moreover, over any infinite field `k`, every `Quiver.IsSimpleDimVector Q d` outside Case (1) admits
a positively Burnside-surjective representation in `TauCeti.dimensionRepSpace k Q d`, and Case (1)
is realized by the zero representation.

## Main results

* `TauCeti.RepSpace.isPosBurnsideSurjective_extendByZeroFullSubquiver`: zero extension from a
  full subquiver preserves `IsPosBurnsideSurjective` when vertex spaces outside the support vanish.
* `Quiver.exists_posBurnside_of_stronglyConnected_not_isOrientedCycleOn`: constructive sufficiency
  for non-cyclic strongly connected quivers over an infinite field.
* `Quiver.exists_posBurnside_of_isSimpleDimVector_nonSingle`,
  `Quiver.exists_simpleRep_of_isSimpleDimVector`: full sufficiency over any infinite field `k`.
* `Quiver.isSimpleDimVector_iff_exists_simpleRep`,
  `Quiver.isSimpleDimVector_iff_exists_simple_quiverRep`: full Le Bruyn--Procesi Theorem 1 over
  any algebraically closed field `k`.
* `Quiver.twoLoop_isSimpleDimVector`, `Quiver.oneLoop_isSimpleDimVector_iff`: non-vacuity and
  edge-case witnesses on the two-loop and one-loop one-vertex quivers.

## References

* L. Le Bruyn and C. Procesi, *Semisimple representations of quivers*, Trans. Amer. Math. Soc.
  **317** (1990), no. 2, 585--598, `doi:10.1090/s0002-9947-1990-0958897-0`.
* H. Derksen and J. Weyman, *An Introduction to Quiver Representations*, Graduate Studies in
  Mathematics **184**, Amer. Math. Soc., Providence, RI, 2017, `doi:10.1090/gsm/184`,
  `ISBN 978-1-4704-2556-2`.
* A. Kirillov Jr., *Quiver Representations and Quiver Varieties*, Graduate Studies in
  Mathematics **174**, Amer. Math. Soc., Providence, RI, 2016, `doi:10.1090/gsm/174`,
  `ISBN 978-1-4704-2307-0`.
* Lydia Gösmann, *A nilpotent version of the first Kac conjecture*, arXiv:2610.37207 (2026)
  (source licensed under CC BY 4.0).

## Tags

quiver representation, simple representation, dimension vector, Le Bruyn-Procesi theorem,
Burnside density
-/

public section

open scoped BigOperators
open CategoryTheory

/-! ### 1. Full-Subquiver Zero Extension for Positive Burnside Surjectivity -/

namespace TauCeti.RepSpace

universe u v w t

private lemma length_mapPath_fullSubquiver {Q : Type v} [Quiver.{w} Q] (S : Set Q) :
    ∀ {u v : _root_.Quiver.FullSubquiver S} (q : _root_.Quiver.Path u v),
      ((_root_.Quiver.fullSubquiverIncl S).mapPath q).length = q.length
  | _, _, .nil => rfl
  | _, _, .cons q _ => congrArg Nat.succ (length_mapPath_fullSubquiver S q)

private lemma evalPath_extendByZeroFullSubquiver {k : Type u} [Field k]
    {Q : Type v} [Quiver.{w} Q] {V : Q → Type t} [∀ a, AddCommGroup (V a)]
    [∀ a, Module k (V a)] (S : Set Q) [DecidablePred (· ∈ S)]
    (x' : RepSpace k (_root_.Quiver.FullSubquiver S) (fun v ↦ V v.val)) :
    ∀ {u v : _root_.Quiver.FullSubquiver S} (q : _root_.Quiver.Path u v),
      x'.evalPath q =
        (extendByZeroFullSubquiver S x').evalPath ((_root_.Quiver.fullSubquiverIncl S).mapPath q)
  | _, _, .nil => rfl
  | c, d, .cons (b := b) q e => by
    rw [evalPath_cons, Prefunctor.mapPath_cons, evalPath_cons,
      evalPath_extendByZeroFullSubquiver S x' q]
    congr 1
    ext w
    change x' b d e w = extendByZeroFullSubquiver S x' b.val d.val e w
    dsimp only [extendByZeroFullSubquiver]
    rw [dite_eq_left b.property, dite_eq_left d.property]

private lemma pathEnd_repSpace_lof_self {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    {V : Q → Type t} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)] [DecidableEq Q]
    (x : RepSpace k Q V) {a b : Q} (p : _root_.Quiver.Path a b) (w : V a) :
    @Eq (DirectSum Q V)
      ((TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a, b, p⟩ : Module.End k (DirectSum Q V))
        (DirectSum.lof k Q V a w))
      (DirectSum.lof k Q V b (x.evalPath p w)) := by
  let Vq := TauCeti.QuiverRep.vertexSpace k Q x.toQuiverRep
  let wq : Vq a := w
  suffices h : @Eq (DirectSum Q Vq)
      ((TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a, b, p⟩) (DirectSum.lof k Q Vq a wq))
      (DirectSum.lof k Q Vq b (x.evalPath p wq)) from h
  rw [TauCeti.QuiverRep.pathEnd_mk_apply, DirectSum.component.lof_self,
    TauCeti.RepSpace.mapₗ_toQuiverRep]
  rfl

private lemma pathEnd_repSpace_lof_ne {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    {V : Q → Type t} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)] [DecidableEq Q]
    (x : RepSpace k Q V) {a b : Q} (p : _root_.Quiver.Path a b) {c : Q} (h : c ≠ a) (w : V c) :
    @Eq (DirectSum Q V)
      ((TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a, b, p⟩ : Module.End k (DirectSum Q V))
        (DirectSum.lof k Q V c w))
      0 := by
  let Vq := TauCeti.QuiverRep.vertexSpace k Q x.toQuiverRep
  let wq : Vq c := w
  suffices h0 : @Eq (DirectSum Q Vq)
      ((TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a, b, p⟩) (DirectSum.lof k Q Vq c wq))
      0 from h0
  rw [TauCeti.QuiverRep.pathEnd_mk_apply, DirectSum.component.of, dite_eq_right h, map_zero,
    map_zero]

/-- Extending a positively Burnside-surjective representation on `Quiver.FullSubquiver S` by zero
outside `S` preserves `IsPosBurnsideSurjective` provided `V a` is trivial for all `a ∉ S`. -/
theorem isPosBurnsideSurjective_extendByZeroFullSubquiver {k : Type u} [Field k]
    {Q : Type v} [Quiver.{w} Q] {V : Q → Type t} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]
    (S : Set Q) [DecidablePred (· ∈ S)]
    {x' : RepSpace k (_root_.Quiver.FullSubquiver S) (fun v ↦ V v.val)}
    (hx' : x'.IsPosBurnsideSurjective)
    (hzero : ∀ a : Q, a ∉ S → Subsingleton (V a)) :
    (extendByZeroFullSubquiver S x').IsPosBurnsideSurjective := by
  classical
  -- Step 1: Identify `DirectSum (FullSubquiver S) V'` with `DirectSum Q V` via `V a = 0` off `S`.
  let Q' := _root_.Quiver.FullSubquiver S
  let V' : Q' → Type t := fun v ↦ V v.val
  let x := extendByZeroFullSubquiver S x'
  let W' := DirectSum Q' V'
  let W := DirectSum Q V
  let toW : W' →ₗ[k] W := DirectSum.toModule k Q' W (fun v ↦ DirectSum.lof k Q V v.val)
  let toW' : W →ₗ[k] W' :=
    DirectSum.toModule k Q W' (fun a ↦ if ha : a ∈ S then DirectSum.lof k Q' V' ⟨a, ha⟩ else 0)
  have hcomp_lr : toW'.comp toW = LinearMap.id := by
    refine DirectSum.linearMap_ext k fun v ↦ LinearMap.ext fun w ↦ ?_
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply, toW, toW']
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof, dite_eq_left v.property]
  have hcomp_rl : toW.comp toW' = LinearMap.id := by
    refine DirectSum.linearMap_ext k fun a ↦ LinearMap.ext fun w ↦ ?_
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply, toW, toW']
    rw [DirectSum.toModule_lof]
    by_cases ha : a ∈ S
    · rw [dite_eq_left ha, DirectSum.toModule_lof]
    · have instSub : Subsingleton (V a) := hzero a ha
      have hw0 : w = 0 := Subsingleton.elim w 0
      subst hw0
      rw [dite_eq_right ha, LinearMap.zero_apply, map_zero, map_zero]
  let E : W' ≃ₗ[k] W :=
    { toFun := toW
      invFun := toW'
      map_add' := map_add toW
      map_smul' := map_smul toW
      left_inv z := LinearMap.congr_fun hcomp_lr z
      right_inv z := LinearMap.congr_fun hcomp_rl z }
  -- Step 2: Intertwine positive-length path endomorphisms along `E`.
  have hpathEnd_conj : ∀ {u v : Q'} (q : _root_.Quiver.Path u v),
      (TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep
          ⟨(_root_.Quiver.fullSubquiverIncl S).obj u, (_root_.Quiver.fullSubquiverIncl S).obj v,
            (_root_.Quiver.fullSubquiverIncl S).mapPath q⟩ : Module.End k W) =
        E.toLinearMap ∘ₗ
          (TauCeti.QuiverRep.pathEnd k Q' x'.toQuiverRep ⟨u, v, q⟩ : Module.End k W') ∘ₗ
          E.symm.toLinearMap := fun {u v} q ↦ by
    let Px : Module.End k W :=
      TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep
        ⟨(_root_.Quiver.fullSubquiverIncl S).obj u, (_root_.Quiver.fullSubquiverIncl S).obj v,
          (_root_.Quiver.fullSubquiverIncl S).mapPath q⟩
    let Px' : Module.End k W' :=
      TauCeti.QuiverRep.pathEnd k Q' x'.toQuiverRep ⟨u, v, q⟩
    change Px = E.toLinearMap ∘ₗ Px' ∘ₗ E.symm.toLinearMap
    refine DirectSum.linearMap_ext (M := V) k fun a ↦ LinearMap.ext fun w ↦ ?_
    change Px (DirectSum.lof k Q V a w) = E (Px' (toW' (DirectSum.lof k Q V a w)))
    have htoW' : toW' (DirectSum.lof k Q V a w) =
        if ha : a ∈ S then DirectSum.lof k Q' V' ⟨a, ha⟩ w else 0 := by
      dsimp only [toW']
      rw [DirectSum.toModule_lof]
      split_ifs <;> rfl
    by_cases hau : a = u.val
    · subst hau
      have hlhs : Px (DirectSum.lof k Q V u.val w) =
          DirectSum.lof k Q V v.val (x'.evalPath q w) := by
        have h1 : Px (DirectSum.lof k Q V u.val w) =
            DirectSum.lof k Q V ((_root_.Quiver.fullSubquiverIncl S).obj v)
              (x.evalPath ((_root_.Quiver.fullSubquiverIncl S).mapPath q) w) :=
          pathEnd_repSpace_lof_self x ((_root_.Quiver.fullSubquiverIncl S).mapPath q) w
        rw [h1, ← evalPath_extendByZeroFullSubquiver S x' q]
        rfl
      have htoW_u : toW' (DirectSum.lof k Q V u.val w) = DirectSum.lof k Q' V' u w := by
        rw [htoW', dite_eq_left u.property]
      have hPx'_u : Px' (DirectSum.lof k Q' V' u w) =
          DirectSum.lof k Q' V' v (x'.evalPath q w) :=
        pathEnd_repSpace_lof_self x' q w
      have hrhs : E (Px' (toW' (DirectSum.lof k Q V u.val w))) =
          DirectSum.lof k Q V v.val (x'.evalPath q w) := by
        rw [htoW_u, hPx'_u]
        change toW (DirectSum.lof k Q' V' v (x'.evalPath q w)) = _
        exact DirectSum.toModule_lof _ _ _
      exact hlhs.trans hrhs.symm
    · have hlhs : Px (DirectSum.lof k Q V a w) = 0 :=
        pathEnd_repSpace_lof_ne x ((_root_.Quiver.fullSubquiverIncl S).mapPath q)
          (hau : a ≠ (_root_.Quiver.fullSubquiverIncl S).obj u) w
      have hrhs : E (Px' (toW' (DirectSum.lof k Q V a w))) = 0 := by
        rw [htoW']
        by_cases ha : a ∈ S
        · rw [dite_eq_left ha]
          have hne : (⟨a, ha⟩ : Q') ≠ u :=
            fun h ↦ hau (congrArg _root_.Quiver.FullSubquiver.val h)
          have hp : Px' (DirectSum.lof k Q' V' ⟨a, ha⟩ w) = 0 :=
            pathEnd_repSpace_lof_ne x' q hne w
          rw [hp, map_zero]
        · rw [dite_eq_right ha, map_zero, map_zero]
      exact hlhs.trans hrhs.symm
  -- Step 3: Transfer positive Burnside surjectivity via `Submodule.span_induction`.
  rw [isPosBurnsideSurjective_iff, eq_top_iff]
  intro T _
  rw [isPosBurnsideSurjective_iff, eq_top_iff] at hx'
  let J : Submodule k (Module.End k W) := Submodule.span k
    (Set.range fun p : Σ (a b : Q), {q : _root_.Quiver.Path a b // 0 < q.length} ↦
      TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨p.1, p.2.1, p.2.2.val⟩)
  let T' : Module.End k W' := E.symm.toLinearMap ∘ₗ T ∘ₗ E.toLinearMap
  have hT' : T' ∈ (Submodule.span k
      (Set.range fun p : Σ (a b : Q'), {q : _root_.Quiver.Path a b // 0 < q.length} ↦
        TauCeti.QuiverRep.pathEnd k Q' x'.toQuiverRep ⟨p.1, p.2.1, p.2.2.val⟩) :
      Submodule k (Module.End k W')) :=
    hx' trivial
  have hconj : E.toLinearMap ∘ₗ T' ∘ₗ E.symm.toLinearMap ∈ J := by
    refine Submodule.span_induction (p := fun A _ ↦ E.toLinearMap ∘ₗ A ∘ₗ E.symm.toLinearMap ∈ J)
      ?_ ?_ ?_ ?_ hT'
    · rintro _ ⟨⟨u, v, q, hq⟩, rfl⟩
      dsimp only
      have heq := hpathEnd_conj q
      change (E.toLinearMap ∘ₗ (TauCeti.QuiverRep.pathEnd k Q' x'.toQuiverRep ⟨u, v, q⟩ :
          Module.End k W') ∘ₗ E.symm.toLinearMap) ∈ J
      rw [← heq]
      refine Submodule.subset_span ⟨⟨(_root_.Quiver.fullSubquiverIncl S).obj u,
        (_root_.Quiver.fullSubquiverIncl S).obj v, (_root_.Quiver.fullSubquiverIncl S).mapPath q,
        ?_⟩, rfl⟩
      rw [length_mapPath_fullSubquiver]
      exact hq
    · simp
    · intro A B _ _ hA hB
      rw [LinearMap.add_comp, LinearMap.comp_add]
      exact J.add_mem hA hB
    · intro c A _ hA
      rw [LinearMap.smul_comp, LinearMap.comp_smul]
      exact J.smul_mem c hA
  have hTeq : E.toLinearMap ∘ₗ T' ∘ₗ E.symm.toLinearMap = T := by
    ext z
    simp [T']
  exact hTeq ▸ hconj

end TauCeti.RepSpace

/-! ### 2. Constructive Sufficiency and Le Bruyn--Procesi Theorem 1 -/

namespace Quiver

universe u v w t

section Sufficiency

private theorem exists_posBurnside_stronglyConnected_aux
    (k : Type u) [Field k] [Infinite k] :
    ∀ (N : ℕ) (Q : Type v) [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
      (d : Q → ℕ),
      (∑ a : Q, d a) = N →
      (∀ a : Q, 0 < d a) →
      IsStronglyConnected Q →
      ¬ IsOrientedCycleOn Q Set.univ →
      (∀ a : Q, d a ≤ ∑ x : Q, Fintype.card (x ⟶ a) * d x) →
      (∀ a : Q, d a ≤ ∑ y : Q, Fintype.card (a ⟶ y) * d y) →
      ∃ x : TauCeti.RepSpace k Q (fun a ↦ Fin (d a) → k), x.IsPosBurnsideSurjective := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro Q _ _ _ d hN hd_pos hsc hnc heul_in heul_out
    classical
    by_cases hM : ∃ v₀ : Q, 2 ≤ d v₀
    · by_cases hcard : 2 ≤ Fintype.card Q
      -- Step 1: When `|Q| ≥ 2` and `max d ≥ 2`, apply the Le Bruyn--Procesi dichotomy.
      · rcases combinatorial_dichotomy_of_isSimpleDimVector hcard hd_pos hM hsc hnc heul_in heul_out
          with ⟨i, hi2, hd'_in, hd'_out, hstrict_in, hstrict_out⟩ |
            ⟨u, v, huv, _, hduv, hc1, hout_u, hin_v⟩
        · let d' : Q → ℕ := fun a ↦ if a = i then d i - 1 else d a
          have hd'_pos : ∀ a : Q, 0 < d' a := fun a ↦ by
            dsimp only [d']; by_cases hai : a = i
            · rw [ite_eq_left hai]; omega
            · rw [ite_eq_right hai]; exact hd_pos a
          have hsum_lt : (∑ a : Q, d' a) < N := by
            rw [← hN, ← Finset.add_sum_erase Finset.univ d' (Finset.mem_univ i),
              ← Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)]
            have her : ∑ a ∈ Finset.univ.erase i, d' a = ∑ a ∈ Finset.univ.erase i, d a :=
              Finset.sum_congr rfl fun a ha ↦ by
                dsimp only [d']; rw [ite_eq_right (Finset.ne_of_mem_erase ha)]
            rw [her]
            have hdi' : d' i = d i - 1 := ite_eq_left rfl
            omega
          obtain ⟨x', hx'⟩ := ih (∑ a : Q, d' a) hsum_lt Q d' rfl hd'_pos hsc hnc hd'_in hd'_out
          obtain ⟨x_aug, hx_aug⟩ :=
            exists_posBurnside_unitDecrement k i d' (hd'_pos i) hstrict_in hstrict_out x' hx'
          have hdeq : ∀ a : Q, (if a = i then d' i + 1 else d' a) = d a := fun a ↦ by
            dsimp only [d']; by_cases hai : a = i
            · rw [ite_eq_left hai, ite_eq_left rfl, hai]; omega
            · rw [ite_eq_right hai, ite_eq_right hai]
          let e : ∀ a : Q,
              (Fin (if a = i then d' i + 1 else d' a) → k) ≃ₗ[k] (Fin (d a) → k) := fun a ↦
            LinearEquiv.funCongrLeft k k (Equiv.cast (congrArg Fin (hdeq a).symm))
          exact ⟨TauCeti.RepSpace.transport e x_aug,
            TauCeti.RepSpace.isPosBurnsideSurjective_transport e hx_aug⟩
        · let Q' := ContractedQuiver u v
          let d' : Q' → ℕ := fun c ↦ d c.val
          have hsum_lt : (∑ c : Q', d' c) < N := hN ▸ ContractedQuiver.sum_dim_lt (hd_pos v)
          have hd'_pos : ∀ c : Q', 0 < d' c := fun c ↦ hd_pos c.val
          have hsc' : IsStronglyConnected Q' :=
            ContractedQuiver.isStronglyConnected huv hout_u hin_v hsc
          have hnc' : ¬ IsOrientedCycleOn Q' Set.univ :=
            ContractedQuiver.not_isOrientedCycleOn huv hcard hc1 hout_u hin_v hsc hnc
          have heul'_in : ∀ c : Q', d' c ≤ ∑ y : Q', Fintype.card (y ⟶ c) * d' y := fun c ↦
            (ContractedQuiver.euler_le_zero huv hduv hout_u hin_v heul_in heul_out c).1
          have heul'_out : ∀ c : Q', d' c ≤ ∑ y : Q', Fintype.card (c ⟶ y) * d' y := fun c ↦
            (ContractedQuiver.euler_le_zero huv hduv hout_u hin_v heul_in heul_out c).2
          obtain ⟨x', hx'⟩ :=
            ih (∑ c : Q', d' c) hsum_lt Q' d' rfl hd'_pos hsc' hnc' heul'_in heul'_out
          exact exists_posBurnside_arrowContraction k huv d hduv hc1 hout_u hin_v x' hx'
      -- Step 2: When `|Q| = 1` and `d v₀ ≥ 2`, non-cyclicity forces at least two loops.
      · obtain ⟨v₀, hv₀2⟩ := hM
        have instSub : Subsingleton Q :=
          Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hout_v₀ := heul_out v₀
        have hsum_v₀ : (∑ y : Q, Fintype.card (v₀ ⟶ y) * d y) =
            Fintype.card (v₀ ⟶ v₀) * d v₀ :=
          Fintype.sum_eq_single v₀ fun y hy ↦ absurd (Subsingleton.elim y v₀) hy
        rw [hsum_v₀] at hout_v₀
        have hc_ge1 : 1 ≤ Fintype.card (v₀ ⟶ v₀) := by
          by_contra h0
          have hc0 : Fintype.card (v₀ ⟶ v₀) = 0 := by omega
          rw [hc0, zero_mul] at hout_v₀
          omega
        have huniv : (Set.univ : Set Q) = {v₀} := by
          ext a; simp [Subsingleton.elim a v₀]
        have hne1 : Fintype.card (v₀ ⟶ v₀) ≠ 1 := by
          intro h1
          apply hnc
          rw [huniv, isOrientedCycleOn_singleton_iff]
          exact h1
        have hloop : 2 ≤ Fintype.card (v₀ ⟶ v₀) := by omega
        obtain ⟨x₀, hx₀⟩ := exists_posBurnside_of_subsingleton k v₀ (d v₀) hv₀2 hloop
        let e : ∀ a : Q, (Fin (d v₀) → k) ≃ₗ[k] (Fin (d a) → k) := fun a ↦
          LinearEquiv.funCongrLeft k k
            (Equiv.cast (congrArg (fun q ↦ Fin (d q)) (Subsingleton.elim a v₀)))
        exact ⟨TauCeti.RepSpace.transport e x₀,
          TauCeti.RepSpace.isPosBurnsideSurjective_transport e hx₀⟩
    -- Step 3: Base case where `d a = 1` at every vertex.
    · push Not at hM
      have hd1 : ∀ a : Q, d a = 1 := fun a ↦ by
        have hlt := hM a
        have hpos := hd_pos a
        omega
      have hout : ∀ a : Q, 1 ≤ ∑ b : Q, Fintype.card (a ⟶ b) := fun a ↦ by
        have h := heul_out a
        simp_rw [hd1, mul_one] at h
        exact h
      obtain ⟨x₁, hx₁⟩ := exists_posBurnside_of_dim_eq_one k hsc hout
      let e : ∀ a : Q, (Fin 1 → k) ≃ₗ[k] (Fin (d a) → k) := fun a ↦
        LinearEquiv.funCongrLeft k k (Equiv.cast (congrArg Fin (hd1 a)))
      exact ⟨TauCeti.RepSpace.transport e x₁,
        TauCeti.RepSpace.isPosBurnsideSurjective_transport e hx₁⟩

/-- Over any infinite field `k`, if `Q` is a finite strongly connected quiver that is not an
oriented cycle and `d : Q → ℕ` is everywhere positive and satisfies both Euler inequalities at
every vertex, then `Q` admits a positively Burnside-surjective representation of dimension vector
`d`. -/
theorem exists_posBurnside_of_stronglyConnected_not_isOrientedCycleOn
    (k : Type u) [Field k] [Infinite k] {Q : Type v} [Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] {d : Q → ℕ}
    (hd_pos : ∀ a : Q, 0 < d a) (hsc : IsStronglyConnected Q)
    (hnc : ¬ IsOrientedCycleOn Q Set.univ)
    (heul_in : ∀ a : Q, d a ≤ ∑ x : Q, Fintype.card (x ⟶ a) * d x)
    (heul_out : ∀ a : Q, d a ≤ ∑ y : Q, Fintype.card (a ⟶ y) * d y) :
    ∃ x : TauCeti.dimensionRepSpace k Q d, x.IsPosBurnsideSurjective :=
  exists_posBurnside_stronglyConnected_aux k (∑ a : Q, d a) Q d rfl hd_pos hsc hnc
    heul_in heul_out

private lemma isStronglyConnected_fullSubquiver {Q : Type v} [Quiver.{w} Q] {S : Set Q}
    (hsc : IsStronglyConnectedOn Q S) : IsStronglyConnected (FullSubquiver S) :=
  (isStronglyConnectedOn_iff_isStronglyConnected Q S).mp hsc

private lemma sum_fullSubquiver_eq_sum_filter {Q : Type v} [Fintype Q] (S : Set Q)
    [DecidablePred (· ∈ S)] [Fintype (FullSubquiver S)] (f : Q → ℕ) :
    (∑ w : FullSubquiver S, f w.val) = ∑ j ∈ Finset.univ.filter (· ∈ S), f j := by
  calc
    ∑ w : FullSubquiver S, f w.val
        = ∑ z : {z : Q // z ∈ S}, f z.val :=
          Fintype.sum_equiv (fullSubquiverEquivSubtype S) _ _ fun _ ↦ by
            rw [fullSubquiverEquivSubtype_apply]
    _ = ∑ j ∈ Finset.univ.filter (· ∈ S), f j :=
          (Finset.sum_subtype (Finset.univ.filter (· ∈ S)) (fun _ ↦ by simp) f).symm

private lemma sum_fullSubquiver_eq_sum_of_dim_eq_zero {Q : Type v} [Fintype Q]
    {d : Q → ℕ} [Fintype (FullSubquiver (dimSupport d))]
    (f : Q → ℕ) (hf : ∀ x : Q, d x = 0 → f x = 0) :
    (∑ w : FullSubquiver (dimSupport d), f w.val) = ∑ x : Q, f x := by
  classical
  rw [sum_fullSubquiver_eq_sum_filter,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ dimSupport d)]
  have hzero : (∑ x ∈ Finset.univ.filter (fun z ↦ z ∉ dimSupport d), f x) = 0 :=
    Finset.sum_eq_zero fun x hx ↦
      hf x (Nat.eq_zero_of_not_pos fun hp ↦ (Finset.mem_filter.mp hx).2 (mem_dimSupport_iff.mpr hp))
  rw [hzero, add_zero]

private lemma sum_card_hom_fullSubquiver_out {Q : Type v} [Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (S : Set Q) [DecidablePred (· ∈ S)]
    [Fintype (FullSubquiver S)] (x : FullSubquiver S) :
    (∑ w : FullSubquiver S, Fintype.card (x ⟶ w)) =
      ∑ j ∈ Finset.univ.filter (· ∈ S), Fintype.card (x.val ⟶ j) := by
  have hcard : ∀ w : FullSubquiver S, Fintype.card (x ⟶ w) = Fintype.card (x.val ⟶ w.val) :=
    fun _ ↦ Fintype.card_congr (Equiv.refl _)
  simp_rw [hcard]
  exact sum_fullSubquiver_eq_sum_filter S fun j ↦ Fintype.card (x.val ⟶ j)

private lemma sum_card_hom_fullSubquiver_in {Q : Type v} [Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (S : Set Q) [DecidablePred (· ∈ S)]
    [Fintype (FullSubquiver S)] (x : FullSubquiver S) :
    (∑ w : FullSubquiver S, Fintype.card (w ⟶ x)) =
      ∑ j ∈ Finset.univ.filter (· ∈ S), Fintype.card (j ⟶ x.val) := by
  have hcard : ∀ w : FullSubquiver S, Fintype.card (w ⟶ x) = Fintype.card (w.val ⟶ x.val) :=
    fun _ ↦ Fintype.card_congr (Equiv.refl _)
  simp_rw [hcard]
  exact sum_fullSubquiver_eq_sum_filter S fun j ↦ Fintype.card (j ⟶ x.val)

private lemma isOrientedCycleOn_univ_fullSubquiver_iff {Q : Type v} [Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] {S : Set Q} [Fintype (FullSubquiver S)] :
    IsOrientedCycleOn (FullSubquiver S) Set.univ ↔ IsOrientedCycleOn Q S := by
  classical
  rw [isOrientedCycleOn_univ_iff, isOrientedCycleOn_iff]
  constructor
  · rintro ⟨⟨⟨v₀, hv₀⟩⟩, hsc', hdeg'⟩
    refine ⟨⟨v₀, hv₀⟩, (isStronglyConnectedOn_iff_isStronglyConnected Q S).mpr hsc', fun i hi ↦ ?_⟩
    rw [← sum_card_hom_fullSubquiver_out S ⟨i, hi⟩, ← sum_card_hom_fullSubquiver_in S ⟨i, hi⟩]
    exact hdeg' ⟨i, hi⟩
  · rintro ⟨⟨v₀, hv₀⟩, hsc, hdeg⟩
    refine ⟨⟨⟨v₀, hv₀⟩⟩, (isStronglyConnectedOn_iff_isStronglyConnected Q S).mp hsc, fun x ↦ ?_⟩
    rw [sum_card_hom_fullSubquiver_out S x, sum_card_hom_fullSubquiver_in S x]
    exact hdeg x.val x.property

/-- Over any infinite field `k`, every `Quiver.IsSimpleDimVector Q d` outside Case (1) admits a
positively Burnside-surjective representation in `TauCeti.dimensionRepSpace k Q d`. -/
theorem exists_posBurnside_of_isSimpleDimVector_nonSingle (k : Type u) [Field k] [Infinite k]
    {Q : Type v} [Quiver.{w} Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {d : Q → ℕ} (hd : IsSimpleDimVector Q d)
    (hnotsingle : ¬ ∃ i : Q, d = Pi.single i 1 ∧ IsEmpty (i ⟶ i)) :
    ∃ x : TauCeti.dimensionRepSpace k Q d, x.IsPosBurnsideSurjective := by
  classical
  rw [isSimpleDimVector_iff] at hd
  rcases hd with h1 | ⟨hcyc, hd1⟩ | ⟨_, hsc, hnc, heul⟩
  · exact absurd h1 hnotsingle
  -- Step 1: Oriented-cycle support with `d = 1` on the support; build on `FullSubquiver` and
  -- extend.
  · let S := dimSupport d
    let Q' := FullSubquiver S
    let instFinQ' : Fintype Q' :=
      Fintype.ofEquiv {z : Q // z ∈ S} (fullSubquiverEquivSubtype S).symm
    have hcyc' := (isOrientedCycleOn_iff S).mp hcyc
    have hsc' : IsStronglyConnected Q' := isStronglyConnected_fullSubquiver hcyc'.2.1
    have hout' : ∀ v : Q', 1 ≤ ∑ w : Q', Fintype.card (v ⟶ w) := fun v ↦ by
      rw [sum_card_hom_fullSubquiver_out S v, (hcyc'.2.2 v.val v.property).1]
    obtain ⟨x₁, hx₁⟩ := exists_posBurnside_of_dim_eq_one k hsc' hout'
    let e : ∀ v : Q', (Fin 1 → k) ≃ₗ[k] (Fin (d v.val) → k) := fun v ↦
      LinearEquiv.funCongrLeft k k (Equiv.cast (congrArg Fin (hd1 v.val v.property)))
    let x' := TauCeti.RepSpace.transport e x₁
    have hx' : x'.IsPosBurnsideSurjective :=
      TauCeti.RepSpace.isPosBurnsideSurjective_transport e hx₁
    have hzero : ∀ a : Q, a ∉ S → Subsingleton (Fin (d a) → k) := fun a ha ↦ by
      have ha0 : d a = 0 := Nat.eq_zero_of_not_pos fun hp ↦ ha (mem_dimSupport_iff.mpr hp)
      rw [ha0]; infer_instance
    exact ⟨TauCeti.RepSpace.extendByZeroFullSubquiver S x',
      TauCeti.RepSpace.isPosBurnsideSurjective_extendByZeroFullSubquiver S hx' hzero⟩
  -- Step 2: Non-cyclic strongly connected support; restrict Euler inequalities and extend by zero.
  · let S := dimSupport d
    let Q' := FullSubquiver S
    let instFinQ' : Fintype Q' :=
      Fintype.ofEquiv {z : Q // z ∈ S} (fullSubquiverEquivSubtype S).symm
    let d' : Q' → ℕ := fun v ↦ d v.val
    have hd'_pos : ∀ v : Q', 0 < d' v := fun v ↦ (mem_dimSupport_iff (d := d)).mp v.property
    have hsc' : IsStronglyConnected Q' := isStronglyConnected_fullSubquiver hsc
    have hnc' : ¬ IsOrientedCycleOn Q' Set.univ := fun h ↦
      hnc (isOrientedCycleOn_univ_fullSubquiver_iff.mp h)
    have heul'_in : ∀ v : Q', d' v ≤ ∑ u : Q', Fintype.card (u ⟶ v) * d' u := fun v ↦ by
      have h := (eulerForm_single_right_le_zero_iff d v.val).mp (heul v.val).1
      have hcard : ∀ u : Q', Fintype.card (u ⟶ v) * d' u =
          Fintype.card (u.val ⟶ v.val) * d u.val :=
        fun u ↦ congrArg (· * _) (Fintype.card_congr (Equiv.refl _))
      simp_rw [hcard]
      rwa [sum_fullSubquiver_eq_sum_of_dim_eq_zero (fun x ↦ Fintype.card (x ⟶ v.val) * d x)
        (fun _ hx0 ↦ by rw [hx0, mul_zero])]
    have heul'_out : ∀ v : Q', d' v ≤ ∑ w : Q', Fintype.card (v ⟶ w) * d' w := fun v ↦ by
      have h := (eulerForm_single_left_le_zero_iff d v.val).mp (heul v.val).2
      have hcard : ∀ w : Q', Fintype.card (v ⟶ w) * d' w =
          Fintype.card (v.val ⟶ w.val) * d w.val :=
        fun w ↦ congrArg (· * _) (Fintype.card_congr (Equiv.refl _))
      simp_rw [hcard]
      rwa [sum_fullSubquiver_eq_sum_of_dim_eq_zero (fun y ↦ Fintype.card (v.val ⟶ y) * d y)
        (fun _ hy0 ↦ by rw [hy0, mul_zero])]
    obtain ⟨x', hx'⟩ :=
      exists_posBurnside_of_stronglyConnected_not_isOrientedCycleOn k hd'_pos hsc' hnc'
        heul'_in heul'_out
    have hzero : ∀ a : Q, a ∉ S → Subsingleton (Fin (d a) → k) := fun a ha ↦ by
      have ha0 : d a = 0 := Nat.eq_zero_of_not_pos fun hp ↦ ha (mem_dimSupport_iff.mpr hp)
      rw [ha0]; infer_instance
    exact ⟨TauCeti.RepSpace.extendByZeroFullSubquiver S x',
      TauCeti.RepSpace.isPosBurnsideSurjective_extendByZeroFullSubquiver S hx' hzero⟩

private lemma exists_nontrivial_of_isSimpleDimVector {k : Type u} [Field k] {Q : Type v}
    [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] {d : Q → ℕ}
    (hd : IsSimpleDimVector Q d) : ∃ a : Q, Nontrivial (Fin (d a) → k) := by
  classical
  have hd_ne : d ≠ 0 := by
    rw [isSimpleDimVector_iff] at hd
    rcases hd with ⟨i, hi, _⟩ | ⟨hcyc, _⟩ | ⟨hne, _⟩
    · intro h0
      exact absurd (by simpa [Pi.single_eq_same] using congrFun (h0.symm.trans hi) i)
        Nat.zero_ne_one
    · exact dimSupport_nonempty_iff.mp ((isOrientedCycleOn_iff (dimSupport d)).mp hcyc).1
    · exact dimSupport_nonempty_iff.mp hne
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hd_ne
  have ha_pos : 0 < d a := Nat.pos_of_ne_zero ha
  have instNonemptyFin : Nonempty (Fin (d a)) := ⟨⟨0, ha_pos⟩⟩
  exact ⟨a, inferInstance⟩

private lemma simple_zero_of_single {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    {V : Q → Type t} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]
    (i : Q) (hfin : Module.finrank k (V i) = 1) (hfd_i : FiniteDimensional k (V i))
    (hsub : ∀ a, a ≠ i → Subsingleton (V a)) :
    Simple ((0 : TauCeti.RepSpace k Q V).toQuiverRep) := by
  classical
  let x : TauCeti.RepSpace k Q V := 0
  have hne : ¬ Limits.IsZero x.toQuiverRep := fun h0 ↦ by
    have instSub : Subsingleton (V i) :=
      ModuleCat.isZero_iff_subsingleton.mp (h0.obj ((Paths.of Q).obj i))
    have hfr : Module.finrank k (V i) = 0 := Module.finrank_zero_of_subsingleton
    omega
  refine TauCeti.QuiverRep.simple_of_forall_subrep_eq_bot_or_eq_top hne fun N ↦ ?_
  have instFd : FiniteDimensional k (x.toQuiverRep.obj ((Paths.of Q).obj i)) := hfd_i
  have hle : Module.finrank k (N.toSubmodule ((Paths.of Q).obj i)) ≤ 1 := by
    rw [← hfin]
    exact Submodule.finrank_le _
  by_cases hi0 : Module.finrank k (N.toSubmodule ((Paths.of Q).obj i)) = 0
  · left
    refine TauCeti.QuiverSubrep.ext fun a ↦ ?_
    change Q at a
    by_cases hai : a = i
    · subst hai
      exact (Submodule.finrank_eq_zero (S := N.toSubmodule ((Paths.of Q).obj a))).mp hi0
    · have instSub : Subsingleton (x.toQuiverRep.obj a) := hsub a hai
      exact Subsingleton.elim _ _
  · right
    have hi1 : Module.finrank k (N.toSubmodule ((Paths.of Q).obj i)) = 1 := by omega
    refine TauCeti.QuiverSubrep.ext fun a ↦ ?_
    change Q at a
    by_cases hai : a = i
    · subst hai
      exact Submodule.eq_top_of_finrank_eq (S := N.toSubmodule ((Paths.of Q).obj a))
        (hi1.trans hfin.symm)
    · have instSub : Subsingleton (x.toQuiverRep.obj a) := hsub a hai
      exact Subsingleton.elim _ _

/-- Over any infinite field `k`, every simple dimension vector `Quiver.IsSimpleDimVector Q d` is
realized by a simple representation in `TauCeti.dimensionRepSpace k Q d`. -/
theorem exists_simpleRep_of_isSimpleDimVector (k : Type u) [Field k] [Infinite k]
    {Q : Type v} [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {d : Q → ℕ} (hd : IsSimpleDimVector Q d) :
    ∃ x : TauCeti.dimensionRepSpace k Q d, Simple x.toQuiverRep := by
  classical
  by_cases hsingle : ∃ i : Q, d = Pi.single i 1 ∧ IsEmpty (i ⟶ i)
  · obtain ⟨i, hi, _⟩ := hsingle
    have hdi1 : d i = 1 := by simpa [Pi.single_eq_same] using congrFun hi i
    have hfin : Module.finrank k (Fin (d i) → k) = 1 := by rw [Module.finrank_fin_fun, hdi1]
    have hsub : ∀ a, a ≠ i → Subsingleton (Fin (d a) → k) := fun a hai ↦ by
      have ha0 : d a = 0 := by simpa [Pi.single_eq_of_ne hai] using congrFun hi a
      rw [ha0]; infer_instance
    exact ⟨0, simple_zero_of_single i hfin inferInstance hsub⟩
  · obtain ⟨x, hx⟩ := exists_posBurnside_of_isSimpleDimVector_nonSingle k hd hsingle
    exact ⟨x, hx.simple (exists_nontrivial_of_isSimpleDimVector (k := k) hd)⟩

end Sufficiency

/-! ### 3. Full Le Bruyn--Procesi Theorem 1 over Algebraically Closed Fields -/

section FullTheorem

/-- **Le Bruyn--Procesi Theorem 1 (Representation-Space Form)**: over any algebraically closed
field `k`, a dimension vector `d : Q → ℕ` on a finite quiver `Q` satisfies
`Quiver.IsSimpleDimVector Q d` if and only if `TauCeti.dimensionRepSpace k Q d` contains a
simple representation. -/
theorem isSimpleDimVector_iff_exists_simpleRep (k : Type u) [Field k] [IsAlgClosed k]
    {Q : Type v} [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    IsSimpleDimVector Q d ↔ ∃ x : TauCeti.dimensionRepSpace k Q d, Simple x.toQuiverRep := by
  refine ⟨fun hd ↦ exists_simpleRep_of_isSimpleDimVector k hd, fun ⟨x, _⟩ ↦ ?_⟩
  simpa using TauCeti.RepSpace.isSimpleDimVector_of_simple x

/-- **Le Bruyn--Procesi Theorem 1 (Categorical `TauCeti.QuiverRep` Form)**: over any algebraically
closed field `k`, a dimension vector `d : Q → ℕ` on a finite quiver `Q` satisfies
`Quiver.IsSimpleDimVector Q d` if and only if there exists a finite-dimensional simple
representation `M : TauCeti.QuiverRep.{u, v, w, max u t} k Q` with `dimVector M = d`. -/
theorem isSimpleDimVector_iff_exists_simple_quiverRep (k : Type u) [Field k] [IsAlgClosed k]
    {Q : Type v} [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    IsSimpleDimVector Q d ↔
      ∃ M : TauCeti.QuiverRep.{u, v, w, max u t} k Q,
        TauCeti.IsFinDim k Q M ∧ TauCeti.dimVector M = d ∧ Simple M := by
  classical
  refine ⟨fun hd ↦ ?_, fun ⟨M, hfd, hdim, _⟩ ↦ ?_⟩
  · let V : Q → Type (max u t) := fun a ↦ ULift.{t} (Fin (d a) → k)
    let e : ∀ a : Q, (Fin (d a) → k) ≃ₗ[k] V a := fun _ ↦ (ULift.moduleEquiv).symm
    have hfd_rep : ∀ y : TauCeti.RepSpace k Q V, TauCeti.IsFinDim k Q y.toQuiverRep :=
      fun _ ↦ TauCeti.isFinDim_iff.mpr fun a ↦ by
        change Q at a; change FiniteDimensional k (ULift.{t} (Fin (d a) → k))
        exact (ULift.moduleEquiv (R := k) (M := Fin (d a) → k)).symm.finiteDimensional
    have hdim_rep : ∀ y : TauCeti.RepSpace k Q V, TauCeti.dimVector y.toQuiverRep = d :=
      fun y ↦ by
        funext a
        rw [TauCeti.RepSpace.dimVector_toQuiverRep]
        change Module.finrank k (ULift.{t} (Fin (d a) → k)) = d a
        rw [(ULift.moduleEquiv (R := k) (M := Fin (d a) → k)).finrank_eq, Module.finrank_fin_fun]
    by_cases hsingle : ∃ i : Q, d = Pi.single i 1 ∧ IsEmpty (i ⟶ i)
    -- Step 1: Single loopless vertex `d = Pi.single i 1`; realize by the zero representation.
    · obtain ⟨i, hi, _⟩ := hsingle
      let y : TauCeti.RepSpace k Q V := 0
      have hdi1 : d i = 1 := by simpa [Pi.single_eq_same] using congrFun hi i
      have hfin : Module.finrank k (V i) = 1 := by
        change Module.finrank k (ULift.{t} (Fin (d i) → k)) = 1
        rw [(ULift.moduleEquiv (R := k) (M := Fin (d i) → k)).finrank_eq,
          Module.finrank_fin_fun, hdi1]
      have hfd_i : FiniteDimensional k (V i) :=
        (ULift.moduleEquiv (R := k) (M := Fin (d i) → k)).symm.finiteDimensional
      have hsub : ∀ a, a ≠ i → Subsingleton (V a) := fun a hai ↦ by
        have ha0 : d a = 0 := by simpa [Pi.single_eq_of_ne hai] using congrFun hi a
        have instSub0 : Subsingleton (Fin (d a) → k) := by rw [ha0]; infer_instance
        exact (ULift.moduleEquiv (R := k) (M := Fin (d a) → k)).symm.symm.injective.subsingleton
      exact ⟨y.toQuiverRep, hfd_rep y, hdim_rep y, simple_zero_of_single i hfin hfd_i hsub⟩
    -- Step 2: General case; transport a positively Burnside-surjective representation via `ULift`.
    · obtain ⟨x₀, hx₀⟩ := exists_posBurnside_of_isSimpleDimVector_nonSingle k hd hsingle
      let y₀ : TauCeti.RepSpace k Q V := TauCeti.RepSpace.transport e x₀
      have hy₀ : y₀.IsPosBurnsideSurjective :=
        TauCeti.RepSpace.isPosBurnsideSurjective_transport e hx₀
      obtain ⟨a, _⟩ := exists_nontrivial_of_isSimpleDimVector (k := k) hd
      have haV : Nontrivial (V a) :=
        (ULift.moduleEquiv (R := k) (M := Fin (d a) → k)).symm.injective.nontrivial
      exact ⟨y₀.toQuiverRep, hfd_rep y₀, hdim_rep y₀, hy₀.simple ⟨a, haV⟩⟩
  · exact hdim ▸ TauCeti.QuiverRep.isSimpleDimVector_dimVector_of_simple M hfd

end FullTheorem

/-! ### 4. Non-Vacuity and Edge-Case Witnesses -/

section Witnesses

/-- On the one-vertex two-loop quiver (`PUnit` with `Fin 2` arrows), every integer `m ≥ 1`
yields a simple dimension vector (and a non-cyclic Case (3) instance for `m ≥ 2`). -/
theorem twoLoop_isSimpleDimVector {m : ℕ} (hm : 1 ≤ m) :
    let _ : Quiver.{0} PUnit := ⟨fun _ _ ↦ Fin 2⟩
    let _ : ∀ a b : PUnit, Fintype (a ⟶ b) := fun _ _ ↦ inferInstanceAs (Fintype (Fin 2))
    IsSimpleDimVector PUnit (fun _ ↦ m) ∧
      ¬ IsOrientedCycleOn PUnit (dimSupport (fun _ : PUnit ↦ m)) := by
  let _ : Quiver.{0} PUnit := ⟨fun _ _ ↦ Fin 2⟩
  let _ : ∀ a b : PUnit, Fintype (a ⟶ b) := fun _ _ ↦ inferInstanceAs (Fintype (Fin 2))
  suffices IsSimpleDimVector PUnit (fun _ ↦ m) ∧
      ¬ IsOrientedCycleOn PUnit (dimSupport (fun _ : PUnit ↦ m)) from this
  have hsupp : dimSupport (fun _ : PUnit ↦ m) = Set.univ := by
    ext x; simp only [mem_dimSupport_iff, Set.mem_univ, iff_true]; omega
  have hnc : ¬ IsOrientedCycleOn PUnit (dimSupport (fun _ : PUnit ↦ m)) := by
    rw [hsupp, isOrientedCycleOn_univ_iff]
    rintro ⟨_, _, hdeg⟩
    have h1 := (hdeg .unit).1
    change (Fintype.card (Fin 2) : ℕ) = 1 at h1
    simp at h1
  refine ⟨?_, hnc⟩
  rw [isSimpleDimVector_iff]
  refine Or.inr (Or.inr ⟨⟨.unit, by simp only [mem_dimSupport_iff]; omega⟩, ?_, hnc, fun i ↦ ?_⟩)
  · rw [isStronglyConnectedOn_def]
    intro _ _ _ _
    exact ⟨Path.nil⟩
  · rw [eulerForm_single_right_le_zero_iff, eulerForm_single_left_le_zero_iff]
    constructor <;> (change m ≤ Fintype.card (Fin 2) * m; simp; omega)

/-- On the one-loop quiver `TauCeti.Quiver.OneLoop`, a dimension vector `d` is a simple dimension
vector if and only if `d .vertex = 1`. -/
theorem oneLoop_isSimpleDimVector_iff (d : TauCeti.Quiver.OneLoop → ℕ) :
    let _ : ∀ a b : TauCeti.Quiver.OneLoop, Fintype (a ⟶ b) :=
      fun _ _ ↦ inferInstanceAs (Fintype PUnit)
    IsSimpleDimVector TauCeti.Quiver.OneLoop d ↔ d .vertex = 1 := by
  let _ : ∀ a b : TauCeti.Quiver.OneLoop, Fintype (a ⟶ b) :=
    fun _ _ ↦ inferInstanceAs (Fintype PUnit)
  suffices IsSimpleDimVector TauCeti.Quiver.OneLoop d ↔ d .vertex = 1 from this
  classical
  rw [isSimpleDimVector_iff]
  constructor
  · rintro (⟨i, _, hloop⟩ | ⟨hcyc, hd1⟩ | ⟨⟨i, hi⟩, _, hnc, _⟩)
    · cases i; exact hloop.elim TauCeti.Quiver.OneLoop.loop
    · exact hd1 .vertex (mem_dimSupport_iff.mpr (by
        by_contra h0
        have hsupp0 : dimSupport d = ∅ := by
          ext v; cases v; simpa [mem_dimSupport_iff] using h0
        have hne := ((isOrientedCycleOn_iff (dimSupport d)).mp hcyc).1
        rw [hsupp0] at hne
        exact hne.ne_empty rfl))
    · exfalso
      apply hnc
      have hsupp : dimSupport d = {.vertex} := by
        ext v; cases v; simp [show d .vertex > 0 from by cases i; exact mem_dimSupport_iff.mp hi]
      rw [hsupp, isOrientedCycleOn_singleton_iff]
      change Fintype.card PUnit = 1
      simp
  · intro hd1
    have hsupp : dimSupport d = {.vertex} := by
      ext v; cases v; simp [hd1]
    refine Or.inr (Or.inl ⟨?_, fun v hv ↦ by cases v; exact hd1⟩)
    rw [hsupp, isOrientedCycleOn_singleton_iff]
    change Fintype.card PUnit = 1
    simp

end Witnesses

end Quiver

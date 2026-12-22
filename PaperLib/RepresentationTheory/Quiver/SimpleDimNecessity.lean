module

public import PaperLib.RepresentationTheory.Quiver.RepresentationSpace
public import PaperLib.RepresentationTheory.Quiver.StrongConnectivity
public import Mathlib.CategoryTheory.Simple
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.Subrepresentation

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Linarith

/-!
# Necessity of Le Bruyn--Procesi Conditions for Simple Quiver Representations

This module proves the forward direction of **Le Bruyn--Procesi's Theorem 1** (Le Bruyn and
Procesi, *Semisimple representations of quivers*, Trans. Amer. Math. Soc. **317** (1990),
no. 2, 585--598, Theorem 1): every finite-dimensional simple quiver representation over an
algebraically closed field `k` has a dimension vector satisfying `Quiver.IsSimpleDimVector Q d`.

## Main declarations

* `TauCeti.QuiverRep.dimSupport_dimVector_nonempty_of_simple`: the dimension support of any
  finite-dimensional simple quiver representation over any field `k` is nonempty.
* `TauCeti.QuiverRep.isStronglyConnectedOn_dimSupport_of_simple`: the dimension support of any
  finite-dimensional simple quiver representation over any field `k` is strongly connected.
* `TauCeti.QuiverRep.euler_le_zero_of_simple`: over any field `k`, a finite-dimensional simple
  representation not supported at a single loopless vertex of dimension `1` satisfies both Euler
  inequalities `d i ≤ ∑ x, |x ⟶ i| * d x` and `d i ≤ ∑ y, |i ⟶ y| * d y`.
* `TauCeti.QuiverRep.eq_one_of_simple_of_isOrientedCycleOn`: over an algebraically closed field `k`,
  any finite-dimensional simple representation whose support is an oriented cycle has dimension `1`
  at every vertex in its support.
* `TauCeti.QuiverRep.isSimpleDimVector_dimVector_of_simple`: forward direction of Le Bruyn--Procesi
  Theorem 1 for arbitrary `TauCeti.QuiverRep k Q` over an algebraically closed field `k`.
* `TauCeti.RepSpace.isSimpleDimVector_of_simple`: specialization to `TauCeti.RepSpace`.

## Source correspondence

* L. Le Bruyn and C. Procesi, *Semisimple representations of quivers*, Trans. Amer. Math. Soc.
  **317** (1990), no. 2, 585--598, Theorem 1 (necessity direction).

## References

* Lydia Gösmann, *A nilpotent version of the first Kac conjecture*, arXiv:2610.37207 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators
open CategoryTheory

namespace TauCeti.QuiverRep

section ForwardDirection

universe u v w t

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

private lemma subsingleton_of_dimVector_eq_zero (M : QuiverRep.{u, v, w, t} k Q)
    (hfd : IsFinDim k Q M) {a : Q} (ha0 : dimVector M a = 0) :
    Subsingleton (M.obj a) := by
  have _ : FiniteDimensional k (M.obj a) := isFinDim_iff.mp hfd a
  refine not_nontrivial_iff_subsingleton.mp fun _ ↦ ?_
  have hpos : 0 < Module.finrank k (M.obj a) := Module.finrank_pos
  have hdim : dimVector M a = Module.finrank k (M.obj ((Paths.of Q).obj a)) :=
    dimVector_apply M a
  change dimVector M a = Module.finrank k (M.obj a) at hdim
  omega

private lemma subsingleton_of_bot_eq_top {V : Type*} [AddCommGroup V] [Module k V]
    (h : (⊥ : Submodule k V) = ⊤) : Subsingleton V :=
  ⟨fun x y ↦ by
    have hx : x ∈ (⊥ : Submodule k V) := h ▸ Submodule.mem_top
    have hy : y ∈ (⊥ : Submodule k V) := h ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hx hy
    exact hx.trans hy.symm⟩

/-- Any finite-dimensional simple representation `M` over any field `k` has nonempty
dimension support. -/
theorem dimSupport_dimVector_nonempty_of_simple (M : QuiverRep.{u, v, w, t} k Q)
    (hfd : IsFinDim k Q M) [Simple M] :
    (_root_.Quiver.dimSupport (dimVector M)).Nonempty := by
  by_contra hno
  rw [Set.not_nonempty_iff_eq_empty] at hno
  apply Simple.not_isZero M
  refine (Limits.IsZero.iff_id_eq_zero M).mpr (NatTrans.ext (funext fun a ↦ ?_))
  change Q at a
  have ha0 : dimVector M a = 0 := by
    by_contra hpos
    have ha : a ∈ _root_.Quiver.dimSupport (dimVector M) :=
      _root_.Quiver.mem_dimSupport_iff.mpr (Nat.pos_of_ne_zero hpos)
    rw [hno] at ha
    exact ha
  have hsub := subsingleton_of_dimVector_eq_zero M hfd ha0
  exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ @Subsingleton.elim _ hsub _ 0)

/-- The dimension support of any finite-dimensional simple representation `M` over any field `k`
is strongly connected in `Q`. -/
theorem isStronglyConnectedOn_dimSupport_of_simple (M : QuiverRep.{u, v, w, t} k Q)
    (hfd : IsFinDim k Q M) [Simple M] :
    _root_.Quiver.IsStronglyConnectedOn Q (_root_.Quiver.dimSupport (dimVector M)) := by
  rw [_root_.Quiver.isStronglyConnectedOn_iff_exists_path]
  intro i hi j hj
  let d := dimVector M
  let genSet (b : Q) : Set (M.obj b) :=
    {y | ∃ (p : _root_.Quiver.Path i b) (z : M.obj i),
      (∀ u ∈ p.vertices, 0 < d u) ∧ (M.map p).hom z = y}
  let N : QuiverSubrep M :=
    { toSubmodule b := Submodule.span k (genSet b)
      map_mem {a b} p {x} hx := by
        induction p generalizing x with
        | nil =>
          change M.map (_root_.Quiver.Path.nil : _root_.Quiver.Path a a) x ∈
            Submodule.span k (genSet a)
          rw [map_nil_apply]
          exact hx
        | @cons c b q e ih =>
          have hq : M.map q x ∈ Submodule.span k (genSet c) := ih hx
          have hcomp_eq : M.map (q.cons e) x = M.map e.toPath (M.map q x) := by
            have hcomp := M.map_comp q e.toPath
            change (M.map (q ≫ e.toPath)) x = (M.map e.toPath) ((M.map q) x)
            rw [hcomp]
            rfl
          rw [hcomp_eq]
          refine Submodule.span_induction
            (p := fun w _ ↦ M.map e.toPath w ∈ Submodule.span k (genSet b)) ?_ ?_ ?_ ?_ hq
          · rintro w ⟨r, z, hr, rfl⟩
            by_cases hdb : 0 < d b
            · refine Submodule.subset_span ⟨r.cons e, z, ?_, ?_⟩
              · intro u hu
                rw [_root_.Quiver.Path.mem_vertices_cons] at hu
                rcases hu with hu | rfl
                · exact hr u hu
                · exact hdb
              · have hcomp := M.map_comp r e.toPath
                change (M.map (r ≫ e.toPath)) z = (M.map e.toPath) ((M.map r) z)
                rw [hcomp]
                rfl
            · have hb0 : d b = 0 := Nat.eq_zero_of_not_pos hdb
              have hsub := subsingleton_of_dimVector_eq_zero M hfd hb0
              have h0 : M.map e.toPath (M.map r z) = 0 := @Subsingleton.elim _ hsub _ 0
              rw [h0]
              exact Submodule.zero_mem _
          · rw [map_zero]; exact Submodule.zero_mem _
          · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
          · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu }
  have hi_pos : 0 < d i := _root_.Quiver.mem_dimSupport_iff.mp hi
  have hj_pos : 0 < d j := _root_.Quiver.mem_dimSupport_iff.mp hj
  have hN_ne_bot : N ≠ ⊥ := by
    intro hbot
    have _ : FiniteDimensional k (M.obj i) := isFinDim_iff.mp hfd i
    have hdim_i : d i = Module.finrank k (M.obj i) := dimVector_apply M i
    have _ : Nontrivial (M.obj i) := Module.finrank_pos_iff.mp (hdim_i ▸ hi_pos)
    obtain ⟨v, hv0⟩ := exists_ne (0 : M.obj i)
    have hmem : v ∈ N.toSubmodule i := by
      refine Submodule.subset_span ⟨_root_.Quiver.Path.nil, v, ?_, ?_⟩
      · intro u hu
        rw [_root_.Quiver.Path.vertices_nil, List.mem_singleton] at hu
        exact hu ▸ hi_pos
      · exact map_nil_apply M i v
    rw [hbot, QuiverSubrep.toSubmodule_bot, Submodule.mem_bot] at hmem
    exact hv0 hmem
  have hN_top : N = ⊤ := (N.eq_bot_or_eq_top).resolve_left hN_ne_bot
  have _ : FiniteDimensional k (M.obj j) := isFinDim_iff.mp hfd j
  have hdim_j : d j = Module.finrank k (M.obj j) := dimVector_apply M j
  have _ : Nontrivial (M.obj j) := Module.finrank_pos_iff.mp (hdim_j ▸ hj_pos)
  obtain ⟨w, hw0⟩ := exists_ne (0 : M.obj j)
  have hwN : w ∈ Submodule.span k (genSet j) := by
    change w ∈ N.toSubmodule j
    rw [hN_top, QuiverSubrep.toSubmodule_top]
    trivial
  have hne_empty : (genSet j).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Submodule.span_empty, Submodule.mem_bot] at hwN
    exact hw0 hwN
  obtain ⟨_, p, _, hp, _⟩ := hne_empty
  exact ⟨p, fun u hu ↦ _root_.Quiver.mem_dimSupport_iff.mpr (hp u hu)⟩

private theorem dimVector_eq_single_of_zero_arrows [DecidableEq Q]
    (M : QuiverRep.{u, v, w, t} k Q) (hfd : IsFinDim k Q M) [Simple M] (i : Q)
    (hi : 0 < dimVector M i)
    (hother : ∀ b : Q, b ≠ i → dimVector M b = 0)
    (hself : ∀ e : i ⟶ i, M.map e.toPath = 0) :
    dimVector M = Pi.single i 1 := by
  have _ : FiniteDimensional k (M.obj i) := isFinDim_iff.mp hfd i
  have hdim_i : dimVector M i = Module.finrank k (M.obj i) := dimVector_apply M i
  have _ : Nontrivial (M.obj i) := Module.finrank_pos_iff.mp (hdim_i ▸ hi)
  obtain ⟨v, hv0⟩ := exists_ne (0 : M.obj i)
  have hall_zero : ∀ {a b : Q} (e : a ⟶ b), M.map e.toPath = 0 := fun {a b} e ↦ by
    by_cases hai : a = i
    · subst a
      by_cases hbi : b = i
      · subst b
        exact hself e
      · have hsub := subsingleton_of_dimVector_eq_zero M hfd (hother b hbi)
        exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ @Subsingleton.elim _ hsub _ 0)
    · have hsub := subsingleton_of_dimVector_eq_zero M hfd (hother a hai)
      exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
        have hx0 : x = 0 := @Subsingleton.elim _ hsub x 0
        rw [hx0, map_zero]
        rfl)
  have hpath_zero : ∀ {a b : Q} (p : _root_.Quiver.Path a b),
      0 < p.length → M.map p = 0 := fun {a b} p hp ↦ by
    cases p with
    | nil => simp at hp
    | cons q e =>
      have hcomp := M.map_comp q e.toPath
      change M.map (q ≫ e.toPath) = 0
      rw [hcomp, hall_zero e, Limits.comp_zero]
  have hv_span : ∀ p : _root_.Quiver.Path i i, M.map p v ∈ Submodule.span k ({v} : Set (M.obj i)) :=
    fun p ↦ by
      cases p with
      | nil =>
        rw [map_nil_apply]
        exact Submodule.subset_span rfl
      | cons q e =>
        rw [hpath_zero (q.cons e) (by simp)]
        exact Submodule.zero_mem _
  have hspan_self := QuiverSubrep.pathSpan_zero_self_of_forall_map_mem_span (M := M) v hv_span
  have hspan_top := QuiverSubrep.toSubmodule_pathSpan_zero_eq_top_of_simple (M := M) hv0 i
  have hspan_eq_top : Submodule.span k ({v} : Set (M.obj i)) = ⊤ := hspan_self.symm.trans hspan_top
  have hdim1 : dimVector M i = 1 := by
    have hfr := finrank_span_singleton (K := k) hv0
    rw [hspan_eq_top, finrank_top] at hfr
    exact hdim_i.trans hfr
  funext b
  by_cases hbi : b = i
  · subst b
    rw [Pi.single_eq_same]
    exact hdim1
  · rw [Pi.single_eq_of_ne hbi]
    exact hother b hbi

/-- Over any field `k`, if a finite-dimensional simple representation `M` does not have dimension
vector `Pi.single i 1` at a loopless vertex `i`, then `dimVector M` satisfies both Euler
inequalities at every vertex `i : Q`. -/
theorem euler_le_zero_of_simple [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (M : QuiverRep.{u, v, w, t} k Q) (hfd : IsFinDim k Q M) [Simple M]
    (hnotsingle : ¬ ∃ i : Q, dimVector M = Pi.single i 1 ∧ IsEmpty (i ⟶ i)) (i : Q) :
    dimVector M i ≤ (∑ x : Q, Fintype.card (x ⟶ i) * dimVector M x) ∧
    dimVector M i ≤ (∑ y : Q, Fintype.card (i ⟶ y) * dimVector M y) := by
  classical
  have _ : ∀ a : Q, FiniteDimensional k (M.obj a) := fun a ↦
    isFinDim_iff.mp hfd a
  have _ : ∀ a : Q, FiniteDimensional k (vertexSpace k Q M a) := fun a ↦
    isFinDim_iff.mp hfd a
  have hdim_eq : ∀ a : Q, Module.finrank k (M.obj a) = dimVector M a := fun a ↦
    (dimVector_apply M a).symm
  have hdim_vs : ∀ a : Q, Module.finrank k (vertexSpace k Q M a) = dimVector M a := fun a ↦
    (dimVector_apply M a).symm
  by_cases hi0 : dimVector M i = 0
  · rw [hi0]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hi_pos : 0 < dimVector M i := Nat.pos_of_ne_zero hi0
  refine ⟨?_, ?_⟩
  · let InSpace := DirectSum Q fun a : Q ↦ (a ⟶ i) → vertexSpace k Q M a
    let inMap : InSpace →ₗ[k] M.obj i :=
      DirectSum.toModule k Q (M.obj i) fun a ↦
        { toFun := fun f ↦ ∑ e : a ⟶ i, (M.map e.toPath).hom (f e)
          map_add' := fun f g ↦ by
            simp only [Pi.add_apply]
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun e _ ↦ (M.map e.toPath).hom.map_add (f e) (g e)
          map_smul' := fun c f ↦ by
            simp only [Pi.smul_apply, RingHom.id_apply]
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun e _ ↦ (M.map e.toPath).hom.map_smul c (f e) }
    by_cases hsurj : LinearMap.range inMap = ⊤
    · have _ : FiniteDimensional k InSpace := inferInstance
      have hle : Module.finrank k (M.obj i) ≤ Module.finrank k InSpace := by
        have htop : Module.finrank k (LinearMap.range inMap) = Module.finrank k (M.obj i) := by
          rw [hsurj, finrank_top]
        rw [← htop]
        exact LinearMap.finrank_range_le inMap
      have hfin_in : Module.finrank k InSpace =
          ∑ x : Q, Fintype.card (x ⟶ i) * dimVector M x := by
        dsimp only [InSpace]
        rw [Module.finrank_directSum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          hdim_vs x]
      rw [← hdim_eq i, ← hfin_in]
      exact hle
    · let castHom : ∀ {a b : Q} (_h : a = b), M.obj a →ₗ[k] M.obj b := fun h ↦
        (eqToHom (congrArg (fun q : Q ↦ M.obj q) h)).hom
      let N : QuiverSubrep M :=
        { toSubmodule b := ⨅ (h : b = i), Submodule.comap (castHom h) (LinearMap.range inMap)
          map_mem {a b} p {x} _ := by
            cases p with
            | nil => rwa [map_nil_apply]
            | @cons c b q e =>
              rw [Submodule.mem_iInf]
              intro hb
              rcases hb with rfl
              change (M.map (q ≫ e.toPath)) x ∈
                Submodule.comap (castHom rfl) (LinearMap.range inMap)
              have hcomp := M.map_comp q e.toPath
              rw [hcomp]
              dsimp only [castHom]
              rw [eqToHom_refl, ModuleCat.hom_id, Submodule.comap_id]
              refine ⟨DirectSum.lof k Q (fun a' : Q ↦ (a' ⟶ b) → vertexSpace k Q M a') c
                (fun e' ↦ if e' = e then (M.map q) x else 0), ?_⟩
              change (DirectSum.toModule k Q (M.obj b) _) (DirectSum.lof _ _ _ c _) = _
              rw [DirectSum.toModule_lof]
              change (∑ e' : c ⟶ b,
                (M.map e'.toPath).hom (if e' = e then (M.map q) x else 0)) = _
              rw [Finset.sum_eq_single e]
              · rw [ite_eq_left rfl]; rfl
              · intro e' _ he'; rw [ite_eq_right he', map_zero]
              · intro he; exact absurd (Finset.mem_univ e) he }
      have hNi : N.toSubmodule i = LinearMap.range inMap := by
        change (⨅ (h : i = i), Submodule.comap (castHom h) (LinearMap.range inMap)) =
          LinearMap.range inMap
        refine le_antisymm (iInf_le_of_le rfl ?_) (le_iInf fun h ↦ ?_)
        · dsimp only [castHom]; rw [eqToHom_refl, ModuleCat.hom_id, Submodule.comap_id]
        · dsimp only [castHom]; rw [eqToHom_refl, ModuleCat.hom_id, Submodule.comap_id]
      by_cases hN_bot : N = ⊥
      · have hNi' : N.toSubmodule i = ⊥ := by rw [hN_bot, QuiverSubrep.toSubmodule_bot]
        rw [hNi] at hNi'
        have hbot_sub : ∀ b : Q, b ≠ i → dimVector M b = 0 := fun b hbi ↦ by
          have hb_top : N.toSubmodule b = ⊤ := by
            change (⨅ (h : b = i), _) = ⊤
            simp [hbi]
          have hb_bot : N.toSubmodule b = ⊥ := by rw [hN_bot, QuiverSubrep.toSubmodule_bot]
          have hsub := subsingleton_of_bot_eq_top (k := k) (hb_bot.symm.trans hb_top)
          rw [← hdim_eq b, Module.finrank_zero_of_subsingleton]
        have hself : ∀ e : i ⟶ i, M.map e.toPath = 0 := fun e ↦
          ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
            have hmem : (M.map e.toPath) x ∈ LinearMap.range inMap := by
              refine ⟨DirectSum.lof k Q (fun a' : Q ↦ (a' ⟶ i) → vertexSpace k Q M a') i
                (fun e' ↦ if e' = e then x else 0), ?_⟩
              change (DirectSum.toModule k Q (M.obj i) _) (DirectSum.lof _ _ _ i _) = _
              rw [DirectSum.toModule_lof]
              change (∑ e' : i ⟶ i, (M.map e'.toPath).hom (if e' = e then x else 0)) = _
              rw [Finset.sum_eq_single e]
              · rw [ite_eq_left rfl]
              · intro e' _ he'; rw [ite_eq_right he', map_zero]
              · intro he; exact absurd (Finset.mem_univ e) he
            rw [hNi', Submodule.mem_bot] at hmem
            exact hmem)
        have hsing := dimVector_eq_single_of_zero_arrows M hfd i hi_pos hbot_sub hself
        by_cases hloop : IsEmpty (i ⟶ i)
        · exact absurd ⟨i, hsing, hloop⟩ hnotsingle
        · rw [not_isEmpty_iff] at hloop
          have hcard_pos : 1 ≤ Fintype.card (i ⟶ i) := Fintype.card_pos
          have h1 : dimVector M i = 1 := by
            have h1' := congrFun hsing i
            simpa using h1'
          have hsum_le : Fintype.card (i ⟶ i) ≤
              ∑ x : Q, Fintype.card (x ⟶ i) * dimVector M x := by
            calc Fintype.card (i ⟶ i)
                = Fintype.card (i ⟶ i) * dimVector M i := by rw [h1, mul_one]
              _ ≤ ∑ x : Q, Fintype.card (x ⟶ i) * dimVector M x :=
                  Finset.single_le_sum (f := fun x ↦ Fintype.card (x ⟶ i) * dimVector M x)
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          rw [h1]
          exact hcard_pos.trans hsum_le
      · have hN_top : N = ⊤ := (N.eq_bot_or_eq_top).resolve_left hN_bot
        have hrange_top : LinearMap.range inMap = ⊤ := by
          rw [← hNi, hN_top, QuiverSubrep.toSubmodule_top]
        exact absurd hrange_top hsurj
  · let OutSpace := ∀ b : Q, (i ⟶ b) → vertexSpace k Q M b
    let outMap : M.obj i →ₗ[k] OutSpace :=
      { toFun := fun v b e ↦ (M.map e.toPath).hom v
        map_add' := fun u v ↦ funext fun b ↦ funext fun e ↦ map_add _ u v
        map_smul' := fun c u ↦ funext fun b ↦ funext fun e ↦ map_smul _ c u }
    by_cases hinj : LinearMap.ker outMap = ⊥
    · have hinj' : Function.Injective outMap := LinearMap.ker_eq_bot.mp hinj
      have _ : FiniteDimensional k OutSpace := inferInstance
      have hle : Module.finrank k (M.obj i) ≤ Module.finrank k OutSpace :=
        LinearMap.finrank_le_finrank_of_injective hinj'
      have hfin_out : Module.finrank k OutSpace =
          ∑ y : Q, Fintype.card (i ⟶ y) * dimVector M y := by
        dsimp only [OutSpace]
        rw [Module.finrank_pi_fintype]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          hdim_vs y]
      rw [← hdim_eq i, ← hfin_out]
      exact hle
    · have hex_ker : ∃ v : M.obj i, v ≠ 0 ∧ v ∈ LinearMap.ker outMap := by
        by_contra hno
        push Not at hno
        apply hinj
        exact eq_bot_iff.mpr fun v hv ↦ by
          rw [Submodule.mem_bot]
          by_contra hv0
          exact hno v hv0 hv
      obtain ⟨v, hv0, hvker⟩ := hex_ker
      have hv_kill : ∀ {a : Q} (p : _root_.Quiver.Path i a),
          0 < p.length → (M.map p) v = 0 := by
        intro a p hp
        induction p with
        | nil => simp at hp
        | @cons c d q e ih =>
          have hstep : (M.map (q.cons e)) v = (M.map e.toPath) ((M.map q) v) := by
            have hcomp := M.map_comp q e.toPath
            change (M.map (q ≫ e.toPath)) v = (M.map e.toPath) ((M.map q) v)
            rw [hcomp]; rfl
          rw [hstep]
          cases q with
          | nil =>
            rw [map_nil_apply]
            exact congrFun (congrFun (LinearMap.mem_ker.mp hvker) d) e
          | cons q' e' =>
            rw [ih (by simp), map_zero]
      have hbot_sub : ∀ b : Q, b ≠ i → dimVector M b = 0 := fun b hbi ↦ by
        have hp1 : (QuiverSubrep.pathSpan (M := M) v 1).toSubmodule b = ⊥ :=
          QuiverSubrep.toSubmodule_pathSpan_one_eq_bot_of_simple (M := M) hv0
            (fun p hp ↦ hv_kill p (Nat.pos_of_ne_zero hp)) b
        have hp0 : (QuiverSubrep.pathSpan (M := M) v 0).toSubmodule b = ⊥ := by
          rw [QuiverSubrep.pathSpan_zero_eq_pathSpan_one_of_ne v hbi, hp1]
        have htop0 : (QuiverSubrep.pathSpan (M := M) v 0).toSubmodule b = ⊤ :=
          QuiverSubrep.toSubmodule_pathSpan_zero_eq_top_of_simple (M := M) hv0 b
        have hsub := subsingleton_of_bot_eq_top (k := k) (hp0.symm.trans htop0)
        rw [← hdim_eq b, Module.finrank_zero_of_subsingleton]
      have hself : ∀ e : i ⟶ i, M.map e.toPath = 0 := fun e ↦
        ModuleCat.hom_ext (LinearMap.ext fun w ↦ by
          have hv_span : ∀ p : _root_.Quiver.Path i i,
              M.map p v ∈ Submodule.span k ({v} : Set (M.obj i)) := fun p ↦ by
            cases p with
            | nil => rw [map_nil_apply]; exact Submodule.subset_span rfl
            | cons q f => rw [hv_kill (q.cons f) (by simp)]; exact Submodule.zero_mem _
          have h0 : (QuiverSubrep.pathSpan (M := M) v 0).toSubmodule i =
              Submodule.span k {v} :=
            QuiverSubrep.pathSpan_zero_self_of_forall_map_mem_span v hv_span
          have htop : (QuiverSubrep.pathSpan (M := M) v 0).toSubmodule i = ⊤ :=
            QuiverSubrep.toSubmodule_pathSpan_zero_eq_top_of_simple (M := M) hv0 i
          have hmem : w ∈ Submodule.span k ({v} : Set (M.obj i)) := by
            rw [← h0, htop]; trivial
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
          have hmv : (M.map e.toPath) v = 0 := hv_kill e.toPath (by simp)
          change (M.map e.toPath).hom (c • v) = 0
          rw [map_smul, hmv, smul_zero])
      have hsing := dimVector_eq_single_of_zero_arrows M hfd i hi_pos hbot_sub hself
      by_cases hloop : IsEmpty (i ⟶ i)
      · exact absurd ⟨i, hsing, hloop⟩ hnotsingle
      · rw [not_isEmpty_iff] at hloop
        have hcard_pos : 1 ≤ Fintype.card (i ⟶ i) := Fintype.card_pos
        have h1 : dimVector M i = 1 := by
          have h1' := congrFun hsing i
          simpa using h1'
        have hsum_le : Fintype.card (i ⟶ i) ≤
            ∑ y : Q, Fintype.card (i ⟶ y) * dimVector M y := by
          calc Fintype.card (i ⟶ i)
              = Fintype.card (i ⟶ i) * dimVector M i := by rw [h1, mul_one]
            _ ≤ ∑ y : Q, Fintype.card (i ⟶ y) * dimVector M y :=
                Finset.single_le_sum (f := fun y ↦ Fintype.card (i ⟶ y) * dimVector M y)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        rw [h1]
        exact hcard_pos.trans hsum_le

private def castPathTarget {Q' : Type*} [Quiver Q'] {a b b' : Q'} (h : b = b')
    (p : _root_.Quiver.Path a b) : _root_.Quiver.Path a b' :=
  h ▸ p

private theorem castPathTarget_length {Q' : Type*} [Quiver Q'] {a b b' : Q'} (h : b = b')
    (p : _root_.Quiver.Path a b) : (castPathTarget h p).length = p.length := by
  subst h; rfl

private theorem castPathTarget_heq {Q' : Type*} [Quiver Q'] {a b b' : Q'} (h : b = b')
    (p : _root_.Quiver.Path a b) : HEq (castPathTarget h p) p := by
  subst h; exact HEq.rfl

private noncomputable def walkPathOnCycle [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {S : Set Q} (hcyc : _root_.Quiver.IsOrientedCycleOn Q S)
    (x₀ : _root_.Quiver.FullSubquiver S) :
    ∀ r : ℕ, _root_.Quiver.Path x₀ (hcyc.next^[r] x₀)
  | 0 => _root_.Quiver.Path.nil
  | r + 1 =>
    castPathTarget (Function.iterate_succ_apply' hcyc.next r x₀).symm
      ((walkPathOnCycle hcyc x₀ r).cons (hcyc.nextArrow (hcyc.next^[r] x₀)))

private theorem walkPathOnCycle_length [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {S : Set Q} (hcyc : _root_.Quiver.IsOrientedCycleOn Q S)
    (x₀ : _root_.Quiver.FullSubquiver S) (r : ℕ) :
    (walkPathOnCycle hcyc x₀ r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [walkPathOnCycle, castPathTarget_length, _root_.Quiver.Path.length_cons, ih]

private theorem cons_heq_cons {Q' : Type*} [Quiver Q'] {x a a' b b' : Q'}
    {p : _root_.Quiver.Path x a} {p' : _root_.Quiver.Path x a'}
    {e : a ⟶ b} {e' : a' ⟶ b'} (ha : a = a') (hb : b = b')
    (hp : HEq p p') (he : HEq e e') :
    HEq (p.cons e) (p'.cons e') := by
  subst ha
  subst hb
  cases eq_of_heq hp
  cases eq_of_heq he
  exact HEq.rfl

private theorem arrow_heq {α : Type*} {β : α → Type*} (f : ∀ a, β a) {a b : α} (h : a = b) :
    HEq (f a) (f b) := by
  subst h
  exact HEq.rfl

private theorem path_heq_walkPathOnCycle [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {S : Set Q} (hcyc : _root_.Quiver.IsOrientedCycleOn Q S)
    (x₀ : _root_.Quiver.FullSubquiver S) :
    ∀ {y : _root_.Quiver.FullSubquiver S} (r : _root_.Quiver.Path x₀ y),
      HEq r (walkPathOnCycle hcyc x₀ r.length) := by
  intro y r
  induction r with
  | nil => exact HEq.rfl
  | @cons c y q e ih =>
    have hc : c = hcyc.next^[q.length] x₀ := hcyc.eq_iterate_next_of_path q
    have hy : y = hcyc.next c := hcyc.eq_next_of_hom e
    rcases hy with rfl
    have he : e = hcyc.nextArrow c := hcyc.hom_eq_nextArrow e
    rw [he]
    have hcons_heq :
        HEq (q.cons (hcyc.nextArrow c))
          ((walkPathOnCycle hcyc x₀ q.length).cons (hcyc.nextArrow (hcyc.next^[q.length] x₀))) :=
      cons_heq_cons hc (congrArg hcyc.next hc) ih (arrow_heq hcyc.nextArrow hc)
    have hwalk_heq := castPathTarget_heq
      (Function.iterate_succ_apply' hcyc.next q.length x₀).symm
      ((walkPathOnCycle hcyc x₀ q.length).cons (hcyc.nextArrow (hcyc.next^[q.length] x₀)))
    exact hcons_heq.trans hwalk_heq.symm

private def liftCyclePath {S : Set Q} :
    ∀ {a b : Q} (p : _root_.Quiver.Path a b),
      (∀ u ∈ p.vertices, u ∈ S) → (ha : a ∈ S) → (hb : b ∈ S) →
        Σ' (q : _root_.Quiver.Path (⟨a, ha⟩ : _root_.Quiver.FullSubquiver S) ⟨b, hb⟩),
          (_root_.Quiver.fullSubquiverIncl S).mapPath q = p
  | _, _, .nil, _, _, _ => ⟨_root_.Quiver.Path.nil, rfl⟩
  | _, _, .cons (b := b) p e, hp, ha, _ =>
    have hb : b ∈ S := hp b
      ((_root_.Quiver.Path.mem_vertices_cons p e).mpr
        (Or.inl (_root_.Quiver.Path.end_mem_vertices p)))
    let res := liftCyclePath p
      (fun u hu ↦ hp u ((_root_.Quiver.Path.mem_vertices_cons p e).mpr (Or.inl hu))) ha hb
    ⟨res.1.cons e, by rw [Prefunctor.mapPath_cons, res.2]; rfl⟩

/-- Over an algebraically closed field `k`, if a finite-dimensional simple representation `M` is
not supported at a single loopless vertex of dimension `1` and its dimension support is an
oriented cycle, then `dimVector M i = 1` for every vertex `i` in its support. -/
theorem eq_one_of_simple_of_isOrientedCycleOn [IsAlgClosed k] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)]
    (M : QuiverRep.{u, v, w, t} k Q) (hfd : IsFinDim k Q M) [Simple M]
    (hnotsingle : ¬ ∃ i : Q, dimVector M = Pi.single i 1 ∧ IsEmpty (i ⟶ i))
    (hcyc : _root_.Quiver.IsOrientedCycleOn Q (_root_.Quiver.dimSupport (dimVector M))) :
    ∀ i ∈ _root_.Quiver.dimSupport (dimVector M), dimVector M i = 1 := by
  classical
  let d := dimVector M
  let S := _root_.Quiver.dimSupport d
  have hle_out : ∀ i ∈ S,
      d i ≤ ∑ j ∈ Finset.univ.filter (· ∈ S), Fintype.card (i ⟶ j) * d j := by
    intro i _
    have hout := (euler_le_zero_of_simple M hfd hnotsingle i).2
    have hsum_eq :
        (∑ j : Q, Fintype.card (i ⟶ j) * d j) =
          ∑ j ∈ Finset.univ.filter (· ∈ S), Fintype.card (i ⟶ j) * d j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
      have hzero :
          (∑ j ∈ Finset.univ.filter (fun x ↦ ¬ x ∈ S), Fintype.card (i ⟶ j) * d j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjS : j ∉ S := (Finset.mem_filter.mp hj).2
        have hj0 : d j = 0 := Nat.eq_zero_of_not_pos fun hpos ↦
          hjS (_root_.Quiver.mem_dimSupport_iff.mpr hpos)
        rw [hj0, mul_zero]
      rw [hzero, add_zero]
    exact hsum_eq ▸ hout
  have hconst : ∀ i ∈ S, ∀ j ∈ S, d i = d j :=
    fun i hi j hj ↦ hcyc.eq_const_of_le_sum_out hle_out hi hj
  obtain ⟨i₀, hi₀⟩ := dimSupport_dimVector_nonempty_of_simple M hfd
  let x₀ : _root_.Quiver.FullSubquiver S := ⟨i₀, hi₀⟩
  let m := d i₀
  have hm_pos : 0 < m := _root_.Quiver.mem_dimSupport_iff.mp hi₀
  suffices hm1 : m = 1 from fun i hi ↦ (hconst i hi i₀ hi₀).trans hm1
  let p := hcyc.period x₀
  have hp : 0 < p := hcyc.period_pos x₀
  let loopPathSub : _root_.Quiver.Path x₀ x₀ :=
    castPathTarget (hcyc.iterate_period_next x₀) (walkPathOnCycle hcyc x₀ p)
  have hloopPathSub_len : loopPathSub.length = p := by
    dsimp only [loopPathSub]
    rw [castPathTarget_length, walkPathOnCycle_length]
  let loopPath : _root_.Quiver.Path x₀.val x₀.val :=
    (_root_.Quiver.fullSubquiverIncl S).mapPath loopPathSub
  let T : Module.End k (M.obj x₀.val) := (M.map loopPath).hom
  have _ : FiniteDimensional k (M.obj x₀.val) := isFinDim_iff.mp hfd x₀.val
  have hdim_x0 : d x₀.val = Module.finrank k (M.obj x₀.val) := dimVector_apply M x₀.val
  have hpos_x0 : 0 < Module.finrank k (M.obj x₀.val) := by
    rw [← hdim_x0]
    exact hm_pos
  have _ : Nontrivial (M.obj x₀.val) := Module.finrank_pos_iff (R := k) |>.mp hpos_x0
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hμ.exists_hasEigenvector
  have hv₀_eq : M.map loopPath v₀ = μ • v₀ := Module.End.mem_eigenspace_iff.mp hv₀_mem
  let loopPow : ℕ → _root_.Quiver.Path x₀ x₀ :=
    Nat.rec _root_.Quiver.Path.nil (fun _ p ↦ p.comp loopPathSub)
  have hloopPow_len : ∀ r : ℕ, (loopPow r).length = r * p := fun r ↦ by
    induction r with
    | zero => exact (Nat.zero_mul p).symm
    | succ r ih =>
      change ((loopPow r).comp loopPathSub).length = (r + 1) * p
      rw [_root_.Quiver.Path.length_comp, ih, hloopPathSub_len]
      ring
  have hloopPow_act : ∀ r : ℕ,
      M.map ((_root_.Quiver.fullSubquiverIncl S).mapPath (loopPow r)) v₀ = μ ^ r • v₀ := fun r ↦ by
    induction r with
    | zero =>
      have h0 : M.map ((_root_.Quiver.fullSubquiverIncl S).mapPath (loopPow 0)) = 𝟙 _ :=
        M.map_id ((Paths.of Q).obj x₀.val)
      have h0v : M.map ((_root_.Quiver.fullSubquiverIncl S).mapPath (loopPow 0)) v₀ = v₀ :=
        congrArg (fun f : M.obj x₀.val ⟶ M.obj x₀.val ↦ f v₀) h0
      rw [h0v, pow_zero, one_smul]
    | succ r ih =>
      have hcomp_path : (_root_.Quiver.fullSubquiverIncl S).mapPath (loopPow (r + 1)) =
          ((_root_.Quiver.fullSubquiverIncl S).mapPath (loopPow r)).comp loopPath :=
        Prefunctor.mapPath_comp
          (_root_.Quiver.fullSubquiverIncl S) (loopPow r) loopPathSub
      have hcomp_map :
          M.map ((_root_.Quiver.fullSubquiverIncl S).mapPath (loopPow (r + 1))) =
            M.map ((_root_.Quiver.fullSubquiverIncl S).mapPath (loopPow r)) ≫ M.map loopPath := by
        rw [hcomp_path]
        exact M.map_comp ((_root_.Quiver.fullSubquiverIncl S).mapPath (loopPow r)) loopPath
      have happ :
          M.map ((_root_.Quiver.fullSubquiverIncl S).mapPath (loopPow (r + 1))) v₀ =
            M.map loopPath (M.map ((_root_.Quiver.fullSubquiverIncl S).mapPath (loopPow r)) v₀) :=
        congrArg (fun f : M.obj x₀.val ⟶ M.obj x₀.val ↦ f v₀) hcomp_map
      rw [happ, ih, map_smul, hv₀_eq, smul_smul, pow_succ]
  have hmod_dvd : ∀ r : _root_.Quiver.Path x₀ x₀, p ∣ r.length := fun r ↦ by
    have hiter : hcyc.next^[r.length] x₀ = x₀ := (hcyc.eq_iterate_next_of_path r).symm
    have hmul : ∀ q : ℕ, hcyc.next^[p * q] x₀ = x₀ := fun q ↦ by
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hcyc.iterate_period_next x₀]
    have hrem : hcyc.next^[r.length % p] x₀ = x₀ := by
      have hdiv : r.length = r.length % p + p * (r.length / p) := by
        rw [add_comm, Nat.div_add_mod]
      calc hcyc.next^[r.length % p] x₀
          = hcyc.next^[r.length % p] (hcyc.next^[p * (r.length / p)] x₀) := by rw [hmul]
        _ = hcyc.next^[r.length] x₀ := by rw [← Function.iterate_add_apply, ← hdiv]
        _ = x₀ := hiter
    let rMod : Fin p := ⟨r.length % p, Nat.mod_lt _ hp⟩
    let rZero : Fin p := ⟨0, hp⟩
    have hce : hcyc.cycleEquiv x₀ rMod = hcyc.cycleEquiv x₀ rZero := by
      rw [hcyc.cycleEquiv_apply, hcyc.cycleEquiv_apply]
      exact hrem
    have hfin := (hcyc.cycleEquiv x₀).injective hce
    have hrem0 : r.length % p = 0 := congrArg Fin.val hfin
    exact Nat.dvd_of_mod_eq_zero hrem0
  have hout_kill : ∀ {a b : Q} (q : _root_.Quiver.Path a b) (x : M.obj a),
      (∃ u ∈ q.vertices, u ∉ S) → M.map q x = 0 := by
    intro a b q x ⟨u, hu, huS⟩
    induction q with
    | nil =>
      rw [_root_.Quiver.Path.vertices_nil, List.mem_singleton] at hu
      have ha0 : d a = 0 := Nat.eq_zero_of_not_pos fun hpos ↦
        huS (hu ▸ _root_.Quiver.mem_dimSupport_iff.mpr hpos)
      have hsub := subsingleton_of_dimVector_eq_zero M hfd ha0
      exact @Subsingleton.elim _ hsub _ 0
    | @cons c b q e ih =>
      rw [_root_.Quiver.Path.mem_vertices_cons] at hu
      rcases hu with hu | hu_eq
      · have hstep : (M.map (q.cons e)) x = (M.map e.toPath) ((M.map q) x) := by
          have hcomp := M.map_comp q e.toPath
          change (M.map (q ≫ e.toPath)) x = (M.map e.toPath) ((M.map q) x)
          rw [hcomp]; rfl
        rw [hstep, ih hu, map_zero]
      · have hb0 : d b = 0 := Nat.eq_zero_of_not_pos fun hpos ↦
          huS (hu_eq ▸ _root_.Quiver.mem_dimSupport_iff.mpr hpos)
        have hsub := subsingleton_of_dimVector_eq_zero M hfd hb0
        exact @Subsingleton.elim _ hsub _ 0
  have hv_span : ∀ q : _root_.Quiver.Path x₀.val x₀.val,
      M.map q v₀ ∈ Submodule.span k ({v₀} : Set (M.obj x₀.val)) := fun q ↦ by
    by_cases hS : ∀ u ∈ q.vertices, u ∈ S
    · obtain ⟨qSub, hqSub⟩ := liftCyclePath q hS hi₀ hi₀
      obtain ⟨r, hr⟩ := hmod_dvd qSub
      have hlen : qSub.length = (loopPow r).length :=
        (hr.trans (mul_comm p r)).trans (hloopPow_len r).symm
      have hheq : HEq qSub (loopPow r) :=
        (path_heq_walkPathOnCycle hcyc x₀ qSub).trans
          (hlen ▸ (path_heq_walkPathOnCycle hcyc x₀ (loopPow r)).symm)
      have hqSub_eq : qSub = loopPow r := eq_of_heq hheq
      have hmap_q : M.map q v₀ =
          M.map ((_root_.Quiver.fullSubquiverIncl S).mapPath qSub) v₀ :=
        congrArg (fun p' ↦ M.map p' v₀) hqSub.symm
      rw [hmap_q, hqSub_eq, hloopPow_act]
      exact Submodule.smul_mem _ (μ ^ r) (Submodule.subset_span rfl)
    · push Not at hS
      rw [hout_kill q v₀ hS]
      exact Submodule.zero_mem _
  have hspan_self := QuiverSubrep.pathSpan_zero_self_of_forall_map_mem_span (M := M) v₀ hv_span
  have hspan_top := QuiverSubrep.toSubmodule_pathSpan_zero_eq_top_of_simple (M := M) hv₀_ne i₀
  have hspan_eq_top : Submodule.span k ({v₀} : Set (M.obj x₀.val)) = ⊤ :=
    hspan_self.symm.trans hspan_top
  have hfr := finrank_span_singleton (K := k) hv₀_ne
  rw [hspan_eq_top, finrank_top] at hfr
  exact hdim_x0.trans hfr

/-- **Forward direction of Le Bruyn--Procesi Theorem 1**: over an algebraically closed field `k`,
the dimension vector of any finite-dimensional simple quiver representation satisfies
`Quiver.IsSimpleDimVector Q (dimVector M)`. -/
theorem isSimpleDimVector_dimVector_of_simple [IsAlgClosed k] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)]
    (M : QuiverRep.{u, v, w, t} k Q) (hfd : IsFinDim k Q M) [Simple M] :
    _root_.Quiver.IsSimpleDimVector Q (dimVector M) := by
  classical
  rw [_root_.Quiver.isSimpleDimVector_iff]
  by_cases hsingle : ∃ i : Q, dimVector M = Pi.single i 1 ∧ IsEmpty (i ⟶ i)
  · exact Or.inl hsingle
  · by_cases hcyc : _root_.Quiver.IsOrientedCycleOn Q (_root_.Quiver.dimSupport (dimVector M))
    · exact Or.inr (Or.inl ⟨hcyc, eq_one_of_simple_of_isOrientedCycleOn M hfd hsingle hcyc⟩)
    · refine Or.inr (Or.inr ⟨dimSupport_dimVector_nonempty_of_simple M hfd,
        isStronglyConnectedOn_dimSupport_of_simple M hfd, hcyc, fun i ↦ ?_⟩)
      have heul := euler_le_zero_of_simple M hfd hsingle i
      rw [_root_.Quiver.eulerForm_single_left_le_zero_iff,
        _root_.Quiver.eulerForm_single_right_le_zero_iff]
      exact ⟨heul.1, heul.2⟩

end ForwardDirection

end TauCeti.QuiverRep

namespace TauCeti.RepSpace

universe u v w t

/-- Forward direction specialized to `TauCeti.RepSpace`: if `x.toQuiverRep` is simple on
finite-dimensional vertex spaces over an algebraically closed field `k`, then
`Quiver.IsSimpleDimVector Q (fun i ↦ Module.finrank k (V i))`. -/
theorem isSimpleDimVector_of_simple {k : Type u} [Field k] [IsAlgClosed k] {Q : Type v}
    [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {V : Q → Type t} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]
    [∀ a, FiniteDimensional k (V a)] (x : RepSpace k Q V)
    [CategoryTheory.Simple x.toQuiverRep] :
    _root_.Quiver.IsSimpleDimVector Q (fun i ↦ Module.finrank k (V i)) := by
  have hfd : TauCeti.IsFinDim k Q x.toQuiverRep :=
    TauCeti.isFinDim_iff.mpr fun w ↦ by
      change Q at w
      change FiniteDimensional k (V w)
      infer_instance
  have hdim : TauCeti.dimVector x.toQuiverRep = fun i ↦ Module.finrank k (V i) :=
    funext fun i ↦ RepSpace.dimVector_toQuiverRep x i
  exact hdim ▸ TauCeti.QuiverRep.isSimpleDimVector_dimVector_of_simple x.toQuiverRep hfd

end TauCeti.RepSpace

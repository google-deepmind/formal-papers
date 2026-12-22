module

public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Defs
public import Mathlib.Algebra.Ring.Int.Units

import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Balanced
import Mathlib.Tactic.Group

/-!
# Gain Graphs: Derived Voltage Coverings, Deck Actions, Path Lifting, and Witnesses

Derived covering graphs, deck transformations, unique path lifting with monodromy, switching
cover isomorphisms, and non-vacuity/separation witnesses for `G`-gain graphs on Serre graphs
(`TauCeti.SerreGraph`):

1. **Derived voltage coverings and deck actions (`section DerivedCovering`)**: the derived Serre
   graph `derivedGraph` on `G × Γ.V` and `G × Γ.E`, covering projection `derivedProj`, free left
   deck automorphism action `derivedDeckHom` with fiber-orbit identifications, canonical path
   lifting `liftPath` with `ExistsUnique` monodromy (`existsUnique_liftPath`) and closed-lift
   characterization (`exists_closed_liftPath_iff`), and the `G`-equivariant covering isomorphism
   `derivedSwitchIso` induced by vertex-potential switching.
2. **Non-vacuity and separation witnesses (`section Witnesses`)**: explicit `ℤˣ`-gain witnesses
   exhibiting a non-trivial globally balanced gain assignment `segmentSignGain` on
   `SerreGraph.segment` and an unbalanced gain assignment `roseSignGain` on `SerreGraph.rose Unit`.

## Main declarations

* `TauCeti.SerreGraph.derivedGraph`, `TauCeti.SerreGraph.derivedProj`,
  `TauCeti.SerreGraph.derivedDeckAut`, `TauCeti.SerreGraph.derivedDeckHom`.
* `TauCeti.SerreGraph.liftPath`, `TauCeti.SerreGraph.existsUnique_liftPath`,
  `TauCeti.SerreGraph.exists_closed_liftPath_iff`, `TauCeti.SerreGraph.derivedSwitchIso`.
* `TauCeti.SerreGraph.segmentSignGain`, `TauCeti.SerreGraph.roseSignGain`.

## References

* Jack Esson, Eleftherios Kastis, Bernd Schulze, *Orientation-Reversing Crystallographic
  Rigidity*, arXiv:2502.14392 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

namespace TauCeti.SerreGraph

/-! ### Derived covering graphs, free deck actions, unique path lifting, and switching covers -/

section DerivedCovering

variable (Γ : SerreGraph.{u, v}) {G : Type w} [Group G]

/-- The derived covering Serre graph (or Schreier voltage lift) `Γ.derivedGraph ψ hψ` of a `G`-gain
graph `(Γ, ψ)`, with vertex set `G × Γ.V`, dart set `G × Γ.E`, source `(g, e) ↦ (g, Γ.src e)`,
and fixed-point-free dart reversal `(g, e) ↦ (g * ψ e, Γ.rev e)`. -/
@[instance_reducible]
def derivedGraph (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ) :
    SerreGraph.{max w u, max w v} where
  V := G × Γ.V
  E := G × Γ.E
  src ge := (ge.1, Γ.src ge.2)
  rev ge := (ge.1 * ψ ge.2, Γ.rev ge.2)
  rev_rev ge := Prod.ext (by simp [mul_assoc, hψ ge.2]) (Γ.rev_rev ge.2)
  rev_ne ge h := Γ.rev_ne ge.2 (congrArg Prod.snd h)

/-- The vertex type of `Γ.derivedGraph ψ hψ` is `G × Γ.V`. -/
theorem derivedGraph_V (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ) :
    (Γ.derivedGraph ψ hψ).V = (G × Γ.V) := rfl

/-- The dart type of `Γ.derivedGraph ψ hψ` is `G × Γ.E`. -/
theorem derivedGraph_E (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ) :
    (Γ.derivedGraph ψ hψ).E = (G × Γ.E) := rfl

/-- The source of a dart `(g, e)` in `Γ.derivedGraph ψ hψ` is `(g, Γ.src e)`. -/
@[simp, grind =]
theorem derivedGraph_src (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ) (ge : G × Γ.E) :
    (Γ.derivedGraph ψ hψ).src ge = (ge.1, Γ.src ge.2) := rfl

/-- The reverse of a dart `(g, e)` in `Γ.derivedGraph ψ hψ` is `(g * ψ e, Γ.rev e)`. -/
@[simp, grind =]
theorem derivedGraph_rev (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ) (ge : G × Γ.E) :
    (Γ.derivedGraph ψ hψ).rev ge = (ge.1 * ψ ge.2, Γ.rev ge.2) := rfl

/-- The target of a dart `(g, e)` in `Γ.derivedGraph ψ hψ` is `(g * ψ e, Γ.tgt e)`. -/
@[simp, grind =]
theorem derivedGraph_tgt (ψ : Γ.E → G) (hψ : Γ.IsGainAssignment ψ) (ge : G × Γ.E) :
    (Γ.derivedGraph ψ hψ).tgt ge = (ge.1 * ψ ge.2, Γ.tgt ge.2) := rfl

/-- Canonical covering projection `(Γ.derivedGraph ψ hψ).Hom Γ` forgetting the group sheet. -/
def derivedProj {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) :
    (Γ.derivedGraph ψ hψ).Hom Γ :=
  ⟨Prod.snd, Prod.snd, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `TauCeti.SerreGraph.derivedProj`. -/
theorem derivedProj_def {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) :
    Γ.derivedProj hψ = ⟨Prod.snd, Prod.snd, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- The covering projection `Γ.derivedProj hψ` sends vertex `(g, v)` to `v`. -/
@[simp, grind =]
theorem derivedProj_mapV {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) (gv : G × Γ.V) :
    (Γ.derivedProj hψ).mapV gv = gv.2 := rfl

/-- The covering projection `Γ.derivedProj hψ` sends dart `(g, e)` to `e`. -/
@[simp, grind =]
theorem derivedProj_mapE {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) (ge : G × Γ.E) :
    (Γ.derivedProj hψ).mapE ge = ge.2 := rfl

/-- Single deck automorphism of `Γ.derivedGraph ψ hψ` multiplying the group sheet on the left by
`h : G`. -/
def derivedDeckAut {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) (h : G) :
    (Γ.derivedGraph ψ hψ).Aut where
  equivV :=
    { toFun := fun gv ↦ (h * gv.1, gv.2)
      invFun := fun gv ↦ (h⁻¹ * gv.1, gv.2)
      left_inv := fun ⟨g, v⟩ ↦ by simp
      right_inv := fun ⟨g, v⟩ ↦ by simp }
  equivE :=
    { toFun := fun ge ↦ (h * ge.1, ge.2)
      invFun := fun ge ↦ (h⁻¹ * ge.1, ge.2)
      left_inv := fun ⟨g, e⟩ ↦ by simp
      right_inv := fun ⟨g, e⟩ ↦ by simp }
  map_src := fun _ ↦ rfl
  map_rev := fun ⟨g, e⟩ ↦ by simp [mul_assoc]

/-- Left deck automorphism action `G →* (Γ.derivedGraph ψ hψ).Aut` acting on vertices by
`h • (g, v) = (h * g, v)` and on darts by `h • (g, e) = (h * g, e)`. -/
def derivedDeckHom {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) :
    G →* (Γ.derivedGraph ψ hψ).Aut where
  toFun := Γ.derivedDeckAut hψ
  map_one' := by
    apply Iso.ext
    · intro gv
      have h1 : ((1 : (Γ.derivedGraph ψ hψ).Aut) • gv).1 = gv.1 ∧
          ((1 : (Γ.derivedGraph ψ hψ).Aut) • gv).2 = gv.2 := by
        rw [one_smul]; exact ⟨rfl, rfl⟩
      exact Prod.ext ((one_mul gv.1).trans h1.1.symm) h1.2.symm
    · intro ge
      have h1 : ((1 : (Γ.derivedGraph ψ hψ).Aut) • ge).1 = ge.1 ∧
          ((1 : (Γ.derivedGraph ψ hψ).Aut) • ge).2 = ge.2 := by
        rw [one_smul]; exact ⟨rfl, rfl⟩
      exact Prod.ext ((one_mul ge.1).trans h1.1.symm) h1.2.symm
  map_mul' h₁ h₂ := by
    change Γ.derivedDeckAut hψ (h₁ * h₂) = Γ.derivedDeckAut hψ h₁ * Γ.derivedDeckAut hψ h₂
    apply Iso.ext
    · intro gv
      change (Γ.derivedDeckAut hψ (h₁ * h₂) • gv : G × Γ.V) =
        ((Γ.derivedDeckAut hψ h₁ * Γ.derivedDeckAut hψ h₂) • gv : G × Γ.V)
      rw [mul_smul]
      exact Prod.ext (mul_assoc h₁ h₂ gv.1) rfl
    · intro ge
      change (Γ.derivedDeckAut hψ (h₁ * h₂) • ge : G × Γ.E) =
        ((Γ.derivedDeckAut hψ h₁ * Γ.derivedDeckAut hψ h₂) • ge : G × Γ.E)
      rw [mul_smul]
      exact Prod.ext (mul_assoc h₁ h₂ ge.1) rfl

/-- Evaluation of the vertex equivalence of `Γ.derivedDeckHom hψ h` at `(g, v)`. -/
@[simp, grind =]
theorem derivedDeckHom_equivV_apply {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (h : G) (gv : G × Γ.V) :
    (Γ.derivedDeckHom hψ h).equivV gv = (h * gv.1, gv.2) := rfl

/-- Evaluation of the dart equivalence of `Γ.derivedDeckHom hψ h` at `(g, e)`. -/
@[simp, grind =]
theorem derivedDeckHom_equivE_apply {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (h : G) (ge : G × Γ.E) :
    (Γ.derivedDeckHom hψ h).equivE ge = (h * ge.1, ge.2) := rfl

/-- Action of `Γ.derivedDeckHom hψ h` on a vertex `(g, v)` of the derived covering graph. -/
@[simp, grind =]
theorem derivedDeckHom_smul_vertex {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (h : G) (gv : (Γ.derivedGraph ψ hψ).V) :
    (Γ.derivedDeckHom hψ h) • gv = (h * gv.1, gv.2) := by
  rw [Aut.smul_vertex_def]; rfl

/-- Action of `Γ.derivedDeckHom hψ h` on a dart `(g, e)` of the derived covering graph. -/
@[simp, grind =]
theorem derivedDeckHom_smul_dart {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (h : G) (ge : (Γ.derivedGraph ψ hψ).E) :
    (Γ.derivedDeckHom hψ h) • ge = (h * ge.1, ge.2) := by
  rw [Aut.smul_dart_def]; rfl

/-- Each deck automorphism projects trivially to `Γ`. -/
@[simp, grind =]
theorem derivedProj_comp_derivedDeckHom {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) (h : G) :
    Hom.comp (Γ.derivedProj hψ) (Γ.derivedDeckHom hψ h).toHom = Γ.derivedProj hψ := by
  apply Hom.ext
  · ext gv
    rw [Hom.comp_mapV, Function.comp_apply, Iso.toHom_mapV, derivedProj_mapV,
      derivedDeckHom_equivV_apply, derivedProj_mapV]
  · ext ge
    rw [Hom.comp_mapE, Function.comp_apply, Iso.toHom_mapE, derivedProj_mapE,
      derivedDeckHom_equivE_apply, derivedProj_mapE]

/-- The left deck action of `G` on the vertices of `Γ.derivedGraph ψ hψ` is free. -/
theorem eq_one_of_derivedDeckHom_smul_vertex_eq {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    {h : G} {gv : (Γ.derivedGraph ψ hψ).V}
    (hfix : (Γ.derivedDeckHom hψ h) • gv = gv) : h = 1 := by
  rw [derivedDeckHom_smul_vertex] at hfix
  exact mul_right_cancel ((congrArg Prod.fst hfix).trans (one_mul gv.1).symm)

/-- The left deck action of `G` on the darts of `Γ.derivedGraph ψ hψ` is free. -/
theorem eq_one_of_derivedDeckHom_smul_dart_eq {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    {h : G} {ge : (Γ.derivedGraph ψ hψ).E}
    (hfix : (Γ.derivedDeckHom hψ h) • ge = ge) : h = 1 := by
  rw [derivedDeckHom_smul_dart] at hfix
  exact mul_right_cancel ((congrArg Prod.fst hfix).trans (one_mul ge.1).symm)

/-- No deck automorphism inverts a dart of `Γ.derivedGraph ψ hψ`. -/
theorem derivedDeckHom_smul_ne_rev {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (h : G) (ge : (Γ.derivedGraph ψ hψ).E) :
    (Γ.derivedDeckHom hψ h) • ge ≠ (Γ.derivedGraph ψ hψ).rev ge := by
  intro heq
  rw [derivedDeckHom_smul_dart] at heq
  exact Γ.rev_ne ge.2 (congrArg Prod.snd heq).symm

/-- Two vertices of `Γ.derivedGraph ψ hψ` lie in the same `derivedProj` fiber if and only if they
lie in the same `G`-deck orbit. -/
theorem derivedProj_mapV_eq_iff_exists_deck {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (x y : (Γ.derivedGraph ψ hψ).V) :
    (Γ.derivedProj hψ).mapV x = (Γ.derivedProj hψ).mapV y ↔
      ∃ h : G, (Γ.derivedDeckHom hψ h) • x = y := by
  refine ⟨fun hxy ↦ ⟨y.1 * x.1⁻¹, ?_⟩, ?_⟩
  · rw [derivedDeckHom_smul_vertex]
    exact Prod.ext (inv_mul_cancel_right y.1 x.1) hxy
  · rintro ⟨h, rfl⟩
    rw [derivedProj_mapV, derivedProj_mapV, derivedDeckHom_smul_vertex]

/-- Two darts of `Γ.derivedGraph ψ hψ` lie in the same `derivedProj` fiber if and only if they lie
in the same `G`-deck orbit. -/
theorem derivedProj_mapE_eq_iff_exists_deck {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (x y : (Γ.derivedGraph ψ hψ).E) :
    (Γ.derivedProj hψ).mapE x = (Γ.derivedProj hψ).mapE y ↔
      ∃ h : G, (Γ.derivedDeckHom hψ h) • x = y := by
  refine ⟨fun hxy ↦ ⟨y.1 * x.1⁻¹, ?_⟩, ?_⟩
  · rw [derivedDeckHom_smul_dart]
    exact Prod.ext (inv_mul_cancel_right y.1 x.1) hxy
  · rintro ⟨h, rfl⟩
    rw [derivedProj_mapE, derivedProj_mapE, derivedDeckHom_smul_dart]

private theorem mapPath_cast_aux {U W : Type*} [Quiver U] [Quiver W] (F : U ⥤q W)
    {a b a' b' : U} (ha : a = a') (hb : b = b') (p : Quiver.Path a b) :
    F.mapPath (p.cast ha hb) = (F.mapPath p).cast (congrArg F.obj ha) (congrArg F.obj hb) := by
  subst ha hb; rfl

private theorem length_cast_aux {U : Type*} [Quiver U] {a b a' b' : U}
    (ha : a = a') (hb : b = b') (p : Quiver.Path a b) :
    (p.cast ha hb).length = p.length := by
  subst ha hb; rfl

/-- Canonical lift of a path `p : a ⟶* b` in `Γ` to `Γ.derivedGraph ψ hψ` starting at sheet `g`,
terminating at `(g * Γ.pathGain ψ p, b)`. -/
def liftPath {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) (g : G) {a : Γ.V} :
    ∀ {b : Γ.V} (p : Γ.Path a b),
      (Γ.derivedGraph ψ hψ).Path (g, a) (g * Γ.pathGain ψ p, b)
  | _, .nil =>
      @Quiver.Path.cast (Γ.derivedGraph ψ hψ).V (Γ.derivedGraph ψ hψ).toQuiver
        (g, a) (g, a) (g, a) (g * Γ.pathGain ψ (Quiver.Path.nil : Γ.Path a a), a)
        rfl (Prod.ext (by simp) rfl)
        (@Quiver.Path.nil (Γ.derivedGraph ψ hψ).V (Γ.derivedGraph ψ hψ).toQuiver (g, a))
  | _, @Quiver.Path.cons _ _ _ c d p e =>
      let ge : @Quiver.Hom (Γ.derivedGraph ψ hψ).V (Γ.derivedGraph ψ hψ).toQuiver
          (g * Γ.pathGain ψ p, c) (g * Γ.pathGain ψ (p.cons e), d) :=
        ⟨(g * Γ.pathGain ψ p, e.val),
          Prod.ext rfl e.property.1,
          Prod.ext (by simp [mul_assoc]) e.property.2⟩
      (liftPath hψ g p).cons ge

/-- Lifting a path `p` to `Γ.derivedGraph ψ hψ` preserves its length. -/
@[simp, grind =]
theorem liftPath_length {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) (g : G)
    {a b : Γ.V} (p : Γ.Path a b) :
    (Γ.liftPath hψ g p).length = p.length := by
  induction p with
  | nil => rw [liftPath, length_cast_aux]; rfl
  | cons p e ih => rw [liftPath, Quiver.Path.length_cons, Quiver.Path.length_cons, ih]

/-- The lifted path `Γ.liftPath hψ g p` projects via `Γ.derivedProj hψ` back to `p`. -/
@[simp, grind =]
theorem derivedProj_mapPath_liftPath {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) (g : G)
    {a b : Γ.V} (p : Γ.Path a b) :
    (Γ.derivedProj hψ).toPrefunctor.mapPath (Γ.liftPath hψ g p) = p := by
  induction p with
  | nil => rw [liftPath, mapPath_cast_aux (Γ.derivedProj hψ).toPrefunctor]; rfl
  | cons p e ih =>
    rw [liftPath, Prefunctor.mapPath_cons, ih]
    exact congrArg p.cons (Subtype.ext rfl)

/-- Any path in `Γ.derivedGraph ψ hψ` starting at `(g, a)` and projecting to `p : a ⟶* b` has
terminal vertex `(g * Γ.pathGain ψ p, b)` and coincides with `Γ.liftPath hψ g p`. -/
theorem eq_liftPath_of_derivedProj_mapPath {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (g : G) {a b : Γ.V} (p : Γ.Path a b)
    {w : (Γ.derivedGraph ψ hψ).V} (q : (Γ.derivedGraph ψ hψ).Path (g, a) w)
    (hw : w.2 = b)
    (hmap : ((Γ.derivedProj hψ).toPrefunctor.mapPath q).cast rfl hw = p) :
    (⟨w, q⟩ : Σ w : (Γ.derivedGraph ψ hψ).V, (Γ.derivedGraph ψ hψ).Path (g, a) w) =
      ⟨(g * Γ.pathGain ψ p, b), Γ.liftPath hψ g p⟩ := by
  induction q generalizing b with
  | nil =>
    subst hw
    have hp : (Quiver.Path.nil : Γ.Path a a) = p := hmap
    subst hp
    have h0 : ((g, a) : (Γ.derivedGraph ψ hψ).V) =
        (g * Γ.pathGain ψ (Quiver.Path.nil : Γ.Path a a), a) :=
      Prod.ext (by simp) rfl
    refine Sigma.ext h0 ?_
    change (@Quiver.Path.nil (Γ.derivedGraph ψ hψ).V (Γ.derivedGraph ψ hψ).toQuiver (g, a)) ≍
      Γ.liftPath hψ g (Quiver.Path.nil : Γ.Path a a)
    rw [liftPath]
    exact (@Quiver.Path.cast_heq (Γ.derivedGraph ψ hψ).V (Γ.derivedGraph ψ hψ).toQuiver
      (g, a) (g, a) (g, a) (g * Γ.pathGain ψ (Quiver.Path.nil : Γ.Path a a), a) rfl h0
      (@Quiver.Path.nil (Γ.derivedGraph ψ hψ).V (Γ.derivedGraph ψ hψ).toQuiver (g, a))).symm
  | @cons w₁ w₂ q₀ f ih =>
    cases w₁ with | mk g₁ b₁ =>
    cases w₂ with | mk g₂ b₂ =>
    change b₂ = b at hw
    subst hw
    cases p with
    | nil =>
      have hlen : (((Γ.derivedProj hψ).toPrefunctor.mapPath q₀).cons
          ((Γ.derivedProj hψ).toPrefunctor.map f)).length = 0 :=
        congrArg Quiver.Path.length hmap
      exact False.elim (Nat.succ_ne_zero _ hlen)
    | @cons c _ p₀ e =>
      change (((Γ.derivedProj hψ).toPrefunctor.mapPath q₀).cons
        ((Γ.derivedProj hψ).toPrefunctor.map f) : Γ.Path a b₂) = p₀.cons e at hmap
      have hb₁ : b₁ = c := Quiver.Path.obj_eq_of_cons_eq_cons hmap
      subst hb₁
      have hp₀ : (Γ.derivedProj hψ).toPrefunctor.mapPath q₀ = p₀ :=
        eq_of_heq (Quiver.Path.heq_of_cons_eq_cons hmap)
      have he : (Γ.derivedProj hψ).toPrefunctor.map f = e :=
        eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons hmap)
      have ih₀ := ih p₀ rfl hp₀
      have hg₁ : g₁ = g * Γ.pathGain ψ p₀ := congrArg (fun s ↦ s.1.1) ih₀
      subst hg₁
      have hq₀ : q₀ = Γ.liftPath hψ g p₀ := eq_of_heq (Sigma.mk.inj ih₀).2
      subst hq₀
      rcases f with ⟨⟨gf, ef⟩, hsrc, htgt⟩
      have hgf : gf = g * Γ.pathGain ψ p₀ := congrArg Prod.fst hsrc
      subst hgf
      have hef : ef = e.val := congrArg Subtype.val he
      subst hef
      have hg₂ : g₂ = g * Γ.pathGain ψ (p₀.cons e) := by
        simpa [mul_assoc] using (congrArg Prod.fst htgt).symm
      subst hg₂
      refine Sigma.ext rfl (heq_of_eq ?_)
      rw [liftPath]

/-- Unique path-lifting theorem for `Γ.derivedGraph ψ hψ`: for every path `p : a ⟶* b` in `Γ` and
every initial sheet `g : G`, there exists a unique endpoint-paired path starting at `(g, a)` whose
projection to `Γ` is `p`, namely `⟨(g * Γ.pathGain ψ p, b), Γ.liftPath hψ g p⟩`. -/
theorem existsUnique_liftPath {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (g : G) {a b : Γ.V} (p : Γ.Path a b) :
    ∃! wq : Σ w : (Γ.derivedGraph ψ hψ).V, (Γ.derivedGraph ψ hψ).Path (g, a) w,
      ∃ hw : wq.1.2 = b,
        ((Γ.derivedProj hψ).toPrefunctor.mapPath wq.2).cast rfl hw = p := by
  refine ⟨⟨(g * Γ.pathGain ψ p, b), Γ.liftPath hψ g p⟩,
    ⟨rfl, Γ.derivedProj_mapPath_liftPath hψ g p⟩, ?_⟩
  rintro ⟨w, q⟩ ⟨hw, hmap⟩
  exact Γ.eq_liftPath_of_derivedProj_mapPath hψ g p q hw hmap

/-- Monodromy criterion for closed lifts: a closed path `c` at `u` in `Γ` lifts to a closed path at
`(g, u)` in `Γ.derivedGraph ψ hψ` if and only if `Γ.pathGain ψ c = 1`. -/
theorem exists_closed_liftPath_iff {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (g : G) {u : Γ.V} (c : Γ.Path u u) :
    (∃ q : (Γ.derivedGraph ψ hψ).Path (g, u) (g, u),
      (Γ.derivedProj hψ).toPrefunctor.mapPath q = c) ↔
      Γ.pathGain ψ c = 1 := by
  refine ⟨?_, fun hc ↦ ?_⟩
  · rintro ⟨q, hq⟩
    have heq := Γ.eq_liftPath_of_derivedProj_mapPath hψ g c q rfl hq
    have hsheet : g * 1 = g * Γ.pathGain ψ c :=
      (mul_one g).trans (congrArg (fun s ↦ s.1.1) heq)
    exact (mul_left_cancel hsheet).symm
  · have htarget : ((g * Γ.pathGain ψ c, u) : (Γ.derivedGraph ψ hψ).V) = (g, u) :=
      Prod.ext (by rw [hc, mul_one]) rfl
    refine ⟨@Quiver.Path.cast (Γ.derivedGraph ψ hψ).V (Γ.derivedGraph ψ hψ).toQuiver
      (g, u) (g * Γ.pathGain ψ c, u) (g, u) (g, u) rfl htarget (Γ.liftPath hψ g c), ?_⟩
    rw [mapPath_cast_aux (Γ.derivedProj hψ).toPrefunctor]
    exact Γ.derivedProj_mapPath_liftPath hψ g c

/-- Vertex-potential switching `ψ ↦ Γ.switchGain ψ η` induces a canonical isomorphism of derived
covering graphs `(Γ.derivedGraph ψ hψ).Iso (Γ.derivedGraph (Γ.switchGain ψ η) (hψ.switchGain η))`,
acting by `(g, v) ↦ (g * η v, v)` on vertices and `(g, e) ↦ (g * η (Γ.src e), e)` on darts. -/
def derivedSwitchIso {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) (η : Γ.V → G) :
    (Γ.derivedGraph ψ hψ).Iso (Γ.derivedGraph (Γ.switchGain ψ η) (hψ.switchGain η)) where
  equivV :=
    { toFun := fun gv ↦ (gv.1 * η gv.2, gv.2)
      invFun := fun gv ↦ (gv.1 * (η gv.2)⁻¹, gv.2)
      left_inv := fun ⟨g, v⟩ ↦ by simp [mul_assoc]
      right_inv := fun ⟨g, v⟩ ↦ by simp [mul_assoc] }
  equivE :=
    { toFun := fun ge ↦ (ge.1 * η (Γ.src ge.2), ge.2)
      invFun := fun ge ↦ (ge.1 * (η (Γ.src ge.2))⁻¹, ge.2)
      left_inv := fun ⟨g, e⟩ ↦ by simp [mul_assoc]
      right_inv := fun ⟨g, e⟩ ↦ by simp [mul_assoc] }
  map_src := fun _ ↦ rfl
  map_rev := fun ⟨g, e⟩ ↦ by
    refine Prod.ext ?_ rfl
    change g * ψ e * η (Γ.src (Γ.rev e)) = g * η (Γ.src e) * Γ.switchGain ψ η e
    rw [Γ.src_rev, switchGain_apply]
    group

/-- Evaluation of the vertex equivalence of `Γ.derivedSwitchIso hψ η` at `(g, v)`. -/
@[simp, grind =]
theorem derivedSwitchIso_equivV_apply {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (η : Γ.V → G) (gv : G × Γ.V) :
    (Γ.derivedSwitchIso hψ η).equivV gv = (gv.1 * η gv.2, gv.2) := rfl

/-- Evaluation of the dart equivalence of `Γ.derivedSwitchIso hψ η` at `(g, e)`. -/
@[simp, grind =]
theorem derivedSwitchIso_equivE_apply {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (η : Γ.V → G) (ge : G × Γ.E) :
    (Γ.derivedSwitchIso hψ η).equivE ge = (ge.1 * η (Γ.src ge.2), ge.2) := rfl

/-- Evaluation of the inverse vertex equivalence of `Γ.derivedSwitchIso hψ η` at `(g, v)`. -/
@[simp, grind =]
theorem derivedSwitchIso_equivV_symm_apply {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (η : Γ.V → G) (gv : G × Γ.V) :
    (Γ.derivedSwitchIso hψ η).equivV.symm gv = (gv.1 * (η gv.2)⁻¹, gv.2) := rfl

/-- Evaluation of the inverse dart equivalence of `Γ.derivedSwitchIso hψ η` at `(g, e)`. -/
@[simp, grind =]
theorem derivedSwitchIso_equivE_symm_apply {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (η : Γ.V → G) (ge : G × Γ.E) :
    (Γ.derivedSwitchIso hψ η).equivE.symm ge = (ge.1 * (η (Γ.src ge.2))⁻¹, ge.2) := rfl

/-- The switching isomorphism `derivedSwitchIso` commutes with the covering projections to `Γ`. -/
@[simp, grind =]
theorem derivedProj_comp_derivedSwitchIso {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (η : Γ.V → G) :
    Hom.comp (Γ.derivedProj (hψ.switchGain η)) (Γ.derivedSwitchIso hψ η).toHom =
      Γ.derivedProj hψ := by
  apply Hom.ext
  · ext gv
    rw [Hom.comp_mapV, Function.comp_apply, Iso.toHom_mapV, derivedProj_mapV,
      derivedSwitchIso_equivV_apply, derivedProj_mapV]
  · ext ge
    rw [Hom.comp_mapE, Function.comp_apply, Iso.toHom_mapE, derivedProj_mapE,
      derivedSwitchIso_equivE_apply, derivedProj_mapE]

/-- `G`-equivariance of `derivedSwitchIso` on vertices under the left deck action. -/
theorem derivedSwitchIso_equivV_deck {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (η : Γ.V → G) (h : G) (gv : (Γ.derivedGraph ψ hψ).V) :
    (Γ.derivedSwitchIso hψ η).equivV ((Γ.derivedDeckHom hψ h) • gv) =
      (Γ.derivedDeckHom (hψ.switchGain η) h) • (Γ.derivedSwitchIso hψ η).equivV gv := by
  rw [derivedDeckHom_smul_vertex, derivedDeckHom_smul_vertex]
  exact Prod.ext (mul_assoc h gv.1 (η gv.2)) rfl

/-- `G`-equivariance of `derivedSwitchIso` on darts under the left deck action. -/
theorem derivedSwitchIso_equivE_deck {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (η : Γ.V → G) (h : G) (ge : (Γ.derivedGraph ψ hψ).E) :
    (Γ.derivedSwitchIso hψ η).equivE ((Γ.derivedDeckHom hψ h) • ge) =
      (Γ.derivedDeckHom (hψ.switchGain η) h) • (Γ.derivedSwitchIso hψ η).equivE ge := by
  rw [derivedDeckHom_smul_dart, derivedDeckHom_smul_dart]
  exact Prod.ext (mul_assoc h ge.1 (η (Γ.src ge.2))) rfl

end DerivedCovering

/-! ### Non-vacuity and separation witnesses on `SerreGraph.segment` and `SerreGraph.rose Unit` -/

section Witnesses

/-- Non-trivial `ℤˣ`-gain assignment on `SerreGraph.segment` assigning `-1` to both opposite darts
of the single geometric edge. -/
def segmentSignGain : segment.E → ℤˣ :=
  fun _ ↦ -1

/-- Evaluation of `TauCeti.SerreGraph.segmentSignGain` at any dart of `SerreGraph.segment`. -/
@[simp, grind =]
theorem segmentSignGain_apply (e : segment.E) : segmentSignGain e = -1 := rfl

/-- `segmentSignGain` is a valid `ℤˣ`-gain assignment because `(-1)⁻¹ = -1` in `ℤˣ`. -/
theorem isGainAssignment_segmentSignGain : segment.IsGainAssignment segmentSignGain := by
  intro e
  rw [segmentSignGain_apply, segmentSignGain_apply]
  decide

/-- `segmentSignGain` is distinct from the trivial gain assignment `1`. -/
theorem segmentSignGain_ne_one : segmentSignGain ≠ 1 := by
  intro h
  have htrue : (-1 : ℤˣ) = 1 := congrFun h true
  revert htrue
  decide

/-- `segmentSignGain` is globally balanced on `SerreGraph.segment` because `segment` is a tree. -/
theorem isBalanced_segmentSignGain : segment.IsBalanced segmentSignGain :=
  isGainAssignment_segmentSignGain.isBalanced_of_isAcyclic segment_isTree.isAcyclic

/-- Witness on `SerreGraph.segment` with `ℤˣ` exhibiting a non-trivial (`ψ ≠ 1`) gain assignment
that is nevertheless globally balanced. -/
theorem exists_nontrivial_isBalanced_segment :
    ∃ ψ : segment.E → ℤˣ, ψ ≠ 1 ∧ segment.IsGainAssignment ψ ∧ segment.IsBalanced ψ :=
  ⟨segmentSignGain, segmentSignGain_ne_one, isGainAssignment_segmentSignGain,
    isBalanced_segmentSignGain⟩

/-- `ℤˣ`-gain assignment on the one-petal rose `SerreGraph.rose Unit` assigning `-1` to both
directions of the petal loop. -/
def roseSignGain : (rose Unit).E → ℤˣ :=
  fun _ ↦ -1

/-- Evaluation of `TauCeti.SerreGraph.roseSignGain` at any dart of `SerreGraph.rose Unit`. -/
@[simp, grind =]
theorem roseSignGain_apply (e : (rose Unit).E) : roseSignGain e = -1 := rfl

/-- `roseSignGain` is a valid `ℤˣ`-gain assignment on `SerreGraph.rose Unit`. -/
theorem isGainAssignment_roseSignGain : (rose Unit).IsGainAssignment roseSignGain := by
  intro e
  rw [roseSignGain_apply, roseSignGain_apply]
  decide

/-- `roseSignGain` is not globally balanced on `SerreGraph.rose Unit`: the petal loop `rosePetal ()`
has path gain `-1 ≠ 1`. -/
theorem not_isBalanced_roseSignGain : ¬ (rose Unit).IsBalanced roseSignGain := by
  rw [isBalanced_iff_forall_closed_path]
  intro h
  let d : @Quiver.Hom (rose Unit).V (rose Unit).toQuiver PUnit.unit PUnit.unit :=
    (rose Unit).dart (((), true) : (rose Unit).E)
  have hpetal := h PUnit.unit d.toPath
  rw [(rose Unit).pathGain_toPath roseSignGain d, roseSignGain_apply] at hpetal
  revert hpetal
  decide

/-- Witness on `SerreGraph.rose Unit` with `ℤˣ` exhibiting a valid gain assignment that is not
globally balanced. -/
theorem exists_not_isBalanced_rose :
    ∃ ψ : (rose Unit).E → ℤˣ,
      (rose Unit).IsGainAssignment ψ ∧ ¬ (rose Unit).IsBalanced ψ :=
  ⟨roseSignGain, isGainAssignment_roseSignGain, not_isBalanced_roseSignGain⟩

end Witnesses

end TauCeti.SerreGraph

module

public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.Ramsey.CanonicalRamsey.ErdosRado
public import PaperLib.Combinatorics.Ramsey.WalkRamsey.Basic

import Mathlib.Data.Fintype.Sort

/-!
# Walk-Ramsey Numbers for Transitive and General Tournaments

This module develops the extremal theory of walk-Ramsey numbers for edge-colored tournaments,
building on `PaperLib.Combinatorics.Ramsey.WalkRamsey.Basic` and
`PaperLib.Combinatorics.Ramsey.CanonicalRamsey.ErdosRado`:

1. **Transitive walk–path equivalence**: in any loopless transitive digraph, every directed walk is
   automatically a simple path (`PaperLib.Digraph.arrowWalk_isPath_of_isTrans`), equating walk and
   path flashes and rainbows (`PaperLib.Digraph.hasFlash_iff_hasPathFlash_of_isTrans`,
   `PaperLib.Digraph.hasRainbow_iff_hasPathRainbow_of_isTrans`).
2. **Walk-Ramsey predicates, uniform counting, finiteness, and canonical Ramsey bridge**:
   `PaperLib.Digraph.IsTransitiveWalkRamsey` and `PaperLib.Digraph.IsTournamentWalkRamsey`, their
   universe-polymorphic finite-type characterizations
   (`PaperLib.Digraph.isTransitiveWalkRamsey_iff_forall_type`,
   `PaperLib.Digraph.isTournamentWalkRamsey_iff_forall_type`), the elementary flash-potential
   counting bound `PaperLib.Digraph.card_le_pow_two_mul_of_not_hasFlash`, finiteness
   (`PaperLib.Digraph.exists_isTournamentWalkRamsey`,
   `PaperLib.Digraph.exists_isTransitiveWalkRamsey`), and the Erdős–Rado canonical Ramsey bridge
   (`PaperLib.Digraph.isTransitiveWalkRamsey_of_erdosRadoGraph_le`).
3. **Canonical walk-Ramsey numbers `f(l, k)` and `t(l, k)`**:
   `PaperLib.Digraph.transitiveWalkRamseyNumber` and `PaperLib.Digraph.tournamentWalkRamseyNumber`,
   their threshold equivalences, monotonicity, tournament transitivity forcing without `2`-rainbows
   (`PaperLib.Digraph.isTrans_of_not_hasFlash_not_hasRainbow_two`), and exact values for `l ≤ 1`
   and `k ≤ 2`.
4. **Lefmann–Rödl–Thomas lower bound and exact `f(2, k)` evaluation**:
   lexicographic cube coloring giving `l ^ (k - 1) ≤ f(l, k) ≤ t(l, k)`
   (`PaperLib.Digraph.pow_le_transitiveWalkRamseyNumber`,
   `PaperLib.Digraph.pow_le_tournamentWalkRamseyNumber`), minimum-vertex rainbow forcing for
   `l = 2` (`PaperLib.Digraph.hasRainbowAt_min_of_not_hasFlash_two`), and
   `f(2, k) = 2 ^ (k - 1)` (`PaperLib.Digraph.transitiveWalkRamseyNumber_two_left`).
5. **Canonical open conjectures and `[Nontrivial]` witnesses**:
   `PaperLib.Digraph.LefmannRodlThomasConjecture`,
   `PaperLib.Digraph.TournamentWalkRamseyConjecture`, and
   `PaperLib.Digraph.TournamentPathRamseyConjecture`, with universe-polymorphic equivalences,
   conditional implications under standard Lean axioms, and concrete separation witnesses.

## Main declarations

- Transitive walk–path equivalence: `PaperLib.Digraph.adj_of_arrowWalk_length_pos`,
  `PaperLib.Digraph.arrowWalk_isPath_of_isTrans`,
  `PaperLib.Digraph.hasFlash_iff_hasPathFlash_of_isTrans`,
  `PaperLib.Digraph.hasRainbow_iff_hasPathRainbow_of_isTrans`,
  `PaperLib.Digraph.hasFlash_ofLinearOrder_iff_hasPathFlash`,
  `PaperLib.Digraph.hasRainbow_ofLinearOrder_iff_hasPathRainbow`
- Walk-Ramsey predicates, counting & finiteness: `PaperLib.Digraph.IsTransitiveWalkRamsey`,
  `PaperLib.Digraph.IsTournamentWalkRamsey`,
  `PaperLib.Digraph.isTransitiveWalkRamsey_iff_forall_type`,
  `PaperLib.Digraph.isTournamentWalkRamsey_iff_forall_type`,
  `PaperLib.Digraph.card_le_pow_two_mul_of_not_hasFlash`,
  `PaperLib.Digraph.exists_isTournamentWalkRamsey`,
  `PaperLib.Digraph.exists_isTransitiveWalkRamsey`,
  `PaperLib.Digraph.isTransitiveWalkRamsey_of_erdosRadoGraph_le`
- Walk-Ramsey numbers & exact base values: `PaperLib.Digraph.transitiveWalkRamseyNumber`,
  `PaperLib.Digraph.tournamentWalkRamseyNumber`,
  `PaperLib.Digraph.transitiveWalkRamseyNumber_lt_iff`,
  `PaperLib.Digraph.tournamentWalkRamseyNumber_lt_iff`,
  `PaperLib.Digraph.transitiveWalkRamseyNumber_lt_erdosRadoGraph`,
  `PaperLib.Digraph.card_le_transitiveWalkRamseyNumber_of_not_hasFlash_not_hasRainbow`,
  `PaperLib.Digraph.card_le_tournamentWalkRamseyNumber_of_not_hasFlash_not_hasRainbow`,
  `PaperLib.Digraph.isTrans_of_not_hasFlash_not_hasRainbow_two`,
  `PaperLib.Digraph.transitiveWalkRamseyNumber_two_right`,
  `PaperLib.Digraph.tournamentWalkRamseyNumber_two_right`
- Lefmann–Rödl–Thomas lower bound & `f(2, k)`: `PaperLib.Digraph.pow_le_transitiveWalkRamseyNumber`,
  `PaperLib.Digraph.pow_le_tournamentWalkRamseyNumber`,
  `PaperLib.Digraph.hasRainbowAt_min_of_not_hasFlash_two`,
  `PaperLib.Digraph.transitiveWalkRamseyNumber_two_left`
- Open conjectures & witnesses: `PaperLib.Digraph.LefmannRodlThomasConjecture`,
  `PaperLib.Digraph.TournamentWalkRamseyConjecture`,
  `PaperLib.Digraph.TournamentPathRamseyConjecture`,
  `PaperLib.Digraph.tournamentPathRamseyConjecture_iff_forall_type`,
  `PaperLib.Digraph.tournamentWalkRamseyConjecture_of_tournamentPathRamseyConjecture`,
  `PaperLib.Digraph.lefmannRodlThomasConjecture_of_tournamentWalkRamseyConjecture`

## References

* António Girão, Freddie Illingworth, Lukas Michel, Michael Savery, Alex Scott, *Flashes and
  rainbows in tournaments*, arXiv:2305.13422 (2023) (source licensed under CC BY 4.0).
-/

public section

open TauCeti _root_.Digraph

namespace PaperLib.Digraph

/-! ### 1. Transitive Walk–Path Equivalence -/

section TransitivePath
variable {V κ : Type*}

/-- In a transitive digraph, the endpoints of every directed walk of positive length are adjacent.
-/
theorem adj_of_arrowWalk_length_pos {D : Digraph V} (htrans : IsTrans V D.Adj) {s t : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) (hpos : 0 < w.length) : D.Adj s t := by
  induction w with
  | nil => simp at hpos
  | @cons x y p e ih =>
    cases p with
    | nil => exact e.down
    | cons q e' => exact htrans.trans _ _ _ (ih (by simp)) e.down

private lemma adj_of_mem_vertices_of_adj {D : Digraph V} (htrans : IsTrans V D.Adj) {s t : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) :
    ∀ {y a : V}, a ∈ w.vertices → D.Adj t y → D.Adj a y := by
  induction w with
  | nil =>
    intro y a ha hty
    have has : a = s := by simpa using ha
    exact has ▸ hty
  | @cons x z p e ih =>
    intro y a ha hzy
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at ha
    rcases ha with hp | rfl
    · exact htrans.trans _ _ _ (ih hp e.down) hzy
    · exact hzy

/-- Every directed walk in a loopless transitive digraph is a simple directed path. -/
theorem arrowWalk_isPath_of_isTrans {D : Digraph V} (hloop : D.IsLoopless)
    (htrans : IsTrans V D.Adj) {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t) : w.IsPath := by
  rw [TauCeti.ArrowWalk.isPath_def]
  induction w with
  | nil => simp
  | @cons x y p e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.nodup_append]
    refine ⟨ih, List.nodup_singleton y, fun a ha b hb heq ↦ ?_⟩
    rw [List.mem_singleton] at hb
    subst hb; subst heq
    exact hloop.not_adj_self a (adj_of_mem_vertices_of_adj htrans p ha e.down)

/-- In a loopless transitive digraph, walk flashes and simple-path flashes coincide. -/
theorem hasFlash_iff_hasPathFlash_of_isTrans {D : Digraph V} (hloop : D.IsLoopless)
    (htrans : IsTrans V D.Adj) (c : TauCeti.Assignment D.AdjHom κ) (l : ℕ) :
    HasFlash D c l ↔ HasPathFlash D c l :=
  ⟨fun ⟨s, t, w, hlen, hw⟩ ↦ ⟨s, t, w, arrowWalk_isPath_of_isTrans hloop htrans w, hlen, hw⟩,
    HasFlash.of_hasPathFlash⟩

/-- In a loopless transitive digraph, rainbow walks and simple rainbow paths coincide. -/
theorem hasRainbow_iff_hasPathRainbow_of_isTrans {D : Digraph V} (hloop : D.IsLoopless)
    (htrans : IsTrans V D.Adj) (c : TauCeti.Assignment D.AdjHom κ) (k : ℕ) :
    HasRainbow D c k ↔ HasPathRainbow D c k :=
  ⟨fun ⟨s, t, w, hlen, hw⟩ ↦ ⟨s, t, w, arrowWalk_isPath_of_isTrans hloop htrans w, hlen, hw⟩,
    HasRainbow.of_hasPathRainbow⟩

/-- In the linear-order tournament `ofLinearOrder ord`, walk flashes and path flashes coincide. -/
theorem hasFlash_ofLinearOrder_iff_hasPathFlash (ord : LinearOrder V)
    (c : TauCeti.Assignment (ofLinearOrder ord).AdjHom κ) (l : ℕ) :
    HasFlash (ofLinearOrder ord) c l ↔ HasPathFlash (ofLinearOrder ord) c l :=
  hasFlash_iff_hasPathFlash_of_isTrans (isTournament_ofLinearOrder ord).isLoopless
    (isTrans_ofLinearOrder ord) c l

/-- In the linear-order tournament `ofLinearOrder ord`, rainbow walks and rainbow paths coincide. -/
theorem hasRainbow_ofLinearOrder_iff_hasPathRainbow (ord : LinearOrder V)
    (c : TauCeti.Assignment (ofLinearOrder ord).AdjHom κ) (k : ℕ) :
    HasRainbow (ofLinearOrder ord) c k ↔ HasPathRainbow (ofLinearOrder ord) c k :=
  hasRainbow_iff_hasPathRainbow_of_isTrans (isTournament_ofLinearOrder ord).isLoopless
    (isTrans_ofLinearOrder ord) c k

end TransitivePath

/-! ### 2. Walk-Ramsey Predicates, Uniform Counting, Finiteness, and Canonical Ramsey Bridge -/

section PredicatesAndFiniteness

/-- `IsTransitiveWalkRamsey n l k` asserts that every `ℕ`-coloring of the canonical transitive
tournament on `Fin n` contains an `l`-flash or a `k`-rainbow. -/
@[expose] def IsTransitiveWalkRamsey (n l k : ℕ) : Prop :=
  ∀ c : TauCeti.Assignment (ofLinearOrder (inferInstance : LinearOrder (Fin n))).AdjHom ℕ,
    HasFlash (ofLinearOrder (inferInstance : LinearOrder (Fin n))) c l ∨
      HasRainbow (ofLinearOrder (inferInstance : LinearOrder (Fin n))) c k

lemma isTransitiveWalkRamsey_def (n l k : ℕ) :
    IsTransitiveWalkRamsey n l k =
      (∀ c : TauCeti.Assignment (ofLinearOrder (inferInstance : LinearOrder (Fin n))).AdjHom ℕ,
        HasFlash (ofLinearOrder (inferInstance : LinearOrder (Fin n))) c l ∨
          HasRainbow (ofLinearOrder (inferInstance : LinearOrder (Fin n))) c k) := rfl

@[grind =] theorem isTransitiveWalkRamsey_iff {n l k : ℕ} :
    IsTransitiveWalkRamsey n l k ↔
      ∀ c : TauCeti.Assignment (ofLinearOrder (inferInstance : LinearOrder (Fin n))).AdjHom ℕ,
        HasFlash (ofLinearOrder (inferInstance : LinearOrder (Fin n))) c l ∨
          HasRainbow (ofLinearOrder (inferInstance : LinearOrder (Fin n))) c k := .rfl

/-- `IsTournamentWalkRamsey n l k` asserts that every `ℕ`-coloring of every tournament on `Fin n`
contains an `l`-flash or a `k`-rainbow. -/
@[expose] def IsTournamentWalkRamsey (n l k : ℕ) : Prop :=
  ∀ (T : Digraph (Fin n)), T.IsTournament →
    ∀ c : TauCeti.Assignment T.AdjHom ℕ, HasFlash T c l ∨ HasRainbow T c k

lemma isTournamentWalkRamsey_def (n l k : ℕ) :
    IsTournamentWalkRamsey n l k =
      (∀ (T : Digraph (Fin n)), T.IsTournament →
        ∀ c : TauCeti.Assignment T.AdjHom ℕ, HasFlash T c l ∨ HasRainbow T c k) := rfl

@[grind =] theorem isTournamentWalkRamsey_iff {n l k : ℕ} :
    IsTournamentWalkRamsey n l k ↔
      ∀ (T : Digraph (Fin n)), T.IsTournament →
        ∀ c : TauCeti.Assignment T.AdjHom ℕ, HasFlash T c l ∨ HasRainbow T c k := .rfl

/-- The general tournament walk-Ramsey property implies the transitive one. -/
theorem IsTournamentWalkRamsey.isTransitiveWalkRamsey {n l k : ℕ}
    (h : IsTournamentWalkRamsey n l k) : IsTransitiveWalkRamsey n l k :=
  fun c ↦ h _ (isTournament_ofLinearOrder _) c

private noncomputable def isoInduceRangeOfInjective {V W : Type*} (D : Digraph W) {f : V → W}
    (hf : Function.Injective f) :
    (⟨fun u v ↦ D.Adj (f u) (f v)⟩ : Digraph V).Iso (D.induce (Set.range f)) where
  toEquiv := Equiv.ofInjective f hf
  map_rel_iff' := by
    intro u v
    simp [Equiv.ofInjective_apply]

/-- `IsTransitiveWalkRamsey` is monotone in the vertex count `n`. -/
theorem IsTransitiveWalkRamsey.mono_left {n m l k : ℕ} (hnm : n ≤ m)
    (h : IsTransitiveWalkRamsey n l k) : IsTransitiveWalkRamsey m l k := by
  intro c
  let f : Fin n → Fin m := Fin.castLE hnm
  let φ : (ofLinearOrder (inferInstance : LinearOrder (Fin n))).Iso
      ((ofLinearOrder (inferInstance : LinearOrder (Fin m))).induce (Set.range f)) :=
    { toEquiv := Equiv.ofInjective f (Fin.castLE_injective hnm)
      map_rel_iff' := by
        intro u v
        simp [Equiv.ofInjective_apply, f] }
  rcases h (Iso.pullbackAssignment φ (Assignment.induce c (Set.range f))) with hF | hR
  · exact Or.inl (HasFlash.of_induce ((Iso.hasFlash_iff φ _ l).mp hF))
  · exact Or.inr (HasRainbow.of_induce ((Iso.hasRainbow_iff φ _ k).mp hR))

/-- `IsTournamentWalkRamsey` is monotone in the vertex count `n`. -/
theorem IsTournamentWalkRamsey.mono_left {n m l k : ℕ} (hnm : n ≤ m)
    (h : IsTournamentWalkRamsey n l k) : IsTournamentWalkRamsey m l k := by
  intro T hT c
  let f : Fin n → Fin m := Fin.castLE hnm
  let T' : Digraph (Fin n) := ⟨fun u v ↦ T.Adj (f u) (f v)⟩
  let φ : T'.Iso (T.induce (Set.range f)) :=
    isoInduceRangeOfInjective T (Fin.castLE_injective hnm)
  have hT' : T'.IsTournament := φ.isTournament_iff.mpr (hT.induce (Set.range f))
  rcases h T' hT' (Iso.pullbackAssignment φ (Assignment.induce c (Set.range f))) with hF | hR
  · exact Or.inl (HasFlash.of_induce ((Iso.hasFlash_iff φ _ l).mp hF))
  · exact Or.inr (HasRainbow.of_induce ((Iso.hasRainbow_iff φ _ k).mp hR))

/-- `IsTransitiveWalkRamsey` is anti-monotone in `l` and `k`. -/
theorem IsTransitiveWalkRamsey.anti_right {n l l' k k' : ℕ} (hl : l' ≤ l) (hk : k' ≤ k)
    (h : IsTransitiveWalkRamsey n l k) : IsTransitiveWalkRamsey n l' k' :=
  fun c ↦ (h c).imp (HasFlash.of_le hl) (HasRainbow.of_le hk)

/-- `IsTournamentWalkRamsey` is anti-monotone in `l` and `k`. -/
theorem IsTournamentWalkRamsey.anti_right {n l l' k k' : ℕ} (hl : l' ≤ l) (hk : k' ≤ k)
    (h : IsTournamentWalkRamsey n l k) : IsTournamentWalkRamsey n l' k' :=
  fun T hT c ↦ (h T hT c).imp (HasFlash.of_le hl) (HasRainbow.of_le hk)

private lemma isWalkFlash_assignment_map_iff {V κ κ' : Type*} {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) {φ : κ → κ'} (hφ : Function.Injective φ) {s t : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) : IsWalkFlash (c.map φ) w ↔ IsWalkFlash c w := by
  simp only [isWalkFlash_iff, walkColors_assignment_map, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ hφ.eq_iff

private lemma hasFlash_assignment_map_iff {V κ κ' : Type*} {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) {φ : κ → κ'} (hφ : Function.Injective φ) (l : ℕ) :
    HasFlash D (c.map φ) l ↔ HasFlash D c l :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun w ↦
    and_congr_right fun _ ↦ isWalkFlash_assignment_map_iff c hφ w

private lemma hasRainbow_assignment_map_iff {V κ κ' : Type*} {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) {φ : κ → κ'} (hφ : Function.Injective φ) (k : ℕ) :
    HasRainbow D (c.map φ) k ↔ HasRainbow D c k :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun w ↦
    and_congr_right fun _ ↦ isWalkRainbow_assignment_map_iff c hφ w

private def isoULift.{u} {V : Type*} (D : Digraph V) :
    (⟨fun u v : ULift.{u} V ↦ D.Adj u.down v.down⟩ : Digraph (ULift.{u} V)).Iso D where
  toEquiv := Equiv.ulift
  map_rel_iff' := .rfl

/-- Universe-polymorphic characterization of `IsTransitiveWalkRamsey n l k` over all finite vertex
types `V : Type u` of cardinality `n` and arbitrary color palettes `κ : Type v`. -/
theorem isTransitiveWalkRamsey_iff_forall_type.{u, v} {n l k : ℕ} :
    IsTransitiveWalkRamsey n l k ↔
      ∀ (V : Type u) (κ : Type v) [Fintype V], Fintype.card V = n →
        ∀ (T : Digraph V), T.IsTournament → IsTrans V T.Adj →
          ∀ c : TauCeti.Assignment T.AdjHom κ, HasFlash T c l ∨ HasRainbow T c k := by
  constructor
  · intro h V κ _ hcard T hT htrans c
    obtain ⟨c₀, -, hF₀, hR₀, -, -, -, -, -, -⟩ := exists_nat_assignment_iff c
    let ord : LinearOrder V := transitiveTournamentEquivLinearOrder V ⟨T, hT, htrans⟩
    let e : Fin n ≃o V := @monoEquivOfFin V _ ord n hcard
    let φ : (ofLinearOrder (inferInstance : LinearOrder (Fin n))).Iso T :=
      { toEquiv := e.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          change T.Adj (e a) (e b) ↔ a < b
          exact (transitiveTournamentEquivLinearOrder_lt ⟨T, hT, htrans⟩ (e a) (e b)).symm.trans
            e.lt_iff_lt }
    rcases h (Iso.pullbackAssignment φ c₀) with hF | hR
    · exact Or.inl ((hF₀ l).mp ((Iso.hasFlash_iff φ c₀ l).mp hF))
    · exact Or.inr ((hR₀ k).mp ((Iso.hasRainbow_iff φ c₀ k).mp hR))
  · intro h c
    let D := ofLinearOrder (inferInstance : LinearOrder (Fin n))
    let Tu : Digraph (ULift.{u} (Fin n)) := ⟨fun x y ↦ D.Adj x.down y.down⟩
    let φ : Tu.Iso D := isoULift D
    have hTu : Tu.IsTournament := φ.isTournament_iff.mpr (isTournament_ofLinearOrder _)
    have htrans : IsTrans (ULift.{u} (Fin n)) Tu.Adj :=
      ⟨fun _ _ _ h₁ h₂ ↦ (isTrans_ofLinearOrder _).trans _ _ _ h₁ h₂⟩
    let cu : TauCeti.Assignment Tu.AdjHom (ULift.{v} ℕ) := (Iso.pullbackAssignment φ c).map ULift.up
    rcases h (ULift.{u} (Fin n)) (ULift.{v} ℕ) (by simp) Tu hTu htrans cu with hF | hR
    · exact Or.inl ((Iso.hasFlash_iff φ c l).mp
        ((hasFlash_assignment_map_iff _ ULift.up_injective l).mp hF))
    · exact Or.inr ((Iso.hasRainbow_iff φ c k).mp
        ((hasRainbow_assignment_map_iff _ ULift.up_injective k).mp hR))

/-- Universe-polymorphic characterization of `IsTournamentWalkRamsey n l k` over all finite vertex
types `V : Type u` of cardinality `n` and arbitrary color palettes `κ : Type v`. -/
theorem isTournamentWalkRamsey_iff_forall_type.{u, v} {n l k : ℕ} :
    IsTournamentWalkRamsey n l k ↔
      ∀ (V : Type u) (κ : Type v) [Fintype V], Fintype.card V = n →
        ∀ (T : Digraph V), T.IsTournament →
          ∀ c : TauCeti.Assignment T.AdjHom κ, HasFlash T c l ∨ HasRainbow T c k := by
  constructor
  · intro h V κ _ hcard T hT c
    obtain ⟨c₀, -, hF₀, hR₀, -, -, -, -, -, -⟩ := exists_nat_assignment_iff c
    let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    let T' : Digraph (Fin n) := ⟨fun a b ↦ T.Adj (e a) (e b)⟩
    let φ : T'.Iso T := { toEquiv := e, map_rel_iff' := .rfl }
    have hT' : T'.IsTournament := φ.isTournament_iff.mpr hT
    rcases h T' hT' (Iso.pullbackAssignment φ c₀) with hF | hR
    · exact Or.inl ((hF₀ l).mp ((Iso.hasFlash_iff φ c₀ l).mp hF))
    · exact Or.inr ((hR₀ k).mp ((Iso.hasRainbow_iff φ c₀ k).mp hR))
  · intro h T hT c
    let Tu : Digraph (ULift.{u} (Fin n)) := ⟨fun x y ↦ T.Adj x.down y.down⟩
    let φ : Tu.Iso T := isoULift T
    have hTu : Tu.IsTournament := φ.isTournament_iff.mpr hT
    let cu : TauCeti.Assignment Tu.AdjHom (ULift.{v} ℕ) := (Iso.pullbackAssignment φ c).map ULift.up
    rcases h (ULift.{u} (Fin n)) (ULift.{v} ℕ) (by simp) Tu hTu cu with hF | hR
    · exact Or.inl ((Iso.hasFlash_iff φ c l).mp
        ((hasFlash_assignment_map_iff _ ULift.up_injective l).mp hF))
    · exact Or.inr ((Iso.hasRainbow_iff φ c k).mp
        ((hasRainbow_assignment_map_iff _ ULift.up_injective k).mp hR))

/-- **Uniform flash-potential counting bound**: in a finite tournament `T` colored without an
`l`-flash (`1 ≤ l`), if every vertex sees at most `d` incoming colors and at most `d` outgoing
colors, then `Fintype.card V ≤ l ^ (2 * d)`. -/
theorem card_le_pow_two_mul_of_not_hasFlash {V κ : Type*} [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {l d : ℕ} (hl : 1 ≤ l) {c : TauCeti.Assignment T.AdjHom κ}
    (hno : ¬ HasFlash T c l)
    (hdeg : ∀ v : V, (inColorSet T c v).ncard ≤ d ∧ (outColorSet T c v).ncard ≤ d) :
    Fintype.card V ≤ l ^ (2 * d) := by
  rcases eq_or_lt_of_le hl with rfl | hl1
  · simp only [one_pow]
    refine Fintype.card_le_one_iff.mpr fun u v ↦ ?_
    by_contra huv
    rcases hT.adj_or_adj huv with h | h
    · exact hno ⟨u, v, (TauCeti.ArrowWalk.nil u).cons ⟨h⟩, rfl, isWalkFlash_singleton c _⟩
    · exact hno ⟨v, u, (TauCeti.ArrowWalk.nil v).cons ⟨h⟩, rfl, isWalkFlash_singleton c _⟩
  · classical
    have hl2 : 2 ≤ l := hl1
    have hl0 : 0 < l := by omega
    let C : Finset κ := Finset.univ.biUnion fun v : V ↦ (incidentColorSet_finite T c v).toFinset
    have hmemC : ∀ (v : V) {a : κ}, a ∈ incidentColorSet T c v → a ∈ C := fun v {a} ha ↦
      Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, (Set.Finite.mem_toFinset _).mpr ha⟩
    let I : V → Finset C := fun v ↦
      Finset.univ.filter fun a : C ↦ a.val ∈ incidentColorSet T c v
    let A : V → Finset (C → Fin l) := fun v ↦
      Finset.univ.filter fun f : C → Fin l ↦ ∀ a ∈ I v, (f a).val = flashPotential T c l a.val v
    have hI_le : ∀ v : V, (I v).card ≤ 2 * d := by
      intro v
      have hcard_eq : (I v).card = (incidentColorSet T c v).ncard := by
        rw [← Set.ncard_coe_finset]
        have himg : Subtype.val '' ((I v : Finset C) : Set C) = incidentColorSet T c v := by
          ext a
          simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and, I]
          exact ⟨fun ⟨_, hb, hba⟩ ↦ hba ▸ hb, fun ha ↦ ⟨⟨a, hmemC v ha⟩, ha, rfl⟩⟩
        rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
      rw [hcard_eq, incidentColorSet_def]
      calc (inColorSet T c v ∪ outColorSet T c v).ncard
          ≤ (inColorSet T c v).ncard + (outColorSet T c v).ncard :=
            Set.ncard_union_le _ _
        _ ≤ d + d := Nat.add_le_add (hdeg v).1 (hdeg v).2
        _ = 2 * d := by omega
    have hA_card : ∀ v : V, (A v).card = l ^ (C.card - (I v).card) := by
      intro v
      let e : {f : C → Fin l // f ∈ A v} ≃ ({a : C // a ∉ I v} → Fin l) :=
        { toFun := fun f a ↦ f.val a.val
          invFun := fun g ↦
            ⟨fun a ↦ if ha : a ∈ I v then
                ⟨flashPotential T c l a.val v, flashPotential_lt c hl0 a.val v⟩
              else g ⟨a, ha⟩, by
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
              intro a ha; simp [ha]⟩
          left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| funext fun a ↦ by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hf
            by_cases ha : a ∈ I v
            · simp only [ha, ↓reduceDIte]; exact Fin.ext (hf a ha).symm
            · simp [ha]
          right_inv := fun g ↦ funext fun ⟨a, ha⟩ ↦ by simp [ha] }
      have hcard_compl : Fintype.card {a : C // a ∉ I v} = C.card - (I v).card := by
        have hsub : Fintype.card {a : C // a ∉ I v} = (I v)ᶜ.card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr (Equiv.subtypeEquivRight fun a ↦ by simp)
        rw [hsub, Finset.card_compl, Fintype.card_coe]
      calc (A v).card = Fintype.card {f : C → Fin l // f ∈ A v} := (Fintype.card_coe (A v)).symm
        _ = Fintype.card ({a : C // a ∉ I v} → Fin l) := Fintype.card_congr e
        _ = l ^ Fintype.card {a : C // a ∉ I v} := by simp
        _ = l ^ (C.card - (I v).card) := by rw [hcard_compl]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) A := by
      intro u _ v _ huv
      change Disjoint (A u) (A v)
      rw [Finset.disjoint_left]
      intro f hfu hfv
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hfu hfv
      rcases hT.adj_or_adj huv with h | h
      · let a : κ := c ⟨h⟩
        have hau : a ∈ incidentColorSet T c u := Or.inr ⟨v, h, rfl⟩
        have hav : a ∈ incidentColorSet T c v := Or.inl ⟨u, h, rfl⟩
        let a' : C := ⟨a, hmemC u hau⟩
        have h1 : (f a').val = flashPotential T c l a u :=
          hfu a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau⟩)
        have h2 : (f a').val = flashPotential T c l a v :=
          hfv a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav⟩)
        exact (flashPotential_lt_of_adj hl2 hno h rfl).ne (h1.symm.trans h2)
      · let a : κ := c ⟨h⟩
        have hav : a ∈ incidentColorSet T c v := Or.inr ⟨u, h, rfl⟩
        have hau : a ∈ incidentColorSet T c u := Or.inl ⟨v, h, rfl⟩
        let a' : C := ⟨a, hmemC v hav⟩
        have h1 : (f a').val = flashPotential T c l a u :=
          hfu a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau⟩)
        have h2 : (f a').val = flashPotential T c l a v :=
          hfv a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav⟩)
        exact (flashPotential_lt_of_adj hl2 hno h rfl).ne (h2.symm.trans h1)
    have hsum_le : ∑ v : V, (A v).card ≤ l ^ C.card := by
      calc ∑ v : V, (A v).card = (Finset.univ.biUnion A).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ Fintype.card (C → Fin l) := Finset.card_le_univ _
        _ = l ^ C.card := by simp
    have hterm : ∀ v : V, l ^ C.card ≤ (A v).card * l ^ (2 * d) := by
      intro v
      have hI_leC : (I v).card ≤ C.card := by
        simpa [Fintype.card_coe] using Finset.card_le_univ (I v)
      calc l ^ C.card = l ^ (C.card - (I v).card + (I v).card) := by
            rw [Nat.sub_add_cancel hI_leC]
        _ = l ^ (C.card - (I v).card) * l ^ (I v).card := pow_add l _ _
        _ ≤ l ^ (C.card - (I v).card) * l ^ (2 * d) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl0 (hI_le v))
        _ = (A v).card * l ^ (2 * d) := by rw [hA_card v]
    have hmul : Fintype.card V * l ^ C.card ≤ l ^ (2 * d) * l ^ C.card := by
      calc Fintype.card V * l ^ C.card = ∑ _v : V, l ^ C.card := by simp
        _ ≤ ∑ v : V, (A v).card * l ^ (2 * d) := Finset.sum_le_sum fun v _ ↦ hterm v
        _ = (∑ v : V, (A v).card) * l ^ (2 * d) := (Finset.sum_mul _ _ _).symm
        _ ≤ l ^ C.card * l ^ (2 * d) := Nat.mul_le_mul_right _ hsum_le
        _ = l ^ (2 * d) * l ^ C.card := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hl0)

/-- **Finiteness of tournament walk-Ramsey numbers**: for all `l, k : ℕ`, there exists `N` such
that every coloring of every tournament on `N + 1` vertices has an `l`-flash or a `k`-rainbow. -/
theorem exists_isTournamentWalkRamsey (l k : ℕ) :
    ∃ N : ℕ, IsTournamentWalkRamsey (N + 1) l k := by
  induction k with
  | zero =>
    exact ⟨0, fun T _ c ↦ Or.inr ((hasRainbow_zero_iff c).mpr inferInstance)⟩
  | succ k ih =>
    by_cases hl : l = 0
    · subst hl
      exact ⟨0, fun T _ c ↦ Or.inl ((hasFlash_zero_iff c).mpr inferInstance)⟩
    · have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl
      obtain ⟨N, hN⟩ := ih
      refine ⟨2 * N + l ^ (2 * k), fun T hT c ↦ ?_⟩
      classical
      by_contra hno
      push Not at hno
      obtain ⟨hnoF, hnoR⟩ := hno
      let R : Finset (Fin (2 * N + l ^ (2 * k) + 1)) :=
        Finset.univ.filter fun v ↦ ¬ HasRainbowEndingAt T c v k
      let S : Finset (Fin (2 * N + l ^ (2 * k) + 1)) :=
        Finset.univ.filter fun v ↦ ¬ HasRainbowAt T c v k
      let U : Finset (Fin (2 * N + l ^ (2 * k) + 1)) := (R ∪ S)ᶜ
      have hR_le : R.card ≤ N := by
        by_contra hlt
        obtain ⟨R', hR'sub, hR'card⟩ := Finset.exists_subset_card_eq (show N + 1 ≤ R.card by omega)
        let Rs : Set (Fin (2 * N + l ^ (2 * k) + 1)) := (R' : Set _)
        have hrec := (isTournamentWalkRamsey_iff_forall_type.mp hN)
          Rs ℕ (by simp [Rs, hR'card]) (T.induce Rs) (hT.induce Rs) (Assignment.induce c Rs)
        rcases hrec with hF | hR
        · exact hnoF (HasFlash.of_induce hF)
        · obtain ⟨t, ht⟩ := (hasRainbow_iff_exists_hasRainbowEndingAt _ k).mp hR
          exact (Finset.mem_filter.mp (hR'sub t.property)).2 (HasRainbowEndingAt.of_induce ht)
      have hS_le : S.card ≤ N := by
        by_contra hlt
        obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq (show N + 1 ≤ S.card by omega)
        let Ss : Set (Fin (2 * N + l ^ (2 * k) + 1)) := (S' : Set _)
        have hrec := (isTournamentWalkRamsey_iff_forall_type.mp hN)
          Ss ℕ (by simp [Ss, hS'card]) (T.induce Ss) (hT.induce Ss) (Assignment.induce c Ss)
        rcases hrec with hF | hR
        · exact hnoF (HasFlash.of_induce hF)
        · obtain ⟨s, hs⟩ := (hasRainbow_iff_exists_hasRainbowAt _ k).mp hR
          exact (Finset.mem_filter.mp (hS'sub s.property)).2 (HasRainbowAt.of_induce hs)
      have hU_le : U.card ≤ l ^ (2 * k) := by
        let Us : Set (Fin (2 * N + l ^ (2 * k) + 1)) := (U : Set _)
        have hnoFU : ¬ HasFlash (T.induce Us) (Assignment.induce c Us) l :=
          fun hF ↦ hnoF (HasFlash.of_induce hF)
        have hdegU : ∀ v : Us,
            (inColorSet (T.induce Us) (Assignment.induce c Us) v).ncard ≤ k ∧
            (outColorSet (T.induce Us) (Assignment.induce c Us) v).ncard ≤ k := by
          intro ⟨v, hv⟩
          have hv' : v ∉ R ∧ v ∉ S := by
            simpa [Us, U, Finset.mem_compl, Finset.mem_union] using hv
          have hend : HasRainbowEndingAt T c v k := by
            by_contra h; exact hv'.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          have hstart : HasRainbowAt T c v k := by
            by_contra h; exact hv'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          have hin := inColorSet_finite_and_ncard_le_of_hasRainbowAt hnoR (Nat.succ_pos k)
            (by simpa using hstart)
          have hout := outColorSet_finite_and_ncard_le_of_hasRainbowEndingAt hnoR (Nat.succ_pos k)
            (by simpa using hend)
          exact ⟨(Set.ncard_le_ncard (inColorSet_induce_subset c Us _) hin.1).trans hin.2,
            (Set.ncard_le_ncard (outColorSet_induce_subset c Us _) hout.1).trans hout.2⟩
        have hcard := card_le_pow_two_mul_of_not_hasFlash (hT.induce Us) hl1 hnoFU hdegU
        simpa [Us, Fintype.card_coe] using hcard
      have htot : (R ∪ S).card + U.card = 2 * N + l ^ (2 * k) + 1 := by
        rw [Finset.card_add_card_compl, Fintype.card_fin]
      have hunion : (R ∪ S).card ≤ R.card + S.card := Finset.card_union_le R S
      omega

/-- **Finiteness of transitive walk-Ramsey numbers**: for all `l, k : ℕ`, there exists `N` such
that every coloring of the transitive tournament on `N + 1` vertices has an `l`-flash or a
`k`-rainbow. -/
theorem exists_isTransitiveWalkRamsey (l k : ℕ) :
    ∃ N : ℕ, IsTransitiveWalkRamsey (N + 1) l k :=
  let ⟨N, hN⟩ := exists_isTournamentWalkRamsey l k
  ⟨N, hN.isTransitiveWalkRamsey⟩

private def orderEmbWalk {n m : ℕ} (v : Fin (m + 1) ↪o Fin n) :
    ∀ (r : ℕ) (hr : r ≤ m),
      TauCeti.ArrowWalk (ofLinearOrder (inferInstance : LinearOrder (Fin n))).AdjHom
        (v ⟨0, Nat.succ_pos m⟩) (v ⟨r, Nat.lt_succ_of_le hr⟩)
  | 0, _ => TauCeti.ArrowWalk.nil _
  | r + 1, hr =>
    (orderEmbWalk v r (Nat.le_of_succ_le hr)).cons
      ⟨(ofLinearOrder_adj _ _ _).mpr
        (v.strictMono (show (⟨r, by omega⟩ : Fin (m + 1)) < ⟨r + 1, by omega⟩ from
          Nat.lt_succ_self r))⟩

private lemma length_orderEmbWalk {n m : ℕ} (v : Fin (m + 1) ↪o Fin n) (r : ℕ) (hr : r ≤ m) :
    (orderEmbWalk v r hr).length = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (orderEmbWalk v r (Nat.le_of_succ_le hr)).length + 1 = r + 1
    rw [ih (Nat.le_of_succ_le hr)]

private lemma mem_walkColors_orderEmbWalk {n m : ℕ} (v : Fin (m + 1) ↪o Fin n)
    (c : TauCeti.Assignment (ofLinearOrder (inferInstance : LinearOrder (Fin n))).AdjHom ℕ)
    {r : ℕ} (hr : r ≤ m) {a : ℕ} (ha : a ∈ walkColors c (orderEmbWalk v r hr)) :
    ∃ (i : ℕ) (hi : i < r),
      a = c ⟨(ofLinearOrder_adj _ _ _).mpr
        (v.strictMono (show (⟨i, by omega⟩ : Fin (m + 1)) < ⟨i + 1, by omega⟩ from
          Nat.lt_succ_self i))⟩ := by
  induction r with
  | zero => simp [orderEmbWalk] at ha
  | succ r ih =>
    simp only [orderEmbWalk, walkColors_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with hp | rfl
    · obtain ⟨i, hi, rfl⟩ := ih (Nat.le_of_succ_le hr) hp
      exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · exact ⟨r, Nat.lt_succ_self r, rfl⟩

private lemma isWalkRainbow_orderEmbWalk {n m : ℕ} (v : Fin (m + 1) ↪o Fin n)
    (c : TauCeti.Assignment (ofLinearOrder (inferInstance : LinearOrder (Fin n))).AdjHom ℕ)
    {r : ℕ} (hr : r ≤ m)
    (hinj : ∀ (i j : ℕ) (hi : i < r) (hj : j < r),
      c ⟨(ofLinearOrder_adj _ _ _).mpr
          (v.strictMono (show (⟨i, by omega⟩ : Fin (m + 1)) < ⟨i + 1, by omega⟩ from
            Nat.lt_succ_self i))⟩ =
        c ⟨(ofLinearOrder_adj _ _ _).mpr
          (v.strictMono (show (⟨j, by omega⟩ : Fin (m + 1)) < ⟨j + 1, by omega⟩ from
            Nat.lt_succ_self j))⟩ → i = j) :
    IsWalkRainbow c (orderEmbWalk v r hr) := by
  induction r with
  | zero => exact isWalkRainbow_nil c _
  | succ r ih =>
    rw [orderEmbWalk, isWalkRainbow_cons_iff]
    refine ⟨ih (Nat.le_of_succ_le hr) (fun i j hi hj ↦
      hinj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)), fun hmem ↦ ?_⟩
    obtain ⟨i, hi, heq⟩ := mem_walkColors_orderEmbWalk v c (Nat.le_of_succ_le hr) hmem
    exact (Nat.ne_of_lt hi).symm (hinj r i (Nat.lt_succ_self r) (Nat.lt_succ_of_lt hi) heq)

/-- **Erdős–Rado canonical Ramsey bridge**: if `n` is at least the canonical Ramsey number
`PaperLib.Nat.erdosRadoGraph (max l k + 1)`, then every coloring of the transitive tournament on
`Fin n` contains an `l`-flash or a `k`-rainbow. -/
theorem isTransitiveWalkRamsey_of_erdosRadoGraph_le {n l k : ℕ}
    (h : PaperLib.Nat.erdosRadoGraph (max l k + 1) ≤ n) :
    IsTransitiveWalkRamsey n l k := by
  intro c
  have hlt : ∀ e : {e : Finset (Fin n) // e.card = 2},
      PaperLib.Finset.minPairColoring e < PaperLib.Finset.maxPairColoring e := fun e ↦ by
    obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp e.property
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hp : e = PaperLib.Finset.pairTwo hlt :=
        Subtype.ext (he.trans (PaperLib.Finset.coe_pairTwo hlt).symm)
      rw [hp, PaperLib.Finset.minPairColoring_pairTwo, PaperLib.Finset.maxPairColoring_pairTwo]
      exact hlt
    · have hp : e = PaperLib.Finset.pairTwo hgt :=
        Subtype.ext
          ((he.trans (Finset.pair_comm u v)).trans (PaperLib.Finset.coe_pairTwo hgt).symm)
      rw [hp, PaperLib.Finset.minPairColoring_pairTwo, PaperLib.Finset.maxPairColoring_pairTwo]
      exact hgt
  let Δ : {e : Finset (Fin n) // e.card = 2} → ℕ := fun e ↦
    c ⟨(ofLinearOrder_adj _ (PaperLib.Finset.minPairColoring e)
      (PaperLib.Finset.maxPairColoring e)).mpr (hlt e)⟩
  obtain ⟨S, hScard, hScan⟩ :=
    (PaperLib.Nat.erdosRadoGraph_le_iff.mp h).exists_isCanonicalPairSet Δ
  let m := max l k
  let v : Fin (m + 1) ↪o Fin n := S.orderEmbOfFin hScard
  have hvS : ∀ i : Fin (m + 1), v i ∈ S := fun i ↦ Finset.orderEmbOfFin_mem S hScard i
  have hpc : ∀ {x y : Fin n} (hxy : x < y),
      Δ (PaperLib.Finset.pairTwo hxy) = c ⟨(ofLinearOrder_adj _ x y).mpr hxy⟩ := by
    intro x y hxy
    have hstep : ∀ {a b : Fin n} (_ : a < b), a = x → b = y →
        c ⟨(ofLinearOrder_adj _ a b).mpr ‹_›⟩ = c ⟨(ofLinearOrder_adj _ x y).mpr hxy⟩ := by
      rintro a b _ rfl rfl; rfl
    exact hstep (hlt (PaperLib.Finset.pairTwo hxy))
      (PaperLib.Finset.minPairColoring_pairTwo hxy)
      (PaperLib.Finset.maxPairColoring_pairTwo hxy)
  have hpc_step : ∀ (i : ℕ) (hi : i < m),
      Δ (PaperLib.Finset.pairTwo (v.strictMono
        (show (⟨i, by omega⟩ : Fin (m + 1)) < ⟨i + 1, by omega⟩ from Nat.lt_succ_self i))) =
        c ⟨(ofLinearOrder_adj _ _ _).mpr
          (v.strictMono (show (⟨i, by omega⟩ : Fin (m + 1)) < ⟨i + 1, by omega⟩ from
            Nat.lt_succ_self i))⟩ := fun i hi ↦ hpc _
  rcases PaperLib.Finset.isCanonicalPairSet_iff.mp hScan with hmono | hmin | hmax | hrain
  · left
    have hl : l ≤ m := le_max_left l k
    refine ⟨_, _, orderEmbWalk v l hl, length_orderEmbWalk v l hl, fun x hx y hy ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_walkColors_orderEmbWalk v c hl hx
    obtain ⟨j, hj, rfl⟩ := mem_walkColors_orderEmbWalk v c hl hy
    rw [← hpc_step i (by omega), ← hpc_step j (by omega)]
    exact PaperLib.Finset.isMonoPairSet_iff.mp hmono (hvS _) (hvS _) (hvS _) (hvS _) _ _
  · right
    have hk : k ≤ m := le_max_right l k
    refine ⟨_, _, orderEmbWalk v k hk, length_orderEmbWalk v k hk,
      isWalkRainbow_orderEmbWalk v c hk fun i j hi hj heq ↦ ?_⟩
    rw [← hpc_step i (by omega), ← hpc_step j (by omega)] at heq
    have hveq := (PaperLib.Finset.isMinColoredPairSet_iff.mp hmin
      (hvS _) (hvS _) (hvS _) (hvS _) _ _).mp heq
    exact congrArg Fin.val (v.injective hveq)
  · right
    have hk : k ≤ m := le_max_right l k
    refine ⟨_, _, orderEmbWalk v k hk, length_orderEmbWalk v k hk,
      isWalkRainbow_orderEmbWalk v c hk fun i j hi hj heq ↦ ?_⟩
    rw [← hpc_step i (by omega), ← hpc_step j (by omega)] at heq
    have hveq := (PaperLib.Finset.isMaxColoredPairSet_iff.mp hmax
      (hvS _) (hvS _) (hvS _) (hvS _) _ _).mp heq
    have hsucc : i + 1 = j + 1 := congrArg Fin.val (v.injective hveq)
    omega
  · right
    have hk : k ≤ m := le_max_right l k
    refine ⟨_, _, orderEmbWalk v k hk, length_orderEmbWalk v k hk,
      isWalkRainbow_orderEmbWalk v c hk fun i j hi hj heq ↦ ?_⟩
    rw [← hpc_step i (by omega), ← hpc_step j (by omega)] at heq
    have hveq := ((PaperLib.Finset.isRainbowPairSet_iff.mp hrain
      (hvS _) (hvS _) (hvS _) (hvS _) _ _).mp heq).1
    exact congrArg Fin.val (v.injective hveq)

end PredicatesAndFiniteness

/-! ### 3. Canonical Walk-Ramsey Numbers `f(l, k)` and `t(l, k)` -/

section WalkRamseyNumbers

/-- The transitive walk-Ramsey number `f(l, k)`: the maximum number `m` of vertices of a
transitive tournament admitting a coloring without `l`-flashes or `k`-rainbows (equivalently, the
least `m` such that `m + 1` vertices force an `l`-flash or `k`-rainbow). -/
@[expose] noncomputable def transitiveWalkRamseyNumber (l k : ℕ) : ℕ :=
  sInf {m : ℕ | IsTransitiveWalkRamsey (m + 1) l k}

lemma transitiveWalkRamseyNumber_def (l k : ℕ) :
    transitiveWalkRamseyNumber l k = sInf {m : ℕ | IsTransitiveWalkRamsey (m + 1) l k} := rfl

/-- The tournament walk-Ramsey number `t(l, k)`: the maximum number `m` of vertices of a
tournament admitting a coloring without `l`-flashes or `k`-rainbows (equivalently, the least `m`
such that `m + 1` vertices force an `l`-flash or `k`-rainbow). -/
@[expose] noncomputable def tournamentWalkRamseyNumber (l k : ℕ) : ℕ :=
  sInf {m : ℕ | IsTournamentWalkRamsey (m + 1) l k}

lemma tournamentWalkRamseyNumber_def (l k : ℕ) :
    tournamentWalkRamseyNumber l k = sInf {m : ℕ | IsTournamentWalkRamsey (m + 1) l k} := rfl

/-- The empty tournament on `Fin 0` never satisfies `IsTransitiveWalkRamsey`. -/
theorem not_isTransitiveWalkRamsey_zero (l k : ℕ) : ¬ IsTransitiveWalkRamsey 0 l k := by
  intro h
  rcases h (Assignment.ofRelFun fun _ _ ↦ 0) with ⟨s, _⟩ | ⟨s, _⟩ <;> exact Fin.elim0 s

/-- The empty tournament on `Fin 0` never satisfies `IsTournamentWalkRamsey`. -/
theorem not_isTournamentWalkRamsey_zero (l k : ℕ) : ¬ IsTournamentWalkRamsey 0 l k :=
  fun h ↦ not_isTransitiveWalkRamsey_zero l k h.isTransitiveWalkRamsey

/-- Attainment of `transitiveWalkRamseyNumber l k` at `f(l, k) + 1`. -/
theorem isTransitiveWalkRamsey_succ_transitiveWalkRamseyNumber (l k : ℕ) :
    IsTransitiveWalkRamsey (transitiveWalkRamseyNumber l k + 1) l k :=
  Nat.sInf_mem (show Set.Nonempty {m : ℕ | IsTransitiveWalkRamsey (m + 1) l k} from
    exists_isTransitiveWalkRamsey l k)

/-- Attainment of `tournamentWalkRamseyNumber l k` at `t(l, k) + 1`. -/
theorem isTournamentWalkRamsey_succ_tournamentWalkRamseyNumber (l k : ℕ) :
    IsTournamentWalkRamsey (tournamentWalkRamseyNumber l k + 1) l k :=
  Nat.sInf_mem (show Set.Nonempty {m : ℕ | IsTournamentWalkRamsey (m + 1) l k} from
    exists_isTournamentWalkRamsey l k)

/-- Threshold equivalence for `transitiveWalkRamseyNumber`: `f(l, k) < n` if and only if
`IsTransitiveWalkRamsey n l k`. -/
@[simp, grind =]
theorem transitiveWalkRamseyNumber_lt_iff {n l k : ℕ} :
    transitiveWalkRamseyNumber l k < n ↔ IsTransitiveWalkRamsey n l k := by
  refine ⟨fun hlt ↦ (isTransitiveWalkRamsey_succ_transitiveWalkRamseyNumber l k).mono_left hlt,
    fun hn ↦ ?_⟩
  cases n with
  | zero => exact (not_isTransitiveWalkRamsey_zero l k hn).elim
  | succ m => exact Nat.lt_succ_of_le (Nat.sInf_le hn)

/-- Contrapositive threshold equivalence: `n ≤ f(l, k)` iff `¬ IsTransitiveWalkRamsey n l k`. -/
theorem le_transitiveWalkRamseyNumber_iff {n l k : ℕ} :
    n ≤ transitiveWalkRamseyNumber l k ↔ ¬ IsTransitiveWalkRamsey n l k := by
  rw [← not_lt, transitiveWalkRamseyNumber_lt_iff]

/-- **Erdős–Rado canonical Ramsey upper bound**: `f(l, k) < ER(max l k + 1)` for all `l, k : ℕ`. -/
theorem transitiveWalkRamseyNumber_lt_erdosRadoGraph (l k : ℕ) :
    transitiveWalkRamseyNumber l k < PaperLib.Nat.erdosRadoGraph (max l k + 1) :=
  transitiveWalkRamseyNumber_lt_iff.mpr (isTransitiveWalkRamsey_of_erdosRadoGraph_le le_rfl)

/-- Universe-polymorphic extremal bound for `f(l, k)`: any finite transitive tournament admitting a
coloring in any palette `κ` without `l`-flashes or `k`-rainbows has at most `f(l, k)` vertices. -/
theorem card_le_transitiveWalkRamseyNumber_of_not_hasFlash_not_hasRainbow {V κ : Type*} [Fintype V]
    {T : Digraph V} (hT : T.IsTournament) (htrans : IsTrans V T.Adj)
    {c : TauCeti.Assignment T.AdjHom κ} {l k : ℕ} (hF : ¬ HasFlash T c l)
    (hR : ¬ HasRainbow T c k) : Fintype.card V ≤ transitiveWalkRamseyNumber l k := by
  rw [le_transitiveWalkRamseyNumber_iff]
  intro h
  rcases isTransitiveWalkRamsey_iff_forall_type.mp h V κ rfl T hT htrans c with hF' | hR'
  exacts [hF hF', hR hR']

/-- Threshold equivalence for `tournamentWalkRamseyNumber`: `t(l, k) < n` if and only if
`IsTournamentWalkRamsey n l k`. -/
@[simp, grind =]
theorem tournamentWalkRamseyNumber_lt_iff {n l k : ℕ} :
    tournamentWalkRamseyNumber l k < n ↔ IsTournamentWalkRamsey n l k := by
  refine ⟨fun hlt ↦ (isTournamentWalkRamsey_succ_tournamentWalkRamseyNumber l k).mono_left hlt,
    fun hn ↦ ?_⟩
  cases n with
  | zero => exact (not_isTournamentWalkRamsey_zero l k hn).elim
  | succ m => exact Nat.lt_succ_of_le (Nat.sInf_le hn)

/-- Contrapositive threshold equivalence: `n ≤ t(l, k)` iff `¬ IsTournamentWalkRamsey n l k`. -/
theorem le_tournamentWalkRamseyNumber_iff {n l k : ℕ} :
    n ≤ tournamentWalkRamseyNumber l k ↔ ¬ IsTournamentWalkRamsey n l k := by
  rw [← not_lt, tournamentWalkRamseyNumber_lt_iff]

/-- Universe-polymorphic extremal bound for `t(l, k)`: any finite tournament admitting a coloring
in any palette `κ` without `l`-flashes or `k`-rainbows has at most `t(l, k)` vertices. -/
theorem card_le_tournamentWalkRamseyNumber_of_not_hasFlash_not_hasRainbow {V κ : Type*} [Fintype V]
    {T : Digraph V} (hT : T.IsTournament) {c : TauCeti.Assignment T.AdjHom κ} {l k : ℕ}
    (hF : ¬ HasFlash T c l) (hR : ¬ HasRainbow T c k) :
    Fintype.card V ≤ tournamentWalkRamseyNumber l k := by
  rw [le_tournamentWalkRamseyNumber_iff]
  intro h
  rcases isTournamentWalkRamsey_iff_forall_type.mp h V κ rfl T hT c with hF' | hR'
  exacts [hF hF', hR hR']

/-- Fundamental comparison `f(l, k) ≤ t(l, k)`. -/
theorem transitiveWalkRamseyNumber_le_tournamentWalkRamseyNumber (l k : ℕ) :
    transitiveWalkRamseyNumber l k ≤ tournamentWalkRamseyNumber l k :=
  Nat.lt_succ_iff.mp <| transitiveWalkRamseyNumber_lt_iff.mpr
    (isTournamentWalkRamsey_succ_tournamentWalkRamseyNumber l k).isTransitiveWalkRamsey

/-- Monotonicity of `transitiveWalkRamseyNumber` in both parameters. -/
theorem transitiveWalkRamseyNumber_mono {l l' k k' : ℕ} (hl : l ≤ l') (hk : k ≤ k') :
    transitiveWalkRamseyNumber l k ≤ transitiveWalkRamseyNumber l' k' :=
  Nat.lt_succ_iff.mp <| transitiveWalkRamseyNumber_lt_iff.mpr
    ((isTransitiveWalkRamsey_succ_transitiveWalkRamseyNumber l' k').anti_right hl hk)

/-- Monotonicity of `tournamentWalkRamseyNumber` in both parameters. -/
theorem tournamentWalkRamseyNumber_mono {l l' k k' : ℕ} (hl : l ≤ l') (hk : k ≤ k') :
    tournamentWalkRamseyNumber l k ≤ tournamentWalkRamseyNumber l' k' :=
  Nat.lt_succ_iff.mp <| tournamentWalkRamseyNumber_lt_iff.mpr
    ((isTournamentWalkRamsey_succ_tournamentWalkRamseyNumber l' k').anti_right hl hk)

/-- Base value `t(0, k) = 0`. -/
@[simp] theorem tournamentWalkRamseyNumber_zero_left (k : ℕ) :
    tournamentWalkRamseyNumber 0 k = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.lt_succ_iff.mp <| tournamentWalkRamseyNumber_lt_iff.mpr
    fun _ _ c ↦ Or.inl ((hasFlash_zero_iff c).mpr inferInstance)

/-- Base value `t(l, 0) = 0`. -/
@[simp] theorem tournamentWalkRamseyNumber_zero_right (l : ℕ) :
    tournamentWalkRamseyNumber l 0 = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.lt_succ_iff.mp <| tournamentWalkRamseyNumber_lt_iff.mpr
    fun _ _ c ↦ Or.inr ((hasRainbow_zero_iff c).mpr inferInstance)

/-- Base value `f(0, k) = 0`. -/
@[simp] theorem transitiveWalkRamseyNumber_zero_left (k : ℕ) :
    transitiveWalkRamseyNumber 0 k = 0 :=
  Nat.eq_zero_of_le_zero <| (transitiveWalkRamseyNumber_le_tournamentWalkRamseyNumber 0 k).trans
    (tournamentWalkRamseyNumber_zero_left k).le

/-- Base value `f(l, 0) = 0`. -/
@[simp] theorem transitiveWalkRamseyNumber_zero_right (l : ℕ) :
    transitiveWalkRamseyNumber l 0 = 0 :=
  Nat.eq_zero_of_le_zero <| (transitiveWalkRamseyNumber_le_tournamentWalkRamseyNumber l 0).trans
    (tournamentWalkRamseyNumber_zero_right l).le

private lemma one_le_transitiveWalkRamseyNumber {l k : ℕ} (hl : 1 ≤ l) (hk : 1 ≤ k) :
    1 ≤ transitiveWalkRamseyNumber l k := by
  let D := ofLinearOrder (inferInstance : LinearOrder (Fin 1))
  let c : TauCeti.Assignment D.AdjHom ℕ := Assignment.ofRelFun fun _ _ ↦ 0
  have hno_walk : ∀ {m : ℕ}, 1 ≤ m → ¬ ∃ (s t : Fin 1) (w : TauCeti.ArrowWalk D.AdjHom s t),
      w.length = m := by
    intro m hm ⟨s, t, w, hlen⟩
    cases w with
    | nil => simp at hlen; omega
    | @cons x _ _ e =>
      have hx : x = 0 := Fin.eq_zero x
      have ht : t = 0 := Fin.eq_zero t
      exact (isTournament_ofLinearOrder _).isLoopless.not_adj_self 0 (hx ▸ ht ▸ e.down)
  have hcard := card_le_transitiveWalkRamseyNumber_of_not_hasFlash_not_hasRainbow
    (isTournament_ofLinearOrder _) (isTrans_ofLinearOrder _) (c := c)
    (fun ⟨s, t, w, hlen, _⟩ ↦ hno_walk hl ⟨s, t, w, hlen⟩)
    (fun ⟨s, t, w, hlen, _⟩ ↦ hno_walk hk ⟨s, t, w, hlen⟩)
  simpa using hcard

private lemma tournamentWalkRamseyNumber_le_one_left (k : ℕ) :
    tournamentWalkRamseyNumber 1 k ≤ 1 := by
  refine Nat.lt_succ_iff.mp <| tournamentWalkRamseyNumber_lt_iff.mpr fun T hT c ↦ Or.inl ?_
  rcases hT.adj_or_adj (by decide : (0 : Fin 2) ≠ 1) with h | h
  · exact ⟨0, 1, (TauCeti.ArrowWalk.nil 0).cons ⟨h⟩, rfl, isWalkFlash_singleton c _⟩
  · exact ⟨1, 0, (TauCeti.ArrowWalk.nil 1).cons ⟨h⟩, rfl, isWalkFlash_singleton c _⟩

private lemma tournamentWalkRamseyNumber_le_one_right (l : ℕ) :
    tournamentWalkRamseyNumber l 1 ≤ 1 := by
  refine Nat.lt_succ_iff.mp <| tournamentWalkRamseyNumber_lt_iff.mpr fun T hT c ↦ Or.inr ?_
  rcases hT.adj_or_adj (by decide : (0 : Fin 2) ≠ 1) with h | h
  · exact ⟨0, 1, (TauCeti.ArrowWalk.nil 0).cons ⟨h⟩, rfl, isWalkRainbow_singleton c _⟩
  · exact ⟨1, 0, (TauCeti.ArrowWalk.nil 1).cons ⟨h⟩, rfl, isWalkRainbow_singleton c _⟩

/-- Exact value `f(1, k) = 1` for `1 ≤ k`. -/
theorem transitiveWalkRamseyNumber_one_left {k : ℕ} (hk : 1 ≤ k) :
    transitiveWalkRamseyNumber 1 k = 1 :=
  le_antisymm
    ((transitiveWalkRamseyNumber_le_tournamentWalkRamseyNumber 1 k).trans
      (tournamentWalkRamseyNumber_le_one_left k))
    (one_le_transitiveWalkRamseyNumber le_rfl hk)

/-- Exact value `f(l, 1) = 1` for `1 ≤ l`. -/
theorem transitiveWalkRamseyNumber_one_right {l : ℕ} (hl : 1 ≤ l) :
    transitiveWalkRamseyNumber l 1 = 1 :=
  le_antisymm
    ((transitiveWalkRamseyNumber_le_tournamentWalkRamseyNumber l 1).trans
      (tournamentWalkRamseyNumber_le_one_right l))
    (one_le_transitiveWalkRamseyNumber hl le_rfl)

/-- Exact value `t(1, k) = 1` for `1 ≤ k`. -/
theorem tournamentWalkRamseyNumber_one_left {k : ℕ} (hk : 1 ≤ k) :
    tournamentWalkRamseyNumber 1 k = 1 :=
  le_antisymm (tournamentWalkRamseyNumber_le_one_left k)
    ((one_le_transitiveWalkRamseyNumber le_rfl hk).trans
      (transitiveWalkRamseyNumber_le_tournamentWalkRamseyNumber 1 k))

/-- Exact value `t(l, 1) = 1` for `1 ≤ l`. -/
theorem tournamentWalkRamseyNumber_one_right {l : ℕ} (hl : 1 ≤ l) :
    tournamentWalkRamseyNumber l 1 = 1 :=
  le_antisymm (tournamentWalkRamseyNumber_le_one_right l)
    ((one_le_transitiveWalkRamseyNumber hl le_rfl).trans
      (transitiveWalkRamseyNumber_le_tournamentWalkRamseyNumber l 1))

private lemma eq_of_not_hasRainbow_two_adj {V κ : Type*} {D : Digraph V}
    {c : TauCeti.Assignment D.AdjHom κ} (hR : ¬ HasRainbow D c 2) {u v w : V}
    (e₁ : D.AdjHom u v) (e₂ : D.AdjHom v w) : c e₁ = c e₂ := by
  by_contra hne
  refine hR ⟨u, w, ((TauCeti.ArrowWalk.nil u).cons e₁).cons e₂, rfl, ?_⟩
  rw [isWalkRainbow_iff]
  simp [hne]

/-- If a tournament coloring avoids both `l`-flashes and `2`-rainbows, then the tournament is
transitive (any directed `3`-cycle would be monochromatic and yield an `l`-flash). -/
theorem isTrans_of_not_hasFlash_not_hasRainbow_two {V κ : Type*} {T : Digraph V}
    (hT : T.IsTournament) {c : TauCeti.Assignment T.AdjHom κ} {l : ℕ}
    (hF : ¬ HasFlash T c l) (hR : ¬ HasRainbow T c 2) : IsTrans V T.Adj := by
  refine ⟨fun u v w huv hvw ↦ ?_⟩
  have huw_ne : u ≠ w := fun heq ↦ hT.isOriented.not_adj_symm huv (heq ▸ hvw)
  refine (hT.adj_or_adj huw_ne).resolve_right fun hwu ↦ ?_
  have hc12 : c ⟨huv⟩ = c ⟨hvw⟩ := eq_of_not_hasRainbow_two_adj hR ⟨huv⟩ ⟨hvw⟩
  have hc23 : c ⟨hvw⟩ = c ⟨hwu⟩ := eq_of_not_hasRainbow_two_adj hR ⟨hvw⟩ ⟨hwu⟩
  have hcyc : ∀ m : ℕ, ∃ (t : V), (t = u ∨ t = v ∨ t = w) ∧
      ∃ p : TauCeti.ArrowWalk T.AdjHom u t,
        p.length = m ∧ IsWalkColorFlash c (c ⟨huv⟩) p := by
    intro m
    induction m with
    | zero => exact ⟨u, Or.inl rfl, TauCeti.ArrowWalk.nil u, rfl, isWalkColorFlash_nil c _ u⟩
    | succ m ih =>
      obtain ⟨t, ht, p, hlen, hp⟩ := ih
      rcases ht with rfl | rfl | rfl
      · exact ⟨v, Or.inr (Or.inl rfl), p.cons ⟨huv⟩, by simp [hlen],
          (isWalkColorFlash_cons_iff c _ p ⟨huv⟩).mpr ⟨hp, rfl⟩⟩
      · exact ⟨w, Or.inr (Or.inr rfl), p.cons ⟨hvw⟩, by simp [hlen],
          (isWalkColorFlash_cons_iff c _ p ⟨hvw⟩).mpr ⟨hp, hc12.symm⟩⟩
      · exact ⟨u, Or.inl rfl, p.cons ⟨hwu⟩, by simp [hlen],
          (isWalkColorFlash_cons_iff c _ p ⟨hwu⟩).mpr ⟨hp, (hc12.trans hc23).symm⟩⟩
  obtain ⟨t, -, p, hlen, hp⟩ := hcyc l
  exact hF ⟨u, t, p, hlen, IsWalkFlash.of_isWalkColorFlash hp⟩

private lemma isWalkFlash_of_not_hasRainbow_two {V κ : Type*} {D : Digraph V}
    {c : TauCeti.Assignment D.AdjHom κ} (hR : ¬ HasRainbow D c 2) {s t : V}
    (w : TauCeti.ArrowWalk D.AdjHom s t) : IsWalkFlash c w := by
  induction w with
  | nil => exact isWalkFlash_nil c s
  | @cons x y p e ih =>
    cases p with
    | nil => exact isWalkFlash_singleton c e
    | @cons z _ q e' =>
      have hce : c e' = c e := eq_of_not_hasRainbow_two_adj hR e' e
      have hmem' : c e' ∈ walkColors c (TauCeti.ArrowWalk.cons (Q := D.AdjHom) q e') := by simp
      intro a ha b hb
      rw [walkColors_cons, List.mem_append, List.mem_singleton] at ha hb
      rcases ha with ha | rfl <;> rcases hb with hb | rfl
      · exact ih a ha b hb
      · exact (ih a ha (c e') hmem').trans hce
      · exact hce.symm.trans (ih (c e') hmem' b hb)
      · rfl

private lemma fin_walk_length_le_val {l : ℕ} {s t : Fin l}
    (w : TauCeti.ArrowWalk (ofLinearOrder (inferInstance : LinearOrder (Fin l))).AdjHom s t) :
    s.val + w.length ≤ t.val := by
  induction w with
  | nil => simp
  | @cons x y p e ih =>
    have hxy : x.val < y.val := e.down
    change s.val + (TauCeti.ArrowWalk.length p + 1) ≤ y.val
    omega

private lemma le_transitiveWalkRamseyNumber_two_right (l : ℕ) :
    l ≤ transitiveWalkRamseyNumber l 2 := by
  let D := ofLinearOrder (inferInstance : LinearOrder (Fin l))
  let c : TauCeti.Assignment D.AdjHom ℕ := Assignment.ofRelFun fun _ _ ↦ 0
  have hnoF : ¬ HasFlash D c l := by
    rintro ⟨s, t, w, hlen, -⟩
    have hle := fin_walk_length_le_val w
    omega
  have hnoR : ¬ HasRainbow D c 2 := by
    rintro ⟨s, t, w, hlen, hw⟩
    cases w with
    | nil => simp at hlen
    | cons p e =>
      cases p with
      | nil => simp at hlen
      | cons q e' =>
        have : c e' ≠ c e := by
          rw [isWalkRainbow_iff] at hw
          simp only [walkColors_cons, List.nodup_append, List.nodup_singleton, true_and,
            List.mem_append, List.mem_singleton] at hw
          exact hw.2 (c e') (Or.inr rfl) (c e) rfl
        exact this rfl
  simpa using card_le_transitiveWalkRamseyNumber_of_not_hasFlash_not_hasRainbow
    (isTournament_ofLinearOrder _) (isTrans_ofLinearOrder _) hnoF hnoR

private lemma tournamentWalkRamseyNumber_two_right_le (l : ℕ) :
    tournamentWalkRamseyNumber l 2 ≤ l := by
  refine Nat.lt_succ_iff.mp <| tournamentWalkRamseyNumber_lt_iff.mpr fun T hT c ↦ ?_
  by_cases hR : HasRainbow T c 2
  · exact Or.inr hR
  · left
    obtain ⟨s, t, p, -, -, hlen⟩ := hT.exists_hamiltonian_path
    have hlen' : p.length = l := by simpa using hlen
    exact ⟨s, t, p, hlen', isWalkFlash_of_not_hasRainbow_two hR p⟩

/-- Exact value `f(l, 2) = l` for all `l : ℕ`. -/
@[simp] theorem transitiveWalkRamseyNumber_two_right (l : ℕ) :
    transitiveWalkRamseyNumber l 2 = l :=
  le_antisymm
    ((transitiveWalkRamseyNumber_le_tournamentWalkRamseyNumber l 2).trans
      (tournamentWalkRamseyNumber_two_right_le l))
    (le_transitiveWalkRamseyNumber_two_right l)

/-- Exact value `t(l, 2) = l` for all `l : ℕ`. -/
@[simp] theorem tournamentWalkRamseyNumber_two_right (l : ℕ) :
    tournamentWalkRamseyNumber l 2 = l :=
  le_antisymm (tournamentWalkRamseyNumber_two_right_le l)
    ((le_transitiveWalkRamseyNumber_two_right l).trans
      (transitiveWalkRamseyNumber_le_tournamentWalkRamseyNumber l 2))

end WalkRamseyNumbers

/-! ### 4. Lefmann–Rödl–Thomas Lower Bound and Exact `f(2, k)` Evaluation -/

section LowerBoundAndTwo

private lemma lex_colorFlash_len_add_le {m l : ℕ}
    {c : TauCeti.Assignment
      (ofLinearOrder (inferInstance : LinearOrder (Lex (Fin m → Fin l)))).AdjHom (Fin m)}
    (hstep : ∀ {u v : Lex (Fin m → Fin l)}
      (e : (ofLinearOrder (inferInstance : LinearOrder (Lex (Fin m → Fin l)))).AdjHom u v),
      ofLex u (c e) < ofLex v (c e))
    {a : Fin m} {s t : Lex (Fin m → Fin l)}
    (w : TauCeti.ArrowWalk
      (ofLinearOrder (inferInstance : LinearOrder (Lex (Fin m → Fin l)))).AdjHom s t)
    (hw : IsWalkColorFlash c a w) : (ofLex s a).val + w.length ≤ (ofLex t a).val := by
  induction w with
  | nil => simp
  | @cons x y p e ih =>
    obtain ⟨hp, hce⟩ := (isWalkColorFlash_cons_iff c a p e).mp hw
    have hlt : (ofLex x a).val < (ofLex y a).val := hce ▸ hstep e
    have hih := ih hp
    change (ofLex s a).val + (TauCeti.ArrowWalk.length p + 1) ≤ (ofLex y a).val
    omega

/-- **Lefmann–Rödl–Thomas lower bound (transitive)**: `l ^ (k - 1) ≤ f(l, k)` for `1 ≤ l` and
`1 ≤ k`, witnessed by the first-difference coloring on the lexicographically ordered cube
`Fin (k - 1) → Fin l`. -/
theorem pow_le_transitiveWalkRamseyNumber {l k : ℕ} (hl : 1 ≤ l) (hk : 1 ≤ k) :
    l ^ (k - 1) ≤ transitiveWalkRamseyNumber l k := by
  let m := k - 1
  let V := Lex (Fin m → Fin l)
  let _hFinV : Fintype V := Fintype.ofEquiv (Fin m → Fin l) toLex
  let T : Digraph V := ofLinearOrder (inferInstance : LinearOrder V)
  let c : TauCeti.Assignment T.AdjHom (Fin m) :=
    fun u v e ↦
      (e.down : ∃ i : Fin m, (∀ j < i, ofLex u j = ofLex v j) ∧ ofLex u i < ofLex v i).choose
  have hstep : ∀ {u v : V} (e : T.AdjHom u v), ofLex u (c e) < ofLex v (c e) :=
    fun {u v} e ↦
      (e.down : ∃ i : Fin m, (∀ j < i, ofLex u j = ofLex v j) ∧ ofLex u i < ofLex v i).choose_spec.2
  have hnoF : ¬ HasFlash T c l := by
    intro hF
    obtain ⟨a, s, t, w, hlen, hw⟩ :=
      (hasFlash_iff_exists_hasColorFlash c (Or.inl (Nat.pos_of_ne_zero (by omega)))).mp hF
    have hle := lex_colorFlash_len_add_le hstep w hw
    have : (ofLex t a).val < l := (ofLex t a).isLt
    omega
  have hnoR : ¬ HasRainbow T c k := by
    rintro ⟨s, t, w, hlen, hw⟩
    have hcard_le : (walkColors c w).length ≤ Fintype.card (Fin m) := hw.length_le_card
    rw [length_walkColors, hlen, Fintype.card_fin] at hcard_le
    omega
  have hcard : Fintype.card V = l ^ m := by
    rw [Fintype.card_congr toLex.symm, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hbound := card_le_transitiveWalkRamseyNumber_of_not_hasFlash_not_hasRainbow
    (isTournament_ofLinearOrder _) (isTrans_ofLinearOrder _) hnoF hnoR
  rwa [hcard] at hbound

/-- **Lefmann–Rödl–Thomas lower bound (tournaments)**: `l ^ (k - 1) ≤ t(l, k)` for `1 ≤ l` and
`1 ≤ k`. -/
theorem pow_le_tournamentWalkRamseyNumber {l k : ℕ} (hl : 1 ≤ l) (hk : 1 ≤ k) :
    l ^ (k - 1) ≤ tournamentWalkRamseyNumber l k :=
  (pow_le_transitiveWalkRamseyNumber hl hk).trans
    (transitiveWalkRamseyNumber_le_tournamentWalkRamseyNumber l k)

private lemma mem_walkColors_walkMapInduce_exists {V κ : Type*} {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) {S : Set V} {s t : S}
    (w : TauCeti.ArrowWalk (D.induce S).AdjHom s t) {b : κ}
    (hb : b ∈ walkColors c (walkMapInduce w)) :
    ∃ (x y : S) (h : D.Adj x.val y.val), c ⟨h⟩ = b := by
  induction w with
  | nil => simp at hb
  | @cons x y p e ih =>
    simp only [walkMapInduce_cons, walkColors_cons, List.mem_append, List.mem_singleton] at hb
    rcases hb with hp | rfl
    · exact ih hp
    · exact ⟨x, y, induce_adj.mp e.down, rfl⟩

private lemma walkColors_cast_eq {V κ : Type*} {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) {s s' t t' : V} (hs : s = s') (ht : t = t')
    (w : TauCeti.ArrowWalk D.AdjHom s t) :
    walkColors c (@Quiver.Path.cast V ⟨D.AdjHom⟩ _ _ _ _ hs ht w) = walkColors c w := by
  subst hs ht; rfl

private lemma length_cast_eq {V : Type*} {D : Digraph V} {s s' t t' : V} (hs : s = s')
    (ht : t = t') (w : TauCeti.ArrowWalk D.AdjHom s t) :
    TauCeti.ArrowWalk.length (@Quiver.Path.cast V ⟨D.AdjHom⟩ _ _ _ _ hs ht w) = w.length := by
  subst hs ht; rfl

/-- **Minimum-vertex rainbow forcing for `l = 2`**: in any coloring of the transitive tournament on
`Fin n` with `2 ^ (k - 1) < n` (`1 ≤ k`) and no `2`-flash, a `k`-rainbow starts at the minimum
vertex `0`. -/
theorem hasRainbowAt_min_of_not_hasFlash_two {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ^ (k - 1) < n)
    {κ : Type*}
    (c : TauCeti.Assignment (ofLinearOrder (inferInstance : LinearOrder (Fin n))).AdjHom κ)
    (hno : ¬ HasFlash (ofLinearOrder (inferInstance : LinearOrder (Fin n))) c 2) :
    HasRainbowAt (ofLinearOrder (inferInstance : LinearOrder (Fin n))) c
      ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hn⟩ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hn' : 2 ^ m < n := by simpa using hn
  suffices ∀ (n : ℕ) (hn0 : 2 ^ m < n)
      (c : TauCeti.Assignment (ofLinearOrder (inferInstance : LinearOrder (Fin n))).AdjHom κ),
      ¬ HasFlash (ofLinearOrder (inferInstance : LinearOrder (Fin n))) c 2 →
      HasRainbowAt (ofLinearOrder (inferInstance : LinearOrder (Fin n))) c
        ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hn0⟩ (1 + m) by
    exact this n hn' c hno
  clear hk hn hn' n c hno
  induction m with
  | zero =>
    intro n hn0 c _
    have h1n : 1 < n := by simpa using hn0
    let v₀ : Fin n := ⟨0, by omega⟩
    let v₁ : Fin n := ⟨1, h1n⟩
    have h01 : (ofLinearOrder (inferInstance : LinearOrder (Fin n))).Adj v₀ v₁ :=
      (ofLinearOrder_adj _ _ _).mpr (show v₀ < v₁ from Nat.zero_lt_one)
    exact ⟨v₁, (TauCeti.ArrowWalk.nil v₀).cons ⟨h01⟩, rfl, isWalkRainbow_singleton c _⟩
  | succ m ih =>
    intro n hn0 c hno
    classical
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h3n : 3 ≤ n := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      omega
    let D := ofLinearOrder (inferInstance : LinearOrder (Fin n))
    let v₀ : Fin n := ⟨0, by omega⟩
    let v₁ : Fin n := ⟨1, by omega⟩
    have h01 : D.Adj v₀ v₁ := (ofLinearOrder_adj _ _ _).mpr (show v₀ < v₁ from Nat.zero_lt_one)
    let a : κ := c ⟨h01⟩
    let W : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ 2 ≤ w.val
    have hW_card : W.card = n - 2 := by
      have hWeq : W = Finset.univ \ ({v₀, v₁} : Finset (Fin n)) := by
        ext w
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v₀, v₁]
        omega
      have hv01 : v₀ ≠ v₁ := fun h ↦ by
        have := congrArg Fin.val h; simp [v₀, v₁] at this
      rw [hWeq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hv01]
    let A : Finset (Fin n) := W.filter fun w ↦ ¬ ∃ u ∈ W, ∃ h : D.Adj w u, c ⟨h⟩ = a
    let B : Finset (Fin n) := W.filter fun w ↦ ¬ ∃ u ∈ W, ∃ h : D.Adj u w, c ⟨h⟩ = a
    have hW_sub : W ⊆ A ∪ B := by
      intro w hw
      by_contra hnot
      rw [Finset.mem_union, not_or] at hnot
      have hA : ∃ u ∈ W, ∃ h : D.Adj w u, c ⟨h⟩ = a := by
        by_contra h'; exact hnot.1 (Finset.mem_filter.mpr ⟨hw, h'⟩)
      have hB : ∃ u ∈ W, ∃ h : D.Adj u w, c ⟨h⟩ = a := by
        by_contra h'; exact hnot.2 (Finset.mem_filter.mpr ⟨hw, h'⟩)
      obtain ⟨u₁, -, h₁, hc₁⟩ := hA
      obtain ⟨u₂, -, h₂, hc₂⟩ := hB
      exact hno ⟨u₂, u₁, ((TauCeti.ArrowWalk.nil u₂).cons ⟨h₂⟩).cons ⟨h₁⟩, rfl,
        IsWalkFlash.of_isWalkColorFlash
          ((isWalkColorFlash_cons_iff c a _ ⟨h₁⟩).mpr
            ⟨(isWalkColorFlash_singleton c a ⟨h₂⟩).mpr hc₂, hc₁⟩)⟩
    have hS_ex : ∃ S : Finset (Fin n), S ⊆ W ∧ 2 ^ m ≤ S.card ∧
        ∀ x ∈ S, ∀ y ∈ S, ∀ h : D.Adj x y, c ⟨h⟩ ≠ a := by
      have hsum : W.card ≤ A.card + B.card :=
        (Finset.card_le_card hW_sub).trans (Finset.card_union_le A B)
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      by_cases hA : 2 ^ m ≤ A.card
      · refine ⟨A, Finset.filter_subset _ W, hA, fun x hx y hy hxy hcxy ↦ ?_⟩
        exact (Finset.mem_filter.mp hx).2 ⟨y, (Finset.mem_filter.mp hy).1, hxy, hcxy⟩
      · refine ⟨B, Finset.filter_subset _ W, by omega, fun x hx y hy hxy hcxy ↦ ?_⟩
        exact (Finset.mem_filter.mp hy).2 ⟨x, (Finset.mem_filter.mp hx).1, hxy, hcxy⟩
    obtain ⟨S, hSW, hScard, hSnoa⟩ := hS_ex
    let U : Finset (Fin n) := insert v₁ S
    have hv₁S : v₁ ∉ S := fun hv₁ ↦ by
      have := (Finset.mem_filter.mp (hSW hv₁)).2
      simp [v₁] at this
    have hUcard : 2 ^ m < U.card := by rw [Finset.card_insert_of_notMem hv₁S]; omega
    have hUnoa : ∀ x ∈ U, ∀ y ∈ U, ∀ h : D.Adj x y, c ⟨h⟩ ≠ a := by
      intro x hx y hy hxy hcxy
      rcases Finset.mem_insert.mp hx with rfl | hxS <;>
        rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact lt_irrefl v₁ hxy
      · exact hno ⟨v₀, y, ((TauCeti.ArrowWalk.nil v₀).cons ⟨h01⟩).cons ⟨hxy⟩, rfl,
          IsWalkFlash.of_isWalkColorFlash
            ((isWalkColorFlash_cons_iff c a _ ⟨hxy⟩).mpr
              ⟨(isWalkColorFlash_singleton c a ⟨h01⟩).mpr rfl, hcxy⟩)⟩
      · have hx2 : 2 ≤ x.val := (Finset.mem_filter.mp (hSW hxS)).2
        have hlt : x.val < v₁.val := hxy
        simp only [v₁] at hlt; omega
      · exact hSnoa x hxS y hyS hxy hcxy
    let e : Fin U.card ≃o (U : Set (Fin n)) := U.orderIsoOfFin rfl
    let DU := ofLinearOrder (inferInstance : LinearOrder (Fin U.card))
    let φ : DU.Iso (D.induce (U : Set (Fin n))) :=
      { toEquiv := e.toEquiv
        map_rel_iff' := fun {i j} ↦ by
          rw [induce_adj, ofLinearOrder_adj, ofLinearOrder_adj]
          exact e.lt_iff_lt }
    let cU : TauCeti.Assignment DU.AdjHom κ :=
      Iso.pullbackAssignment φ (Assignment.induce c (U : Set (Fin n)))
    have hnoU : ¬ HasFlash DU cU 2 := fun hF ↦
      hno (HasFlash.of_induce ((Iso.hasFlash_iff φ _ 2).mp hF))
    obtain ⟨t', w', hlen', hr'⟩ := ih U.card hUcard cU hnoU
    have hmin_eq : (φ ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hUcard⟩).val = v₁ := by
      have hv₁U : v₁ ∈ U := Finset.mem_insert_self v₁ S
      have hle1 : (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hUcard⟩).val ≤ v₁ := by
        have h0le : (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hUcard⟩ : Fin U.card) ≤
            e.symm ⟨v₁, hv₁U⟩ := Nat.zero_le _
        have hmono : e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hUcard⟩ ≤ ⟨v₁, hv₁U⟩ := by
          simpa [e.apply_symm_apply] using e.monotone h0le
        exact hmono
      have hle2 : v₁ ≤ (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hUcard⟩).val := by
        rcases Finset.mem_insert.mp
            (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hUcard⟩).property with
          heq | hS
        · exact heq.symm.le
        · have h2 : 2 ≤ (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hUcard⟩).val.val :=
            (Finset.mem_filter.mp (hSW hS)).2
          change v₁.val ≤ _
          simp only [v₁]; omega
      exact le_antisymm hle1 hle2
    let w₁ : TauCeti.ArrowWalk D.AdjHom
        (φ ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hUcard⟩).val (φ t').val :=
      walkMapInduce (walkMapIso φ w')
    let w₂ : TauCeti.ArrowWalk D.AdjHom v₁ (φ t').val :=
      @Quiver.Path.cast (Fin n) ⟨D.AdjHom⟩ _ _ _ _ hmin_eq rfl w₁
    have hlen₂ : w₂.length = 1 + m := by
      rw [length_cast_eq, length_walkMapInduce, length_walkMapIso, hlen']
    have hr₂ : IsWalkRainbow c w₂ := by
      rw [isWalkRainbow_iff, walkColors_cast_eq]
      exact (isWalkRainbow_mapInduce_iff c (walkMapIso φ w')).mpr
        ((isWalkRainbow_mapIso_iff φ (Assignment.induce c _) w').mpr hr')
    have hnoa₂ : a ∉ walkColors c w₂ := by
      rw [walkColors_cast_eq]
      intro ha
      obtain ⟨x, y, hxy, hcxy⟩ := mem_walkColors_walkMapInduce_exists c (walkMapIso φ w') ha
      exact hUnoa x.val x.property y.val y.property hxy hcxy
    refine ⟨(φ t').val, ((TauCeti.ArrowWalk.nil v₀).cons ⟨h01⟩).comp w₂, ?_, ?_⟩
    · rw [← length_walkColors c, walkColors_comp, walkColors_cons, walkColors_nil,
        List.length_append, length_walkColors, hlen₂]
      simp; omega
    · exact (isWalkRainbow_nil_cons_comp_iff c ⟨h01⟩ w₂).mpr ⟨hr₂, hnoa₂⟩

/-- **Exact evaluation `f(2, k) = 2 ^ (k - 1)`** for all `1 ≤ k`. -/
theorem transitiveWalkRamseyNumber_two_left {k : ℕ} (hk : 1 ≤ k) :
    transitiveWalkRamseyNumber 2 k = 2 ^ (k - 1) := by
  refine le_antisymm ?_ (pow_le_transitiveWalkRamseyNumber (by omega) hk)
  refine Nat.lt_succ_iff.mp <| transitiveWalkRamseyNumber_lt_iff.mpr fun c ↦ ?_
  by_cases hF : HasFlash (ofLinearOrder (inferInstance : LinearOrder (Fin (2 ^ (k - 1) + 1)))) c 2
  · exact Or.inl hF
  · exact Or.inr (HasRainbow.of_hasRainbowAt
      (hasRainbowAt_min_of_not_hasFlash_two hk (Nat.lt_succ_self _) c hF))

end LowerBoundAndTwo

/-! ### 5. Canonical Open Conjectures and `[Nontrivial]` Witnesses -/

section ConjecturesAndWitnesses

/-- **Lefmann–Rödl–Thomas conjecture**: for all `1 ≤ l` and `1 ≤ k`, the transitive walk-Ramsey
number satisfies `f(l, k) = l ^ (k - 1)`. -/
@[expose] def LefmannRodlThomasConjecture : Prop :=
  ∀ l k : ℕ, 1 ≤ l → 1 ≤ k → transitiveWalkRamseyNumber l k = l ^ (k - 1)

lemma lefmannRodlThomasConjecture_def :
    LefmannRodlThomasConjecture =
      (∀ l k : ℕ, 1 ≤ l → 1 ≤ k → transitiveWalkRamseyNumber l k = l ^ (k - 1)) := rfl

@[grind =] theorem lefmannRodlThomasConjecture_iff :
    LefmannRodlThomasConjecture ↔
      ∀ l k : ℕ, 1 ≤ l → 1 ≤ k → transitiveWalkRamseyNumber l k = l ^ (k - 1) := .rfl

/-- **Tournament walk-Ramsey conjecture**: for all `1 ≤ l` and `1 ≤ k`, the general tournament
walk-Ramsey number satisfies `t(l, k) = l ^ (k - 1)`. -/
@[expose] def TournamentWalkRamseyConjecture : Prop :=
  ∀ l k : ℕ, 1 ≤ l → 1 ≤ k → tournamentWalkRamseyNumber l k = l ^ (k - 1)

lemma tournamentWalkRamseyConjecture_def :
    TournamentWalkRamseyConjecture =
      (∀ l k : ℕ, 1 ≤ l → 1 ≤ k → tournamentWalkRamseyNumber l k = l ^ (k - 1)) := rfl

@[grind =] theorem tournamentWalkRamseyConjecture_iff :
    TournamentWalkRamseyConjecture ↔
      ∀ l k : ℕ, 1 ≤ l → 1 ≤ k → tournamentWalkRamseyNumber l k = l ^ (k - 1) := .rfl

/-- **Tournament path-Ramsey conjecture**: for all `1 ≤ l` and `1 ≤ k`, every `ℕ`-coloring of every
tournament on `l ^ (k - 1) + 1` vertices contains a simple-path `l`-flash or a simple-path
`k`-rainbow. -/
@[expose] def TournamentPathRamseyConjecture : Prop :=
  ∀ l k : ℕ, 1 ≤ l → 1 ≤ k →
    ∀ (T : Digraph (Fin (l ^ (k - 1) + 1))), T.IsTournament →
      ∀ c : TauCeti.Assignment T.AdjHom ℕ, HasPathFlash T c l ∨ HasPathRainbow T c k

lemma tournamentPathRamseyConjecture_def :
    TournamentPathRamseyConjecture =
      (∀ l k : ℕ, 1 ≤ l → 1 ≤ k →
        ∀ (T : Digraph (Fin (l ^ (k - 1) + 1))), T.IsTournament →
          ∀ c : TauCeti.Assignment T.AdjHom ℕ, HasPathFlash T c l ∨ HasPathRainbow T c k) := rfl

@[grind =] theorem tournamentPathRamseyConjecture_iff :
    TournamentPathRamseyConjecture ↔
      ∀ l k : ℕ, 1 ≤ l → 1 ≤ k →
        ∀ (T : Digraph (Fin (l ^ (k - 1) + 1))), T.IsTournament →
          ∀ c : TauCeti.Assignment T.AdjHom ℕ, HasPathFlash T c l ∨ HasPathRainbow T c k := .rfl

/-- Universe-polymorphic characterization of `TournamentPathRamseyConjecture` over all finite vertex
types `V : Type u` and arbitrary color palettes `κ : Type v`. -/
theorem tournamentPathRamseyConjecture_iff_forall_type.{u, v} :
    TournamentPathRamseyConjecture ↔
      ∀ (l k : ℕ), 1 ≤ l → 1 ≤ k →
        ∀ (V : Type u) (κ : Type v) [Fintype V], Fintype.card V = l ^ (k - 1) + 1 →
          ∀ (T : Digraph V), T.IsTournament →
            ∀ c : TauCeti.Assignment T.AdjHom κ, HasPathFlash T c l ∨ HasPathRainbow T c k := by
  constructor
  · intro h l k hl hk V κ _ hcard T hT c
    obtain ⟨c₀, -, -, -, hPF₀, hPR₀, -, -, -, -⟩ := exists_nat_assignment_iff c
    let e : Fin (l ^ (k - 1) + 1) ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    let T' : Digraph (Fin (l ^ (k - 1) + 1)) := ⟨fun a b ↦ T.Adj (e a) (e b)⟩
    let φ : T'.Iso T := { toEquiv := e, map_rel_iff' := .rfl }
    have hT' : T'.IsTournament := φ.isTournament_iff.mpr hT
    rcases h l k hl hk T' hT' (Iso.pullbackAssignment φ c₀) with hF | hR
    · exact Or.inl ((hPF₀ l).mp ((Iso.hasPathFlash_iff φ c₀ l).mp hF))
    · exact Or.inr ((hPR₀ k).mp ((Iso.hasPathRainbow_iff φ c₀ k).mp hR))
  · intro h l k hl hk T hT c
    let Tu : Digraph (ULift.{u} (Fin (l ^ (k - 1) + 1))) := ⟨fun x y ↦ T.Adj x.down y.down⟩
    let φ : Tu.Iso T := isoULift T
    have hTu : Tu.IsTournament := φ.isTournament_iff.mpr hT
    let cu : TauCeti.Assignment Tu.AdjHom (ULift.{v} ℕ) := (Iso.pullbackAssignment φ c).map ULift.up
    rcases h l k hl hk (ULift.{u} (Fin (l ^ (k - 1) + 1))) (ULift.{v} ℕ) (by simp) Tu hTu cu with
      ⟨s, t, w, hp, hlen, hw⟩ | ⟨s, t, w, hp, hlen, hw⟩
    · refine Or.inl ((Iso.hasPathFlash_iff φ c l).mp ⟨s, t, w, hp, hlen, fun x hx y hy ↦ ?_⟩)
      refine ULift.up_injective (hw _ ?_ _ ?_) <;>
        · rw [walkColors_assignment_map]; exact List.mem_map_of_mem ‹_›
    · exact Or.inr ((Iso.hasPathRainbow_iff φ c k).mp
        ⟨s, t, w, hp, hlen, (isWalkRainbow_assignment_map_iff _ ULift.up_injective w).mp hw⟩)

/-- Conditional implication in standard Lean axioms: the tournament path-Ramsey conjecture implies
the tournament walk-Ramsey conjecture. -/
theorem tournamentWalkRamseyConjecture_of_tournamentPathRamseyConjecture
    (h : TournamentPathRamseyConjecture) : TournamentWalkRamseyConjecture := by
  intro l k hl hk
  refine le_antisymm ?_ (pow_le_tournamentWalkRamseyNumber hl hk)
  refine Nat.lt_succ_iff.mp <| tournamentWalkRamseyNumber_lt_iff.mpr fun T hT c ↦ ?_
  exact (h l k hl hk T hT c).imp HasFlash.of_hasPathFlash HasRainbow.of_hasPathRainbow

/-- Conditional implication in standard Lean axioms: the tournament walk-Ramsey conjecture implies
the Lefmann–Rödl–Thomas conjecture for transitive tournaments. -/
theorem lefmannRodlThomasConjecture_of_tournamentWalkRamseyConjecture
    (h : TournamentWalkRamseyConjecture) : LefmannRodlThomasConjecture :=
  fun l k hl hk ↦ le_antisymm
    ((transitiveWalkRamseyNumber_le_tournamentWalkRamseyNumber l k).trans_eq (h l k hl hk))
    (pow_le_transitiveWalkRamseyNumber hl hk)

/-- Concrete `[Nontrivial]` separation witnesses for `IsTransitiveWalkRamsey`,
`IsTournamentWalkRamsey`, `transitiveWalkRamseyNumber`, and `tournamentWalkRamseyNumber`. -/
private theorem exists_walkRamsey_numbers_witnesses :
    Nontrivial (Fin 2) ∧ Nontrivial (Fin 3) ∧
      IsTransitiveWalkRamsey 3 2 2 ∧ ¬ IsTransitiveWalkRamsey 2 2 2 ∧
      IsTournamentWalkRamsey 3 2 2 ∧ ¬ IsTournamentWalkRamsey 2 2 2 ∧
      transitiveWalkRamseyNumber 2 2 = 2 ∧
      tournamentWalkRamseyNumber 2 2 = 2 ∧
      transitiveWalkRamseyNumber 2 3 = 4 := by
  have hf22 : transitiveWalkRamseyNumber 2 2 = 2 := transitiveWalkRamseyNumber_two_right 2
  have ht22 : tournamentWalkRamseyNumber 2 2 = 2 := tournamentWalkRamseyNumber_two_right 2
  have hf23 : transitiveWalkRamseyNumber 2 3 = 4 := by
    simpa using transitiveWalkRamseyNumber_two_left (k := 3) (by omega)
  exact ⟨inferInstance, inferInstance,
    transitiveWalkRamseyNumber_lt_iff.mp (by omega),
    le_transitiveWalkRamseyNumber_iff.mp (by omega),
    tournamentWalkRamseyNumber_lt_iff.mp (by omega),
    le_tournamentWalkRamseyNumber_iff.mp (by omega),
    hf22, ht22, hf23⟩

end ConjecturesAndWitnesses

end PaperLib.Digraph

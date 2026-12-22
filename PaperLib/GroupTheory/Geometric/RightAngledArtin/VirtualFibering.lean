module

public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.Finiteness

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.Coxeter.Length

/-!
# Virtual Algebraic Fibering of Right-Angled Coxeter Groups

Defines virtual algebraic fibering (`Group.VirtuallyFibers`) together with Jankiewicz--Norin--Wise
legal states (`SimpleGraph.IsLegalState`), moves (`SimpleGraph.IsMove`), and legal systems of moves
(`SimpleGraph.IsLegalSystem`) on a simple graph `Γ : SimpleGraph V`.

Proves under standard Lean axioms the Jankiewicz--Norin--Wise virtual algebraic fibering theorem
(`SimpleGraph.RightAngledCoxeterGroup.virtuallyFibers_of_isLegalSystem`): for finite `V`, if `Γ`
admits a legal system of moves, then `W(Γ)` virtually algebraically fibers. Finite generation of
the kernel uses combinatorial peak reduction on height functions defined via a right action of
`W(Γ)` on `(V → ZMod 2) × ℤ`. Includes `[Nontrivial]` positive (`⊥`) and sharpness (`⊤`)
witnesses on `SimpleGraph (Fin 2)`.

## Main declarations

* `Group.VirtuallyFibers`, `Group.virtuallyFibers_def`, `Group.virtuallyFibers_iff`,
  `MulEquiv.virtuallyFibers_iff`, `Group.VirtuallyFibers.of_finiteIndex`,
  `Group.VirtuallyFibers.infinite`, `Group.not_virtuallyFibers_of_finite`.
* `SimpleGraph.IsLegalState`, `SimpleGraph.IsMove`, `SimpleGraph.IsLegalSystem` with
  `@[simp]`/`_def`/`_iff` and graph-isomorphism invariance APIs.
* `SimpleGraph.RightAngledCoxeterGroup.virtuallyFibers_of_isLegalSystem`: JNW virtual algebraic
  fibering theorem.
* `SimpleGraph.isLegalSystem_bot_fin_two`, `SimpleGraph.virtuallyFibers_bot_fin_two`,
  `SimpleGraph.not_virtuallyFibers_top_fin_two`, `SimpleGraph.not_isLegalSystem_top_fin_two`.

## References

* Jean-Francois Lafont, Barry Minemyer, Gangotryi Sorcar, Matthew Stover, Joseph Wells, *High
  dimensional hyperbolic Coxeter groups that virtually fiber*, arXiv:2502.12906 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open TauCeti

/-! ### Virtual algebraic fibering for groups -/

namespace Group

section VirtuallyFibers

/-- A group `G` **virtually algebraically fibers** (or **virtually fibers**) if it admits a
finite-index subgroup `H ≤ G` and a surjective homomorphism `φ : H →* Multiplicative ℤ` whose
kernel `φ.ker` is finitely generated. -/
def VirtuallyFibers (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧
    ∃ φ : H →* Multiplicative ℤ, Function.Surjective φ ∧ Group.FG φ.ker

/-- Definitional formula for `Group.VirtuallyFibers`. -/
theorem virtuallyFibers_def (G : Type*) [Group G] :
    VirtuallyFibers G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧
      ∃ φ : H →* Multiplicative ℤ, Function.Surjective φ ∧ Group.FG φ.ker := Iff.rfl

/-- Characterization of `Group.VirtuallyFibers`. -/
@[simp, grind =]
theorem virtuallyFibers_iff (G : Type*) [Group G] :
    VirtuallyFibers G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧
      ∃ φ : H →* Multiplicative ℤ, Function.Surjective φ ∧ Group.FG φ.ker := Iff.rfl

/-- Any group that virtually fibers is infinite. -/
theorem VirtuallyFibers.infinite {G : Type*} [Group G] (hG : VirtuallyFibers G) : Infinite G := by
  obtain ⟨H, _, φ, hφ, _⟩ := hG; have : Infinite ↥H := Infinite.of_surjective φ hφ
  exact Infinite.of_injective (Subtype.val : ↥H → G) Subtype.coe_injective

/-- No finite group virtually fibers. -/
theorem not_virtuallyFibers_of_finite (G : Type*) [Group G] [Finite G] : ¬ VirtuallyFibers G :=
  fun h ↦ h.infinite.not_finite ‹Finite G›

/-- If a finite-index subgroup `K ≤ G` virtually fibers, then `G` virtually fibers. -/
theorem VirtuallyFibers.of_finiteIndex {G : Type*} [Group G] {K : Subgroup G}
    [K.FiniteIndex] (hK : VirtuallyFibers K) : VirtuallyFibers G := by
  obtain ⟨H₀, hH₀, φ, hφ, _⟩ := hK
  let H : Subgroup G := H₀.map K.subtype
  have hH_rel : H.relIndex K ≠ 0 := by
    rw [Subgroup.relIndex, show H.subgroupOf K = H₀ from
      Subgroup.comap_map_eq_self_of_injective K.subtype_injective H₀]; exact hH₀.index_ne_zero
  have hH_fi : H.FiniteIndex :=
    ⟨by rw [← Subgroup.relIndex_mul_index (Subgroup.map_subtype_le H₀)]
        exact mul_ne_zero hH_rel K.index_ne_zero⟩
  let e : H₀ ≃* H := Subgroup.equivMapOfInjective H₀ K.subtype K.subtype_injective
  let φ' : H →* Multiplicative ℤ := φ.comp e.symm.toMonoidHom
  have hker_eq : φ'.ker = φ.ker.map e.toMonoidHom := by
    ext ⟨x, hx⟩; simp only [MonoidHom.mem_ker, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, φ']
    refine ⟨fun h ↦ ⟨e.symm ⟨x, hx⟩, h, e.apply_symm_apply _⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩; simpa [e.symm_apply_eq.mpr hyx.symm] using hy
  have eKer : φ.ker ≃* φ.ker.map e.toMonoidHom :=
    Subgroup.equivMapOfInjective φ.ker e.toMonoidHom e.injective
  exact ⟨H, hH_fi, φ', hφ.comp e.symm.surjective,
    hker_eq ▸ Group.fg_of_surjective (f := eKer.toMonoidHom) eKer.surjective⟩

/-- Virtual algebraic fibering transfers forward along a group isomorphism `G ≃* G'`. -/
theorem VirtuallyFibers.of_mulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (hG : VirtuallyFibers G) : VirtuallyFibers G' := by
  obtain ⟨H, _, φ, hφ, _⟩ := hG
  let H' : Subgroup G' := H.comap e.symm.toMonoidHom
  let eH : H' ≃* H :=
    { toFun := fun x ↦ ⟨e.symm x.val, x.property⟩, invFun :=
        fun y ↦ ⟨e y.val, by simp [H', y.property]⟩,
      left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp,
      map_mul' := fun _ _ ↦ by ext; simp }
  let φ' : H' →* Multiplicative ℤ := φ.comp eH.toMonoidHom
  let eKer : φ.ker ≃* φ'.ker :=
    { toFun := fun y ↦ ⟨eH.symm y.val, by simpa [φ'] using MonoidHom.mem_ker.mp y.property⟩,
      invFun := fun z ↦ ⟨eH z.val, z.property⟩,
      left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp,
      map_mul' := fun _ _ ↦ by ext; simp }
  exact ⟨H', inferInstance, φ', hφ.comp eH.surjective,
    Group.fg_of_surjective (f := eKer.toMonoidHom) eKer.surjective⟩

end VirtuallyFibers

end Group

/-- Virtual algebraic fibering is invariant under group isomorphisms `G ≃* G'`. -/
theorem MulEquiv.virtuallyFibers_iff {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Group.VirtuallyFibers G ↔ Group.VirtuallyFibers G' :=
  ⟨Group.VirtuallyFibers.of_mulEquiv e, Group.VirtuallyFibers.of_mulEquiv e.symm⟩

/-! ### Jankiewicz--Norin--Wise states, moves, and legal systems -/

namespace SimpleGraph

section JNWDefs

variable {V : Type*}

/-- A state `φ : V → ZMod 2` on a simple graph `Γ` is **legal** if the subgraphs induced by
`φ⁻¹(0)` and `φ⁻¹(1)` are both connected (and in particular nonempty). -/
def IsLegalState (Γ : SimpleGraph V) (φ : V → ZMod 2) : Prop :=
  (Γ.induce {v | φ v = 0}).Connected ∧ (Γ.induce {v | φ v = 1}).Connected

/-- Definitional formula for `SimpleGraph.IsLegalState`. -/
theorem isLegalState_def (Γ : SimpleGraph V) (φ : V → ZMod 2) :
    Γ.IsLegalState φ ↔
      (Γ.induce {v | φ v = 0}).Connected ∧ (Γ.induce {v | φ v = 1}).Connected := Iff.rfl

/-- Characterization of `SimpleGraph.IsLegalState`. -/
@[simp, grind =]
theorem isLegalState_iff (Γ : SimpleGraph V) (φ : V → ZMod 2) :
    Γ.IsLegalState φ ↔
      (Γ.induce {v | φ v = 0}).Connected ∧ (Γ.induce {v | φ v = 1}).Connected := Iff.rfl

/-- The `0`-induced subgraph of a legal state is connected. -/
theorem IsLegalState.connected_zero {Γ : SimpleGraph V} {φ : V → ZMod 2}
    (h : Γ.IsLegalState φ) : (Γ.induce {v | φ v = 0}).Connected := h.1

/-- The `1`-induced subgraph of a legal state is connected. -/
theorem IsLegalState.connected_one {Γ : SimpleGraph V} {φ : V → ZMod 2}
    (h : Γ.IsLegalState φ) : (Γ.induce {v | φ v = 1}).Connected := h.2

/-- Every legal state takes the value `0` at some vertex. -/
theorem IsLegalState.nonempty_zero {Γ : SimpleGraph V} {φ : V → ZMod 2}
    (h : Γ.IsLegalState φ) : Nonempty {v : V // φ v = 0} := h.1.nonempty

/-- Every legal state takes the value `1` at some vertex. -/
theorem IsLegalState.nonempty_one {Γ : SimpleGraph V} {φ : V → ZMod 2}
    (h : Γ.IsLegalState φ) : Nonempty {v : V // φ v = 1} := h.2.nonempty

/-- A graph admitting a legal state has a nonempty vertex type. -/
theorem IsLegalState.nonempty {Γ : SimpleGraph V} {φ : V → ZMod 2} (h : Γ.IsLegalState φ) :
    Nonempty V := ⟨h.nonempty_zero.some.val⟩

/-- Flipping all values of a legal state preserves legality. -/
theorem IsLegalState.add_one {Γ : SimpleGraph V} {φ : V → ZMod 2} (h : Γ.IsLegalState φ) :
    Γ.IsLegalState (fun v ↦ φ v + 1) := by
  have h0 : {v : V | φ v + 1 = 0} = {v : V | φ v = 1} := by ext v; simp [add_eq_zero_iff_eq_neg]
  have h1 : {v : V | φ v + 1 = 1} = {v : V | φ v = 0} := by ext v; simp
  rw [isLegalState_iff, h0, h1]; exact ⟨h.2, h.1⟩

/-- A state `m : V → ZMod 2` is a **move** at `v : V` on `Γ` if `m v = 1` and `m u = 0` for all
neighbors `u` of `v` in `Γ`. -/
def IsMove (Γ : SimpleGraph V) (v : V) (m : V → ZMod 2) : Prop :=
  m v = 1 ∧ ∀ ⦃u : V⦄, Γ.Adj u v → m u = 0

/-- Definitional formula for `SimpleGraph.IsMove`. -/
theorem isMove_def (Γ : SimpleGraph V) (v : V) (m : V → ZMod 2) :
    Γ.IsMove v m ↔ m v = 1 ∧ ∀ ⦃u : V⦄, Γ.Adj u v → m u = 0 := Iff.rfl

/-- Characterization of `SimpleGraph.IsMove`. -/
@[simp, grind =]
theorem isMove_iff (Γ : SimpleGraph V) (v : V) (m : V → ZMod 2) :
    Γ.IsMove v m ↔ m v = 1 ∧ ∀ ⦃u : V⦄, Γ.Adj u v → m u = 0 := Iff.rfl

/-- A move at `v` evaluates to `1` at `v`. -/
theorem IsMove.apply_self {Γ : SimpleGraph V} {v : V} {m : V → ZMod 2} (h : Γ.IsMove v m) :
    m v = 1 := h.1

/-- A move at `v` evaluates to `0` on any neighbor `u` with `Γ.Adj u v`. -/
theorem IsMove.apply_of_adj {Γ : SimpleGraph V} {v : V} {m : V → ZMod 2} (h : Γ.IsMove v m)
    {u : V} (huv : Γ.Adj u v) : m u = 0 := h.2 huv

/-- A move at `v` evaluates to `0` on any neighbor `u` with `Γ.Adj v u`. -/
theorem IsMove.apply_of_adj' {Γ : SimpleGraph V} {v : V} {m : V → ZMod 2} (h : Γ.IsMove v m)
    {u : V} (hvu : Γ.Adj v u) : m u = 0 := h.2 hvu.symm

/-- A pair `(S, m)` is a **legal system of moves** on `Γ` if `m v` is a move at `v` for every
`v : V`, and every state in the orbit `S + AddSubgroup.closure (Set.range m)` is legal. -/
def IsLegalSystem (Γ : SimpleGraph V) (S : V → ZMod 2) (m : V → V → ZMod 2) : Prop :=
  (∀ v, Γ.IsMove v (m v)) ∧
    ∀ c ∈ AddSubgroup.closure (Set.range m), Γ.IsLegalState (S + c)

/-- Definitional formula for `SimpleGraph.IsLegalSystem`. -/
theorem isLegalSystem_def (Γ : SimpleGraph V) (S : V → ZMod 2) (m : V → V → ZMod 2) :
    Γ.IsLegalSystem S m ↔ (∀ v, Γ.IsMove v (m v)) ∧
      ∀ c ∈ AddSubgroup.closure (Set.range m), Γ.IsLegalState (S + c) := Iff.rfl

/-- Characterization of `SimpleGraph.IsLegalSystem`. -/
@[simp, grind =]
theorem isLegalSystem_iff (Γ : SimpleGraph V) (S : V → ZMod 2) (m : V → V → ZMod 2) :
    Γ.IsLegalSystem S m ↔ (∀ v, Γ.IsMove v (m v)) ∧
      ∀ c ∈ AddSubgroup.closure (Set.range m), Γ.IsLegalState (S + c) := Iff.rfl

/-- In a legal system, each `m v` is a move at `v`. -/
theorem IsLegalSystem.isMove {Γ : SimpleGraph V} {S : V → ZMod 2} {m : V → V → ZMod 2}
    (h : Γ.IsLegalSystem S m) (v : V) : Γ.IsMove v (m v) := h.1 v

/-- In a legal system, every translate `S + c` by `c ∈ AddSubgroup.closure (Set.range m)` is a
legal state. -/
theorem IsLegalSystem.isLegalState {Γ : SimpleGraph V} {S : V → ZMod 2} {m : V → V → ZMod 2}
    (h : Γ.IsLegalSystem S m) {c : V → ZMod 2} (hc : c ∈ AddSubgroup.closure (Set.range m)) :
    Γ.IsLegalState (S + c) := h.2 c hc

/-- The initial state `S` of a legal system is a legal state. -/
theorem IsLegalSystem.isLegalState_initial {Γ : SimpleGraph V} {S : V → ZMod 2}
    {m : V → V → ZMod 2} (h : Γ.IsLegalSystem S m) : Γ.IsLegalState S := by
  simpa using h.2 0 (AddSubgroup.zero_mem _)

end JNWDefs

section JNWEquiv

variable {V V' : Type*} {Γ : SimpleGraph V} {Γ' : SimpleGraph V'}

private def induceIsoOfIso (e : Γ ≃g Γ') {U : Set V} {U' : Set V'}
    (hU : ∀ v, v ∈ U ↔ e v ∈ U') : Γ.induce U ≃g Γ'.induce U' where
  toFun x := ⟨e x.val, (hU x.val).mp x.property⟩
  invFun y := ⟨e.symm y.val, (hU (e.symm y.val)).mpr (by simp [y.property])⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_rel_iff' := fun {_ _} ↦ e.map_rel_iff

/-- Legal states are invariant under graph isomorphism. -/
theorem Iso.isLegalState_iff (e : Γ ≃g Γ') (φ : V → ZMod 2) :
    Γ'.IsLegalState (φ ∘ e.symm) ↔ Γ.IsLegalState φ :=
  and_congr (induceIsoOfIso e fun _ ↦ by simp).connected_iff.symm
    (induceIsoOfIso e fun _ ↦ by simp).connected_iff.symm

/-- Moves are invariant under graph isomorphism. -/
theorem Iso.isMove_iff (e : Γ ≃g Γ') (v : V) (m : V → ZMod 2) :
    Γ'.IsMove (e v) (m ∘ e.symm) ↔ Γ.IsMove v m := by
  simp only [SimpleGraph.isMove_iff, Function.comp_apply]
  refine and_congr (by simp) ⟨fun h u huv ↦ by simpa using h (e.map_rel_iff.mpr huv),
    fun h u' hu' ↦ ?_⟩
  have h' := e.symm.map_rel_iff.mpr hu'; rw [e.symm_apply_apply] at h'; simpa using h h'

/-- Legal systems of moves are invariant under graph isomorphism. -/
theorem Iso.isLegalSystem_iff (e : Γ ≃g Γ') (S : V → ZMod 2) (m : V → V → ZMod 2) :
    Γ'.IsLegalSystem (S ∘ e.symm) (fun v' ↦ m (e.symm v') ∘ e.symm) ↔
      Γ.IsLegalSystem S m := by
  rw [SimpleGraph.isLegalSystem_iff, SimpleGraph.isLegalSystem_iff]
  let f : (V → ZMod 2) ≃+ (V' → ZMod 2) :=
    { toFun := fun φ ↦ φ ∘ e.symm, invFun := fun ψ ↦ ψ ∘ e,
      left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp,
      map_add' := fun _ _ ↦ rfl }
  have hrange : Set.range (fun v' ↦ m (e.symm v') ∘ e.symm) = f '' Set.range m := by
    ext ψ; exact ⟨fun ⟨v', h⟩ ↦ ⟨m (e.symm v'), ⟨e.symm v', rfl⟩, h⟩,
      fun ⟨_, ⟨v, rfl⟩, h⟩ ↦ ⟨e v, by ext v'; simp [← h, f]⟩⟩
  have hclos : AddSubgroup.closure (Set.range (fun v' ↦ m (e.symm v') ∘ e.symm)) =
      (AddSubgroup.closure (Set.range m)).map f.toAddMonoidHom := by
    rw [hrange, AddMonoidHom.map_closure]; rfl
  refine and_congr
    ⟨fun h v ↦ (Iso.isMove_iff e v (m v)).mp (by simpa using h (e v)),
      fun h v' ↦ by simpa using
        (Iso.isMove_iff e (e.symm v') (m (e.symm v'))).mpr (h (e.symm v'))⟩ ?_
  rw [hclos]
  refine ⟨fun h c hc ↦ (Iso.isLegalState_iff e (S + c)).mp
    (h (f c) (AddSubgroup.mem_map_of_mem f.toAddMonoidHom hc)), fun h c' hc' ↦ ?_⟩
  rcases AddSubgroup.mem_map.mp hc' with ⟨c, hc, rfl⟩
  exact (Iso.isLegalState_iff e (S + c)).mpr (h c hc)

end JNWEquiv

/-! ### Jankiewicz--Norin--Wise virtual algebraic fibering theorem -/

section JNWTheorem

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [left; right] <;> rfl

section Helpers

variable {V : Type*} (Γ : SimpleGraph V) (S : V → ZMod 2) (m : V → V → ZMod 2)

private lemma moveHom_sq (v : V) :
    Multiplicative.ofAdd (m v) * Multiplicative.ofAdd (m v) = 1 := by
  rw [← ofAdd_add, ← ofAdd_zero]
  exact congrArg Multiplicative.ofAdd (funext fun u ↦ zmod_two_add_self (m v u))

private lemma moveHom_comm {u v : V} (_ : Γ.Adj u v) :
    Commute (Multiplicative.ofAdd (m u)) (Multiplicative.ofAdd (m v)) := Commute.all _ _

private def moveHom : Γ.RightAngledCoxeterGroup →* Multiplicative (V → ZMod 2) :=
  Γ.racgLift (fun v ↦ Multiplicative.ofAdd (m v)) (moveHom_sq m) (moveHom_comm Γ m)

private lemma moveHom_racgSimple (v : V) :
    moveHom Γ m (Γ.racgSimple v) = Multiplicative.ofAdd (m v) :=
  Γ.racgLift_racgSimple _ (moveHom_sq m) (moveHom_comm Γ m) v

private lemma toAdd_moveHom_mem_closure (w : Γ.RightAngledCoxeterGroup) :
    (moveHom Γ m w).toAdd ∈ AddSubgroup.closure (Set.range m) := by
  induction w using Γ.rightAngledCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left w v ih =>
    rw [← Γ.racgSimple_def, map_mul, moveHom_racgSimple, toAdd_mul, toAdd_ofAdd]
    exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨v, rfl⟩) ih

private lemma isLegalState_add_moveHom (hsys : Γ.IsLegalSystem S m)
    (w : Γ.RightAngledCoxeterGroup) : Γ.IsLegalState (S + (moveHom Γ m w).toAdd) :=
  hsys.isLegalState (toAdd_moveHom_mem_closure Γ m w)

private def stepGen (v : V) (x : (V → ZMod 2) × ℤ) : (V → ZMod 2) × ℤ :=
  (x.1 + m v, x.2 + if x.1 v = 0 then 1 else -1)

private lemma stepGen_invol (hsys : Γ.IsLegalSystem S m) (v : V) (x : (V → ZMod 2) × ℤ) :
    stepGen m v (stepGen m v x) = x := by
  rcases x with ⟨φ, k⟩
  have hmv : m v v = 1 := (hsys.isMove v).apply_self
  have hφ : φ + m v + m v = φ := by ext u; simp [add_assoc, zmod_two_add_self]
  rcases zmod_two_eq_zero_or_one (φ v) with h0 | h1 <;>
    simp [stepGen, *, show (1 : ZMod 2) + 1 = 0 by decide]

private lemma stepGen_comm (hsys : Γ.IsLegalSystem S m) {u v : V} (huv : Γ.Adj u v)
    (x : (V → ZMod 2) × ℤ) : stepGen m u (stepGen m v x) = stepGen m v (stepGen m u x) := by
  rcases x with ⟨φ, k⟩
  have hmu : m v u = 0 := (hsys.isMove v).apply_of_adj huv
  have hmv : m u v = 0 := (hsys.isMove u).apply_of_adj huv.symm
  ext w <;> simp [stepGen, hmu, hmv, add_right_comm]

private def stepPerm (hsys : Γ.IsLegalSystem S m) (v : V) : Equiv.Perm ((V → ZMod 2) × ℤ) :=
  ⟨stepGen m v, stepGen m v, stepGen_invol Γ S m hsys v, stepGen_invol Γ S m hsys v⟩

private lemma op_stepPerm_sq (hsys : Γ.IsLegalSystem S m) (v : V) :
    MulOpposite.op (stepPerm Γ S m hsys v) * MulOpposite.op (stepPerm Γ S m hsys v) = 1 := by
  rw [← MulOpposite.op_mul, show stepPerm Γ S m hsys v * stepPerm Γ S m hsys v = 1 from
    Equiv.ext fun x ↦ stepGen_invol Γ S m hsys v x, MulOpposite.op_one]

private lemma op_stepPerm_comm (hsys : Γ.IsLegalSystem S m) {u v : V} (huv : Γ.Adj u v) :
    Commute (MulOpposite.op (stepPerm Γ S m hsys u))
      (MulOpposite.op (stepPerm Γ S m hsys v)) := by
  rw [commute_iff_eq, ← MulOpposite.op_mul, ← MulOpposite.op_mul]
  exact congrArg MulOpposite.op (Equiv.ext fun x ↦ (stepGen_comm Γ S m hsys huv x).symm)

private def actHom (hsys : Γ.IsLegalSystem S m) :
    Γ.RightAngledCoxeterGroup →* (Equiv.Perm ((V → ZMod 2) × ℤ))ᵐᵒᵖ :=
  Γ.racgLift (fun v ↦ MulOpposite.op (stepPerm Γ S m hsys v))
    (op_stepPerm_sq Γ S m hsys) (op_stepPerm_comm Γ S m hsys)

private def ract (hsys : Γ.IsLegalSystem S m) (x : (V → ZMod 2) × ℤ)
    (w : Γ.RightAngledCoxeterGroup) : (V → ZMod 2) × ℤ :=
  MulOpposite.unop (actHom Γ S m hsys w) x

private lemma ract_one (hsys : Γ.IsLegalSystem S m) (x : (V → ZMod 2) × ℤ) :
    ract Γ S m hsys x 1 = x := by simp [ract]

private lemma ract_mul (hsys : Γ.IsLegalSystem S m) (x : (V → ZMod 2) × ℤ)
    (w₁ w₂ : Γ.RightAngledCoxeterGroup) :
    ract Γ S m hsys x (w₁ * w₂) = ract Γ S m hsys (ract Γ S m hsys x w₁) w₂ := by
  simp [ract]

private lemma ract_racgSimple (hsys : Γ.IsLegalSystem S m) (x : (V → ZMod 2) × ℤ) (v : V) :
    ract Γ S m hsys x (Γ.racgSimple v) = stepGen m v x := by
  rw [ract, actHom, Γ.racgLift_racgSimple _ (op_stepPerm_sq Γ S m hsys)
    (op_stepPerm_comm Γ S m hsys) v, MulOpposite.unop_op]; rfl

private lemma ract_fst (hsys : Γ.IsLegalSystem S m) (x : (V → ZMod 2) × ℤ)
    (w : Γ.RightAngledCoxeterGroup) : (ract Γ S m hsys x w).1 = x.1 + (moveHom Γ m w).toAdd := by
  induction w using Γ.rightAngledCoxeterSystem.simple_induction_left generalizing x with
  | one => simp [ract_one]
  | mul_simple_left w v ih =>
    rw [← Γ.racgSimple_def, ract_mul, ract_racgSimple, ih]
    simp [stepGen, moveHom_racgSimple, add_assoc]

private lemma ract_snd_add (hsys : Γ.IsLegalSystem S m) (φ : V → ZMod 2) (k c : ℤ)
    (w : Γ.RightAngledCoxeterGroup) :
    (ract Γ S m hsys (φ, k + c) w).2 = (ract Γ S m hsys (φ, k) w).2 + c := by
  induction w using Γ.rightAngledCoxeterSystem.simple_induction_right with
  | one => simp [ract_one]
  | mul_simple_right w v ih =>
    rw [← Γ.racgSimple_def, ract_mul, ract_mul, ract_racgSimple, ract_racgSimple]
    simp only [stepGen, ract_fst]; rw [ih]; ring

private def height (hsys : Γ.IsLegalSystem S m) (w : Γ.RightAngledCoxeterGroup) : ℤ :=
  (ract Γ S m hsys (S, 0) w).2

private lemma height_one (hsys : Γ.IsLegalSystem S m) : height Γ S m hsys 1 = 0 := by
  simp [height, ract_one]

private def deltaVal (c : ZMod 2) : ℤ := if c = 0 then 1 else -1

private lemma height_mul_racgSimple (hsys : Γ.IsLegalSystem S m)
    (w : Γ.RightAngledCoxeterGroup) (v : V) : height Γ S m hsys (w * Γ.racgSimple v) =
      height Γ S m hsys w + deltaVal ((S + (moveHom Γ m w).toAdd) v) := by
  simp [height, ract_mul, ract_racgSimple, stepGen, ract_fst, deltaVal]

private lemma height_mul_of_mem_ker (hsys : Γ.IsLegalSystem S m)
    {h : Γ.RightAngledCoxeterGroup} (hh : h ∈ (moveHom Γ m).ker)
    (w : Γ.RightAngledCoxeterGroup) :
    height Γ S m hsys (h * w) = height Γ S m hsys h + height Γ S m hsys w := by
  rw [MonoidHom.mem_ker] at hh
  have hprod : ract Γ S m hsys (S, 0) h = (S, height Γ S m hsys h) :=
    Prod.ext (by rw [ract_fst, hh, toAdd_one, add_zero]) rfl
  rw [height, ract_mul, hprod]
  simpa [height, add_comm] using ract_snd_add Γ S m hsys S 0 (height Γ S m hsys h) w

private def heightChar (hsys : Γ.IsLegalSystem S m) :
    (moveHom Γ m).ker →* Multiplicative ℤ where
  toFun h := Multiplicative.ofAdd (height Γ S m hsys h.val)
  map_one' := by simp [height_one]
  map_mul' h₁ h₂ :=
    (congrArg Multiplicative.ofAdd (height_mul_of_mem_ker Γ S m hsys h₁.property h₂.val)).trans
      (ofAdd_add _ _)

private lemma heightChar_apply (hsys : Γ.IsLegalSystem S m) (h : (moveHom Γ m).ker) :
    heightChar Γ S m hsys h = Multiplicative.ofAdd (height Γ S m hsys h.val) := rfl

private noncomputable def walkPairWord {U : Set V} :
    ∀ {a b : U}, (Γ.induce U).Walk a b → List V
  | _, _, .nil => []
  | a, _, .cons (v := b) _ w => b.val :: a.val :: walkPairWord w

private lemma wordProd_walkPairWord {U : Set V} :
    ∀ {a b : U} (w : (Γ.induce U).Walk a b),
      Γ.rightAngledCoxeterSystem.wordProd (walkPairWord Γ w) =
        Γ.racgSimple a.val * Γ.racgSimple b.val
  | a, _, .nil => by simp [walkPairWord]
  | a, _, .cons (v := b) hadj w => by
    have hcomm : Γ.racgSimple b.val * Γ.racgSimple a.val =
        Γ.racgSimple a.val * Γ.racgSimple b.val :=
      (Γ.commute_racgSimple_of_adj hadj.symm).eq
    rw [walkPairWord, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons,
      wordProd_walkPairWord w, ← Γ.racgSimple_def, ← Γ.racgSimple_def, ← mul_assoc, hcomm,
      mul_assoc, ← mul_assoc (Γ.racgSimple b.val), racgSimple_mul_self, one_mul]

private lemma height_walkPairWord_take (hsys : Γ.IsLegalSystem S m)
    {q : Γ.RightAngledCoxeterGroup} {c : ZMod 2} :
    ∀ {a b : {v | (S + (moveHom Γ m q).toAdd) v = c}}
      (w : (Γ.induce {v | (S + (moveHom Γ m q).toAdd) v = c}).Walk a b) (k : ℕ),
      height Γ S m hsys (q * Γ.racgSimple a.val *
          Γ.rightAngledCoxeterSystem.wordProd ((walkPairWord Γ w).take k)) =
        height Γ S m hsys q + deltaVal c ∨
      height Γ S m hsys (q * Γ.racgSimple a.val *
          Γ.rightAngledCoxeterSystem.wordProd ((walkPairWord Γ w).take k)) =
        height Γ S m hsys q + 2 * deltaVal c
  | a, _, .nil, _ => by
    left; simp only [walkPairWord, List.take_nil, CoxeterSystem.wordProd_nil, mul_one]
    rw [height_mul_racgSimple, a.property]
  | a, _, .cons (v := b) hadj w, 0 => by
    left; simp only [List.take_zero, CoxeterSystem.wordProd_nil, mul_one]
    rw [height_mul_racgSimple, a.property]
  | a, _, .cons (v := b) hadj w, 1 => by
    right
    have hma : m a.val b.val = 0 := (hsys.isMove a.val).apply_of_adj hadj.symm
    have hb' : (S + (moveHom Γ m (q * Γ.racgSimple a.val)).toAdd) b.val = c := by
      rw [map_mul, moveHom_racgSimple, toAdd_mul, toAdd_ofAdd, Pi.add_apply, Pi.add_apply,
        ← add_assoc, ← Pi.add_apply, b.property, hma, add_zero]
    simp only [walkPairWord, List.take_succ_cons, List.take_zero, CoxeterSystem.wordProd_singleton,
      ← Γ.racgSimple_def]
    rw [height_mul_racgSimple, hb', height_mul_racgSimple, a.property]; ring
  | a, _, .cons (v := b) hadj w, k + 2 => by
    have hcomm : Γ.racgSimple b.val * Γ.racgSimple a.val =
        Γ.racgSimple a.val * Γ.racgSimple b.val :=
      (Γ.commute_racgSimple_of_adj hadj.symm).eq
    have hstep : q * Γ.racgSimple a.val *
        Γ.rightAngledCoxeterSystem.wordProd ((walkPairWord Γ (.cons hadj w)).take (k + 2)) =
        q * Γ.racgSimple b.val *
          Γ.rightAngledCoxeterSystem.wordProd ((walkPairWord Γ w).take k) := by
      simp only [walkPairWord, List.take_succ_cons, CoxeterSystem.wordProd_cons,
        ← Γ.racgSimple_def, ← mul_assoc]
      rw [mul_assoc q, ← hcomm, ← mul_assoc q, mul_assoc (q * Γ.racgSimple b.val),
        racgSimple_mul_self, mul_one]
    rw [hstep]; exact height_walkPairWord_take hsys w k

private lemma list_split_two {α : Type*} (L : List α) {i : ℕ}
    (hi0 : 1 ≤ i) (hi1 : i < L.length) :
    ∃ (L₁ L₂ : List α) (a b : α), L = L₁ ++ [a, b] ++ L₂ ∧ L₁.length = i - 1 := by
  refine ⟨L.take (i - 1), L.drop (i + 1), L[i - 1], L[i], ?_, by simp; omega⟩
  have h1 := (List.take_append_drop (i - 1) L).symm
  have hdrop : L.drop (i - 1) = L[i - 1] :: L.drop i := by
    simpa [Nat.sub_add_cancel hi0] using (List.getElem_cons_drop (by omega : i - 1 < L.length)).symm
  rw [hdrop, (List.getElem_cons_drop hi1).symm] at h1; simpa [List.append_assoc] using h1

private lemma height_diff_step (hsys : Γ.IsLegalSystem S m) (w : Γ.RightAngledCoxeterGroup)
    (v : V) :
    height Γ S m hsys (w * Γ.racgSimple v) = height Γ S m hsys w + 1 ∨
      height Γ S m hsys (w * Γ.racgSimple v) = height Γ S m hsys w - 1 := by
  rw [height_mul_racgSimple, deltaVal]; split_ifs <;> [left; right] <;> ring

private lemma deltaVal_eq_of_step (hsys : Γ.IsLegalSystem S m) {w : Γ.RightAngledCoxeterGroup}
    {v : V} :
    (height Γ S m hsys (w * Γ.racgSimple v) = height Γ S m hsys w - 1 →
      (S + (moveHom Γ m w).toAdd) v = 1) ∧
    (height Γ S m hsys (w * Γ.racgSimple v) = height Γ S m hsys w + 1 →
      (S + (moveHom Γ m w).toAdd) v = 0) := by
  rw [height_mul_racgSimple, deltaVal]; split_ifs with hz
  · exact ⟨fun h ↦ by omega, fun _ ↦ hz⟩
  · exact ⟨fun _ ↦ (zmod_two_eq_zero_or_one _).resolve_left hz, fun h ↦ by omega⟩

private lemma peak_step_replace (hsys : Γ.IsLegalSystem S m) {L : List V} {M : ℕ} (hM : 2 ≤ M)
    (hbound : ∀ k,
      (height Γ S m hsys (Γ.rightAngledCoxeterSystem.wordProd (L.take k))).natAbs ≤ M)
    {i : ℕ} (hi0 : 1 ≤ i) (hi1 : i < L.length)
    (hpeak : (height Γ S m hsys (Γ.rightAngledCoxeterSystem.wordProd (L.take i))).natAbs = M) :
    ∃ mid L₁ L₂ : List V, ∃ a b : V,
      L = L₁ ++ [a, b] ++ L₂ ∧ L₁.length = i - 1 ∧
      Γ.rightAngledCoxeterSystem.wordProd mid = Γ.racgSimple a * Γ.racgSimple b ∧
      ∀ k, (height Γ S m hsys
        (Γ.rightAngledCoxeterSystem.wordProd (L₁ ++ mid.take k))).natAbs < M := by
  rcases list_split_two L hi0 hi1 with ⟨L₁, L₂, a, b, hL, hL₁len⟩
  let wp := Γ.rightAngledCoxeterSystem.wordProd
  let p := wp L₁; let q := wp (L₁ ++ [a]); let r := wp (L₁ ++ [a, b])
  have hp_le : (height Γ S m hsys p).natAbs ≤ M := by
    have htk : L.take (i - 1) = L₁ := by rw [hL, List.append_assoc, List.take_left' hL₁len]
    simpa [p, ← htk] using hbound (i - 1)
  have hr_le : (height Γ S m hsys r).natAbs ≤ M := by
    simpa [r, ← show L.take (i + 1) = L₁ ++ [a, b] by
      rw [hL, List.take_left' (by simp [hL₁len]; omega)]] using hbound (i + 1)
  have hq_abs : (height Γ S m hsys q).natAbs = M := by
    simpa [q, ← show L.take i = L₁ ++ [a] by
      rw [hL, show L₁ ++ [a, b] ++ L₂ = (L₁ ++ [a]) ++ ([b] ++ L₂) by simp,
        List.take_left' (by simp [hL₁len]; omega)]] using hpeak
  have hq_eq : q = p * Γ.racgSimple a := by
    simp [p, q, wp, CoxeterSystem.wordProd_append, ← Γ.racgSimple_def]
  have hp_eq : p = q * Γ.racgSimple a := by rw [hq_eq, mul_assoc, racgSimple_mul_self, mul_one]
  have hr_eq : r = q * Γ.racgSimple b := by
    simp [q, r, wp, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons, mul_assoc,
      ← Γ.racgSimple_def]
  have hp_diff := hp_eq ▸ height_diff_step Γ S m hsys q a
  have hr_diff := hr_eq ▸ height_diff_step Γ S m hsys q b
  have hstate := isLegalState_add_moveHom Γ S m hsys q
  have hwalk : ∃ (c : ZMod 2) (ha : (S + (moveHom Γ m q).toAdd) a = c)
      (hb : (S + (moveHom Γ m q).toAdd) b = c),
      (height Γ S m hsys q + deltaVal c).natAbs < M ∧
      (height Γ S m hsys q + 2 * deltaVal c).natAbs < M ∧
      Nonempty
        ((Γ.induce {v | (S + (moveHom Γ m q).toAdd) v = c}).Walk ⟨a, ha⟩ ⟨b, hb⟩) := by
    rcases Int.natAbs_eq (height Γ S m hsys q) with hq_pos | hq_neg
    · have hp_val : height Γ S m hsys p = height Γ S m hsys q - 1 := by rcases hp_diff <;> omega
      have hr_val : height Γ S m hsys r = height Γ S m hsys q - 1 := by rcases hr_diff <;> omega
      have ha := (deltaVal_eq_of_step Γ S m hsys).1 (hp_eq ▸ hp_val)
      have hb := (deltaVal_eq_of_step Γ S m hsys).1 (hr_eq ▸ hr_val)
      obtain ⟨w, -⟩ := hstate.connected_one.exists_isPath ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨1, ha, hb, by simp [deltaVal]; omega, by simp [deltaVal]; omega, ⟨w⟩⟩
    · have hp_val : height Γ S m hsys p = height Γ S m hsys q + 1 := by rcases hp_diff <;> omega
      have hr_val : height Γ S m hsys r = height Γ S m hsys q + 1 := by rcases hr_diff <;> omega
      have ha := (deltaVal_eq_of_step Γ S m hsys).2 (hp_eq ▸ hp_val)
      have hb := (deltaVal_eq_of_step Γ S m hsys).2 (hr_eq ▸ hr_val)
      obtain ⟨w, -⟩ := hstate.connected_zero.exists_isPath ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨0, ha, hb, by simp [deltaVal]; omega, by simp [deltaVal]; omega, ⟨w⟩⟩
  rcases hwalk with ⟨c, ha, hb, hd1, hd2, ⟨w⟩⟩
  refine ⟨walkPairWord Γ w, L₁, L₂, a, b, hL, hL₁len, wordProd_walkPairWord Γ w, ?_⟩
  intro k; rw [CoxeterSystem.wordProd_append]
  have hlt : (height Γ S m hsys (q * Γ.racgSimple a *
      Γ.rightAngledCoxeterSystem.wordProd ((walkPairWord Γ w).take k))).natAbs < M := by
    rcases height_walkPairWord_take Γ S m hsys w k with h1 | h2 <;>
      [rw [h1]; rw [h2]] <;> assumption
  simpa [p, wp, ← hp_eq] using hlt

private def peakCount (hsys : Γ.IsLegalSystem S m) (L : List V) (M : ℕ) : ℕ :=
  (List.range (L.length + 1)).countP
    (fun k ↦ (height Γ S m hsys (Γ.rightAngledCoxeterSystem.wordProd (L.take k))).natAbs == M)

private lemma peak_step_decrease (hsys : Γ.IsLegalSystem S m) {L : List V} {M : ℕ} (hM : 2 ≤ M)
    (hend : (height Γ S m hsys (Γ.rightAngledCoxeterSystem.wordProd L)).natAbs ≤ 1)
    (hbound : ∀ k,
      (height Γ S m hsys (Γ.rightAngledCoxeterSystem.wordProd (L.take k))).natAbs ≤ M)
    (hpos : 0 < peakCount Γ S m hsys L M) :
    ∃ L' : List V,
      Γ.rightAngledCoxeterSystem.wordProd L' = Γ.rightAngledCoxeterSystem.wordProd L ∧
      (∀ k,
        (height Γ S m hsys (Γ.rightAngledCoxeterSystem.wordProd (L'.take k))).natAbs ≤ M) ∧
      peakCount Γ S m hsys L' M < peakCount Γ S m hsys L M := by
  let wp := Γ.rightAngledCoxeterSystem.wordProd
  rw [peakCount, List.countP_pos_iff] at hpos; rcases hpos with ⟨i, hi_mem, hi_pred⟩
  have hi_le : i ≤ L.length := Nat.lt_succ_iff.mp (List.mem_range.mp hi_mem)
  have hpeak : (height Γ S m hsys (wp (L.take i))).natAbs = M := by simpa using hi_pred
  have hi0 : 1 ≤ i := by
    by_contra! hlt; have : i = 0 := by omega
    subst this; simp [wp, height_one] at hpeak; omega
  have hi1 : i < L.length := by
    by_contra! hge; have : i = L.length := le_antisymm hi_le hge
    subst this; simp only [wp, List.take_length] at hpeak; omega
  obtain ⟨mid, L₁, L₂, a, b, hL, hL₁len, hmid, hmid_lt⟩ :=
    peak_step_replace Γ S m hsys hM hbound hi0 hi1 hpeak
  let L' := L₁ ++ mid ++ L₂
  have hprod : wp L' = wp L := by
    rw [hL]; simp [L', wp, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons, hmid,
      mul_assoc, ← Γ.racgSimple_def]
  have htake_tail : ∀ j : ℕ, wp (L'.take (L₁.length + mid.length + j)) =
      wp (L.take (L₁.length + 2 + j)) := fun j ↦ by
    have hL'1 : L'.take (L₁.length + mid.length + j) = (L₁ ++ mid) ++ L₂.take j := by
      dsimp only [L']; rw [List.take_append, List.take_of_length_le (by simp), List.length_append,
        Nat.add_sub_cancel_left]
    have hL1 : L.take (L₁.length + 2 + j) = (L₁ ++ [a, b]) ++ L₂.take j := by
      rw [hL, List.take_append, List.take_of_length_le (by simp),
        show (L₁ ++ [a, b]).length = L₁.length + 2 by simp, Nat.add_sub_cancel_left]
    dsimp only [wp]
    rw [hL'1, hL1, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_append,
      CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_append, hmid]
    simp [CoxeterSystem.wordProd_cons, mul_assoc, ← Γ.racgSimple_def]
  have htake_left : ∀ {k : ℕ}, k ≤ L₁.length → L'.take k = L.take k := fun hk ↦ by
    dsimp only [L']; rw [hL, List.append_assoc, List.append_assoc,
      List.take_append_of_le_length hk, List.take_append_of_le_length hk]
  have htake_mid : ∀ {j : ℕ}, j < mid.length →
      L'.take (L₁.length + j) = L₁ ++ mid.take j := fun hj ↦ by
    dsimp only [L']; rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
      Nat.add_sub_cancel_left, List.take_append_of_le_length (by omega)]
  have hbound' : ∀ k, (height Γ S m hsys (wp (L'.take k))).natAbs ≤ M := fun k ↦ by
    by_cases hk1 : k ≤ L₁.length
    · rw [htake_left hk1]; exact hbound k
    · by_cases hk2 : k < L₁.length + mid.length
      · rw [show k = L₁.length + (k - L₁.length) by omega, htake_mid (by omega)]
        exact Nat.le_of_lt (hmid_lt _)
      · have htk := htake_tail (k - (L₁.length + mid.length))
        rw [show L₁.length + mid.length + (k - (L₁.length + mid.length)) = k by omega] at htk
        rw [htk]; exact hbound _
  have hcount : peakCount Γ S m hsys L' M < peakCount Γ S m hsys L M := by
    let P : List V → ℕ → Bool := fun W k ↦ (height Γ S m hsys (wp (W.take k))).natAbs == M
    have hrangeL : List.range (L.length + 1) = List.range L₁.length ++
        ([0, 1].map (L₁.length + ·)) ++
          ((List.range (L₂.length + 1)).map (L₁.length + 2 + ·)) := by
      rw [show L.length + 1 = L₁.length + (2 + (L₂.length + 1)) by
          rw [hL]; simp [List.length_append]; omega,
        List.range_add, List.range_add, List.map_append, List.map_map]
      simp only [show List.range 2 = [0, 1] from rfl, List.append_assoc]
      congr 2; ext x; simp [Nat.add_assoc]
    have hrangeL' : List.range (L'.length + 1) = List.range L₁.length ++
        ((List.range mid.length).map (L₁.length + ·)) ++
          ((List.range (L₂.length + 1)).map (L₁.length + mid.length + ·)) := by
      rw [show L'.length + 1 = L₁.length + (mid.length + (L₂.length + 1)) by
          simp [L', List.length_append]; omega,
        List.range_add, List.range_add, List.map_append, List.map_map]
      simp only [List.append_assoc]; congr 2; ext x; simp [Nat.add_assoc]
    have hleft : (List.range L₁.length).countP (P L') = (List.range L₁.length).countP (P L) :=
      List.countP_congr fun k hk ↦ by simp [P, htake_left (Nat.le_of_lt (List.mem_range.mp hk))]
    have hmid_zero : ((List.range mid.length).map (L₁.length + ·)).countP (P L') = 0 := by
      rw [List.countP_eq_zero]; rintro _ hk; rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩
      have hlt := hmid_lt j; rw [← htake_mid (List.mem_range.mp hj)] at hlt
      simp [P, wp, Nat.ne_of_lt hlt]
    have hmid_pos : 0 < ([0, 1].map (L₁.length + ·)).countP (P L) := List.countP_pos_iff.mpr
      ⟨L₁.length + 1, by simp, by simp [P, show L₁.length + 1 = i by omega, hpeak]⟩
    have hright :
        ((List.range (L₂.length + 1)).map (L₁.length + mid.length + ·)).countP (P L') =
        ((List.range (L₂.length + 1)).map (L₁.length + 2 + ·)).countP (P L) := by
      rw [List.countP_map, List.countP_map]
      exact List.countP_congr fun j _ ↦ by simp [P, Function.comp_apply, htake_tail j]
    change (List.range (L'.length + 1)).countP (P L') < (List.range (L.length + 1)).countP (P L)
    rw [hrangeL, hrangeL', List.countP_append, List.countP_append,
      List.countP_append, List.countP_append, hleft, hmid_zero, hright]; omega
  exact ⟨L', hprod, hbound', hcount⟩

private lemma peak_reduce_one_level (hsys : Γ.IsLegalSystem S m) {M : ℕ} (hM : 2 ≤ M) :
    ∀ (c : ℕ) (L : List V),
      (height Γ S m hsys (Γ.rightAngledCoxeterSystem.wordProd L)).natAbs ≤ 1 →
      (∀ k,
        (height Γ S m hsys (Γ.rightAngledCoxeterSystem.wordProd (L.take k))).natAbs ≤ M) →
      peakCount Γ S m hsys L M ≤ c →
      ∃ L' : List V,
        Γ.rightAngledCoxeterSystem.wordProd L' = Γ.rightAngledCoxeterSystem.wordProd L ∧
        ∀ k,
          (height Γ S m hsys (Γ.rightAngledCoxeterSystem.wordProd (L'.take k))).natAbs ≤ M - 1
  | 0, L, _, hbound, hc => by
    refine ⟨L, rfl, fun k ↦ ?_⟩
    have hne :
        (height Γ S m hsys (Γ.rightAngledCoxeterSystem.wordProd (L.take k))).natAbs ≠ M := by
      intro heq
      have htake : L.take (min k L.length) = L.take k := by
        rcases le_or_gt k L.length with hk | hk <;>
          [rw [Nat.min_eq_left hk]; rw [Nat.min_eq_right hk.le, List.take_length,
            List.take_of_length_le hk.le]]
      have : 0 < peakCount Γ S m hsys L M := List.countP_pos_iff.mpr
        ⟨min k L.length, List.mem_range.mpr (by omega), by simpa [htake] using heq⟩
      omega
    have := hbound k; omega
  | c + 1, L, hend, hbound, hc => by
    by_cases hpos : 0 < peakCount Γ S m hsys L M
    · obtain ⟨L₁, hprod₁, hbound₁, _⟩ :=
        peak_step_decrease Γ S m hsys hM hend hbound hpos
      obtain ⟨L', hprod', hbound'⟩ := peak_reduce_one_level hsys hM c L₁
        (by simpa [hprod₁] using hend) hbound₁ (by omega)
      exact ⟨L', hprod'.trans hprod₁, hbound'⟩
    · exact peak_reduce_one_level hsys hM 0 L hend hbound (by omega)

private lemma peak_reduce_to_one (hsys : Γ.IsLegalSystem S m) :
    ∀ (M : ℕ) (_ : 1 ≤ M) (L : List V),
      (height Γ S m hsys (Γ.rightAngledCoxeterSystem.wordProd L)).natAbs ≤ 1 →
      (∀ k,
        (height Γ S m hsys (Γ.rightAngledCoxeterSystem.wordProd (L.take k))).natAbs ≤ M) →
      ∃ L' : List V,
        Γ.rightAngledCoxeterSystem.wordProd L' = Γ.rightAngledCoxeterSystem.wordProd L ∧
        ∀ k, (height Γ S m hsys (Γ.rightAngledCoxeterSystem.wordProd (L'.take k))).natAbs ≤ 1
  | 0, _, _, _, _ => by omega
  | 1, _, L, _, hbound => ⟨L, rfl, hbound⟩
  | M + 2, _, L, hend, hbound => by
    obtain ⟨L₁, hprod₁, hbound₁⟩ := peak_reduce_one_level Γ S m hsys
      (by omega : 2 ≤ M + 2) (peakCount Γ S m hsys L (M + 2)) L hend hbound le_rfl
    obtain ⟨L', hprod', hbound'⟩ := peak_reduce_to_one hsys (M + 1) (by omega) L₁
      (by simpa [hprod₁] using hend) fun k ↦ le_trans (hbound₁ k) (by omega)
    exact ⟨L', hprod'.trans hprod₁, hbound'⟩

private lemma peak_reduction (hsys : Γ.IsLegalSystem S m) (L : List V)
    (hend : (height Γ S m hsys (Γ.rightAngledCoxeterSystem.wordProd L)).natAbs ≤ 1) :
    ∃ L' : List V,
      Γ.rightAngledCoxeterSystem.wordProd L' = Γ.rightAngledCoxeterSystem.wordProd L ∧
      ∀ k,
        (height Γ S m hsys (Γ.rightAngledCoxeterSystem.wordProd (L'.take k))).natAbs ≤ 1 := by
  let g (k : ℕ) : ℕ :=
    (height Γ S m hsys (Γ.rightAngledCoxeterSystem.wordProd (L.take k))).natAbs
  let B : ℕ → ℕ := Nat.rec 1 fun k acc ↦ max acc (g k)
  have hB : ∀ n, 1 ≤ B n ∧ ∀ k < n, g k ≤ B n := fun n ↦ by
    induction n with
    | zero => exact ⟨le_rfl, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
    | succ n ih => exact ⟨le_trans ih.1 (le_max_left _ _), fun k hk ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (fun h ↦ le_trans (ih.2 k h) (le_max_left _ _))
          (fun h ↦ h ▸ le_max_right _ _)⟩
  have hbound : ∀ k, g k ≤ B (L.length + 1) := fun k ↦ by
    by_cases hk : k < L.length + 1
    · exact (hB _).2 k hk
    · rw [show g k = g L.length by simp [g, List.take_of_length_le (by omega : L.length ≤ k)]]
      exact (hB _).2 L.length (Nat.lt_succ_self _)
  exact peak_reduce_to_one Γ S m hsys (B (L.length + 1)) (hB (L.length + 1)).1 L hend hbound

section FiniteV

variable [Finite V]

private lemma exists_pos_height_mem_ker (hsys : Γ.IsLegalSystem S m) :
    ∃ h : (moveHom Γ m).ker, 0 < height Γ S m hsys h.val := by
  classical
  let nextV (p : Γ.RightAngledCoxeterGroup) : V :=
    ((isLegalState_add_moveHom Γ S m hsys p).nonempty_zero).some.val
  let w : ℕ → Γ.RightAngledCoxeterGroup :=
    Nat.rec 1 fun _ prev ↦ prev * Γ.racgSimple (nextV prev)
  have hw_height : ∀ k : ℕ, height Γ S m hsys (w k) = (k : ℤ) := fun k ↦ by
    induction k with
    | zero => exact height_one Γ S m hsys
    | succ k ih =>
      have hv : (S + (moveHom Γ m (w k)).toAdd) (nextV (w k)) = 0 :=
        ((isLegalState_add_moveHom Γ S m hsys (w k)).nonempty_zero).some.property
      change height Γ S m hsys (w k * Γ.racgSimple (nextV (w k))) = (k + 1 : ℕ)
      rw [height_mul_racgSimple, hv, ih]; simp [deltaVal]
  have : Finite (Multiplicative (V → ZMod 2)) :=
    Equiv.finite_iff Multiplicative.toAdd |>.mpr inferInstance
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun k ↦ moveHom Γ m (w k))
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hker : w j * (w i)⁻¹ ∈ (moveHom Γ m).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hij, mul_inv_cancel]
  have hadd := height_mul_of_mem_ker Γ S m hsys hker (w i)
  rw [inv_mul_cancel_right, hw_height i, hw_height j] at hadd
  exact ⟨⟨w j * (w i)⁻¹, hker⟩, by dsimp only; omega⟩

private lemma exists_addEquiv_int_of_nontrivial_addSubgroup (A : AddSubgroup ℤ) [Nontrivial A] :
    Nonempty (A ≃+ ℤ) := by
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := A)
  have hg0 : g ≠ 0 := fun h0 ↦ by
    obtain ⟨x, hx⟩ := exists_ne (0 : A); obtain ⟨n, hn⟩ := hg x
    dsimp only at hn; rw [h0, zsmul_zero] at hn; exact hx hn.symm
  have hinj : Function.Injective (zmultiplesHom A g) := fun n₁ n₂ hn ↦ by
    have hn' : (n₁ • g : A).val = (n₂ • g : A).val := congrArg Subtype.val hn
    simp only [AddSubgroup.coe_zsmul, smul_eq_mul] at hn'
    exact mul_right_cancel₀ (fun h ↦ hg0 (Subtype.ext h)) hn'
  exact ⟨(AddEquiv.ofBijective (zmultiplesHom A g) ⟨hinj, fun x ↦ hg x⟩).symm⟩

private lemma exists_surjective_hom_ker_eq (hsys : Γ.IsLegalSystem S m) :
    ∃ φ : (moveHom Γ m).ker →* Multiplicative ℤ,
      Function.Surjective φ ∧ φ.ker = (heightChar Γ S m hsys).ker := by
  let ψ : Additive (moveHom Γ m).ker →+ ℤ := (heightChar Γ S m hsys).toAdditiveLeft
  have hA_nontriv : Nontrivial ψ.range := by
    obtain ⟨h, hh⟩ := exists_pos_height_mem_ker Γ S m hsys
    refine ⟨⟨⟨ψ (Additive.ofMul h), ⟨Additive.ofMul h, rfl⟩⟩, 0, fun heq ↦ ?_⟩⟩
    exact hh.ne' (by simpa [ψ, heightChar] using congrArg Subtype.val heq)
  obtain ⟨e⟩ := exists_addEquiv_int_of_nontrivial_addSubgroup ψ.range
  let φ : (moveHom Γ m).ker →* Multiplicative ℤ :=
    (e.toAddMonoidHom.comp ψ.rangeRestrict).toMultiplicativeRight
  refine ⟨φ, fun z ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (e.surjective.comp ψ.rangeRestrict_surjective) z.toAdd
    exact ⟨x.toMul, by simpa [φ] using congrArg Multiplicative.ofAdd hx⟩
  · ext h
    simp only [MonoidHom.mem_ker, φ, AddMonoidHom.coe_toMultiplicativeRight,
      Function.comp_apply, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom]
    refine ⟨fun h1 ↦ Multiplicative.toAdd.injective ?_, fun h1 ↦ ?_⟩
    · have h2 : ψ.rangeRestrict (Additive.ofMul h) = 0 :=
        e.injective (by simpa using congrArg Multiplicative.toAdd h1)
      have h3 : ψ (Additive.ofMul h) = 0 := congrArg Subtype.val h2
      simpa [ψ, heightChar] using h3
    · have h4 : ψ (Additive.ofMul h) = 0 := by
        simpa [ψ, heightChar] using congrArg Multiplicative.toAdd h1
      change Multiplicative.ofAdd (e (ψ.rangeRestrict (Additive.ofMul h))) = 1
      rw [show ψ.rangeRestrict (Additive.ofMul h) = 0 from Subtype.ext h4, map_zero, ofAdd_zero]

private lemma fg_ker_heightChar (hsys : Γ.IsLegalSystem S m) :
    Group.FG (heightChar Γ S m hsys).ker := by
  classical
  let BandZ := {z : ℤ // z.natAbs ≤ 1}
  have hBandZ_fin : Finite BandZ := (((Set.finite_singleton (1 : ℤ)).insert 0).insert (-1)).subset
    (show {z : ℤ | z.natAbs ≤ 1} ⊆ ({-1, 0, 1} : Set ℤ) from fun z hz ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; omega)
    |>.to_subtype
  let BandKey := Multiplicative (V → ZMod 2) × BandZ
  have : Finite (Multiplicative (V → ZMod 2)) :=
    Equiv.finite_iff Multiplicative.toAdd |>.mpr inferInstance
  let rep : BandKey → Γ.RightAngledCoxeterGroup := fun p ↦
    if p.1 = 1 ∧ p.2.val = 0 then 1
    else if h : ∃ w : Γ.RightAngledCoxeterGroup,
        moveHom Γ m w = p.1 ∧ height Γ S m hsys w = p.2.val
      then Classical.choose h else 1
  have hrep_spec : ∀ {w : Γ.RightAngledCoxeterGroup} (hw : (height Γ S m hsys w).natAbs ≤ 1),
      let k : BandKey := (moveHom Γ m w, ⟨height Γ S m hsys w, hw⟩)
      moveHom Γ m (rep k) = moveHom Γ m w ∧
        height Γ S m hsys (rep k) = height Γ S m hsys w := by
    intro w hw k; by_cases hk0 : k.1 = 1 ∧ k.2.val = 0
    · simp only [rep, hk0, and_self, ↓reduceIte, map_one, height_one]
      exact ⟨hk0.1.symm, hk0.2.symm⟩
    · have hex : ∃ u, moveHom Γ m u = k.1 ∧ height Γ S m hsys u = k.2.val := ⟨w, rfl, rfl⟩
      simp only [rep, hk0, ↓reduceIte, hex, ↓reduceDIte]; exact Classical.choose_spec hex
  have hrep_one : rep (1, ⟨0, by decide⟩) = 1 := by simp [rep]
  let Sgen : Set (heightChar Γ S m hsys).ker :=
    {g : (heightChar Γ S m hsys).ker | ∃ (p₁ p₂ : BandKey) (v : V),
      (g.val.val : Γ.RightAngledCoxeterGroup) = rep p₁ * Γ.racgSimple v * (rep p₂)⁻¹}
  have hSgen_fin : Sgen.Finite := ((Set.finite_range
    (fun x : BandKey × V × BandKey ↦ rep x.1 * Γ.racgSimple x.2.1 * (rep x.2.2)⁻¹)).preimage
      (Subtype.coe_injective.comp Subtype.coe_injective).injOn).subset
    fun _ ⟨p₁, p₂, v, hg⟩ ↦ ⟨⟨p₁, v, p₂⟩, hg.symm⟩
  rw [Group.fg_iff]; refine ⟨Sgen, le_antisymm le_top fun g _ ↦ ?_, hSgen_fin⟩
  let h := g.val.val; have hh_ker := g.val.property
  have hh_height : height Γ S m hsys h = 0 :=
    Multiplicative.ofAdd.injective
        (by simpa [heightChar_apply] using MonoidHom.mem_ker.mp g.property)
  obtain ⟨L, hLh⟩ := Γ.rightAngledCoxeterSystem.wordProd_surjective h
  obtain ⟨L', hL'h, hL'bound⟩ := peak_reduction Γ S m hsys L (by simp [hLh, hh_height])
  rw [hLh] at hL'h
  let q (k : ℕ) : Γ.RightAngledCoxeterGroup := Γ.rightAngledCoxeterSystem.wordProd (L'.take k)
  let key (k : ℕ) : BandKey := (moveHom Γ m (q k), ⟨height Γ S m hsys (q k), hL'bound k⟩)
  let r (k : ℕ) : Γ.RightAngledCoxeterGroup := rep (key k)
  have hr_mem : ∀ k, q k * (r k)⁻¹ ∈ (moveHom Γ m).ker ∧
      height Γ S m hsys (q k * (r k)⁻¹) = 0 := fun k ↦ by
    have hspec := hrep_spec (hL'bound k)
    have hker_k : q k * (r k)⁻¹ ∈ (moveHom Γ m).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hspec.1, mul_inv_cancel]
    have hadd := height_mul_of_mem_ker Γ S m hsys hker_k (r k)
    have hr_eq : height Γ S m hsys (r k) = height Γ S m hsys (q k) := hspec.2
    rw [inv_mul_cancel_right, hr_eq] at hadd; exact ⟨hker_k, by omega⟩
  let mkPref (k : ℕ) : (heightChar Γ S m hsys).ker :=
    ⟨⟨q k * (r k)⁻¹, (hr_mem k).1⟩,
      by rw [MonoidHom.mem_ker, heightChar_apply, (hr_mem k).2]; rfl⟩
  have hmkPref_mem : ∀ k ≤ L'.length, mkPref k ∈ Subgroup.closure Sgen := fun k hk ↦ by
    induction k with
    | zero =>
      have h0 : mkPref 0 = 1 := by
        ext; change q 0 * (r 0)⁻¹ = 1; have hq0 : q 0 = 1 := by simp [q]
        simp [r, key, hq0, height_one, hrep_one]
      rw [h0]; exact Subgroup.one_mem _
    | succ k ih =>
      have hq_succ : q (k + 1) = q k * Γ.racgSimple L'[k] := by
        simp only [q, List.take_succ_eq_append_getElem hk, CoxeterSystem.wordProd_append,
          CoxeterSystem.wordProd_singleton, ← Γ.racgSimple_def]
      let step : (heightChar Γ S m hsys).ker := (mkPref k)⁻¹ * mkPref (k + 1)
      have hstep_mem : step ∈ Sgen := ⟨key k, key (k + 1), L'[k], by
        change (q k * (r k)⁻¹)⁻¹ * (q (k + 1) * (r (k + 1))⁻¹) =
          rep (key k) * Γ.racgSimple L'[k] * (rep (key (k + 1)))⁻¹
        rw [hq_succ, mul_inv_rev, inv_inv]; simp only [r, mul_assoc, inv_mul_cancel_left]⟩
      rw [show mkPref (k + 1) = mkPref k * step by simp [step]]
      exact Subgroup.mul_mem _ (ih (Nat.le_of_lt hk)) (Subgroup.subset_closure hstep_mem)
  have hlast : mkPref L'.length = g := by
    ext; have hq_last : q L'.length = h := by simp [q, hL'h]
    change q L'.length * (rep (key L'.length))⁻¹ = h
    rw [show key L'.length = (1, ⟨0, by decide⟩) from by
      ext1 <;> [simpa [key, hq_last] using (MonoidHom.mem_ker.mp hh_ker);
        (ext1; simp [key, hq_last, hh_height])], hq_last, hrep_one, inv_one, mul_one]
  exact hlast ▸ hmkPref_mem L'.length le_rfl

end FiniteV

end Helpers

/-- **Jankiewicz--Norin--Wise Virtual Algebraic Fibering Theorem**: if `Γ` is a finite simple
graph admitting a legal system of moves `(S, m)`, then its Right-Angled Coxeter Group
`Γ.RightAngledCoxeterGroup` virtually algebraically fibers. -/
theorem RightAngledCoxeterGroup.virtuallyFibers_of_isLegalSystem
    {V : Type*} [Finite V] (Γ : SimpleGraph V) {S : V → ZMod 2} {m : V → V → ZMod 2}
    (hsys : Γ.IsLegalSystem S m) : Group.VirtuallyFibers Γ.RightAngledCoxeterGroup := by
  have : Finite (Multiplicative (V → ZMod 2)) :=
    Equiv.finite_iff Multiplicative.toAdd |>.mpr inferInstance
  obtain ⟨φ, hφ_surj, hφ_ker⟩ := exists_surjective_hom_ker_eq Γ S m hsys
  exact ⟨(moveHom Γ m).ker, Subgroup.finiteIndex_ker (moveHom Γ m), φ, hφ_surj,
    hφ_ker ▸ fg_ker_heightChar Γ S m hsys⟩

end JNWTheorem

/-! ### `[Nontrivial]` positive and sharpness witnesses on `SimpleGraph (Fin 2)` -/

section Witnesses

private lemma fin_two_connected_singleton {Γ : SimpleGraph (Fin 2)} {U : Set (Fin 2)}
    (a : Fin 2) (hU : U = {a}) : (Γ.induce U).Connected := by
  subst hU; have : Nonempty ({a} : Set (Fin 2)) := ⟨⟨a, rfl⟩⟩
  have : Subsingleton ({a} : Set (Fin 2)) :=
      ⟨fun x y ↦ Subtype.ext (x.property.trans y.property.symm)⟩
  exact Connected.of_subsingleton

/-- On the edgeless graph `⊥ : SimpleGraph (Fin 2)`, the initial state `![0, 1]` and constant move
`m v = ![1, 1]` form a legal system of moves. -/
theorem isLegalSystem_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).IsLegalSystem ![0, 1] (fun _ ↦ ![1, 1]) := by
  refine ⟨fun v ↦ ⟨by fin_cases v <;> rfl, fun u h ↦ False.elim h⟩, fun c hc ↦ ?_⟩
  have hmem : c = 0 ∨ c = ![1, 1] := by
    induction hc using AddSubgroup.closure_induction with
    | mem x hx => rcases hx with ⟨_, rfl⟩; right; rfl
    | zero => left; rfl
    | add x y _ _ hx hy => rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        [left; right; right; left] <;> [simp; simp; simp; (ext i; fin_cases i <;> rfl)]
    | neg x _ hx =>
      rcases hx with rfl | rfl <;> [left; right] <;> [simp; (ext i; fin_cases i <;> rfl)]
  rcases hmem with rfl | rfl
  · exact ⟨fin_two_connected_singleton 0 (by ext i; fin_cases i <;> decide),
      fin_two_connected_singleton 1 (by ext i; fin_cases i <;> decide)⟩
  · exact ⟨fin_two_connected_singleton 1 (by ext i; fin_cases i <;> decide),
      fin_two_connected_singleton 0 (by ext i; fin_cases i <;> decide)⟩

/-- The Right-Angled Coxeter Group `W(⊥ : SimpleGraph (Fin 2))` (`≅ D_∞`) is nontrivial and
virtually algebraically fibers. -/
theorem virtuallyFibers_bot_fin_two :
    Nontrivial (⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup ∧
      Group.VirtuallyFibers (⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup := by
  refine ⟨⟨⟨(⊥ : SimpleGraph (Fin 2)).racgSimple 0, 1, ?_⟩⟩,
    RightAngledCoxeterGroup.virtuallyFibers_of_isLegalSystem _ isLegalSystem_bot_fin_two⟩
  simp [racgSimple_def]

/-- The Right-Angled Coxeter Group `W(⊤ : SimpleGraph (Fin 2))` (`≅ ZMod 2 × ZMod 2`) is
nontrivial and finite, hence does not virtually algebraically fiber. -/
theorem not_virtuallyFibers_top_fin_two :
    Nontrivial (⊤ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup ∧
      ¬ Group.VirtuallyFibers (⊤ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup := by
  let s0 := (⊤ : SimpleGraph (Fin 2)).racgSimple 0
  let s1 := (⊤ : SimpleGraph (Fin 2)).racgSimple 1
  have hcomm : s0 * s1 = s1 * s0 :=
    ((⊤ : SimpleGraph (Fin 2)).commute_racgSimple_of_adj (by decide)).eq
  have hs0 : s0 * s0 = 1 := (⊤ : SimpleGraph (Fin 2)).racgSimple_mul_self 0
  have hs1 : s1 * s1 = 1 := (⊤ : SimpleGraph (Fin 2)).racgSimple_mul_self 1
  let F : Set (⊤ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup := {1, s0, s1, s0 * s1}
  have hF_all : ∀ w : (⊤ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup, w ∈ F := fun w ↦ by
    induction w using
      (⊤ : SimpleGraph (Fin 2)).rightAngledCoxeterSystem.simple_induction_left with
    | one => simp [F]
    | mul_simple_left w i ih =>
      rw [← racgSimple_def]; fin_cases i
      · change s0 * w ∈ F; rcases ih with rfl | rfl | rfl | rfl <;> simp [F, hs0, ← mul_assoc]
      · change s1 * w ∈ F
        rcases ih with rfl | rfl | rfl | rfl <;> simp [F, hs1, hcomm, ← mul_assoc]
  have : Finite (⊤ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup := Set.finite_univ_iff.mp
    ((((Set.finite_singleton _).insert _).insert _ |>.insert _).subset fun w _ ↦ hF_all w)
  refine ⟨⟨⟨s0, 1, ?_⟩⟩, Group.not_virtuallyFibers_of_finite _⟩
  simp [s0, racgSimple_def]

/-- The complete graph `⊤ : SimpleGraph (Fin 2)` admits no legal system of moves. -/
theorem not_isLegalSystem_top_fin_two (S : Fin 2 → ZMod 2) (m : Fin 2 → Fin 2 → ZMod 2) :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsLegalSystem S m := by
  intro hsys
  have hm00 : m 0 0 = 1 := (hsys.isMove 0).apply_self
  have hm01 : m 0 1 = 0 :=
    (hsys.isMove 0).apply_of_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 1 0)
  have hc : m 0 ∈ AddSubgroup.closure (Set.range m) := AddSubgroup.subset_closure ⟨0, rfl⟩
  obtain ⟨v0, hv0⟩ := hsys.isLegalState_initial.nonempty_zero
  obtain ⟨v1, hv1⟩ := hsys.isLegalState_initial.nonempty_one
  obtain ⟨u0, hu0⟩ := (hsys.isLegalState hc).nonempty_zero
  obtain ⟨u1, hu1⟩ := (hsys.isLegalState hc).nonempty_one
  have hS0 := zmod_two_eq_zero_or_one (S 0); have hS1 := zmod_two_eq_zero_or_one (S 1)
  fin_cases v0 <;> fin_cases v1 <;> fin_cases u0 <;> fin_cases u1 <;> simp_all

end Witnesses

end SimpleGraph

end

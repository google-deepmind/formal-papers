module

public import PaperLib.ModelTheory.Encoding.LogicAction.AlgebraicClosure
public import PaperLib.ModelTheory.Encoding.LogicAction.StructureSpace

import Mathlib.Basic.Denumerable
import Mathlib.Data.Nat.Pairing
import TauCeti.ModelTheory.BackAndForth.Countable
import TauCeti.ModelTheory.BackAndForth.Presentation

/-!
# Sequential Clone Extensions, Code Trajectories, and Limit Configurations

Recursive clone-extension tower (`cloneStage`) with sequential cloning automorphisms and fresh
orbit menus, discrete code space `CloneCode`, stabilizing trajectories `trajVal`, measurable
equivariant limit configurations `limitConfig`, deterministic menu-hit events `GoodSample`, and
a back-and-forth isomorphism criterion under `HasNoAlgebraicity`.

## Main declarations

- `PaperLib.FirstOrder.Language.InjTuple`, `PaperLib.FirstOrder.Language.injOrbitEnumeration`,
  `PaperLib.FirstOrder.Language.injOrbitEnumeration_surjective`: positive-length injective tuple
  enumeration on countable infinite carriers.
- `PaperLib.FirstOrder.Language.CloneStage`, `PaperLib.FirstOrder.Language.cloneStage`,
  `PaperLib.FirstOrder.Language.cloneMenuIdx`,
  `PaperLib.FirstOrder.Language.cloneMenuIdx_spec`: recursive clone-extension tower with
  sequential cloning automorphisms and fresh orbit menus.
- `PaperLib.FirstOrder.Language.CloneCode`, `PaperLib.FirstOrder.Language.trajVal`,
  `PaperLib.FirstOrder.Language.CoinSeparated`, `PaperLib.FirstOrder.Language.sepStage`:
  discrete sample space, stabilizing code trajectories, and eventual coin-separation threshold.
- `PaperLib.FirstOrder.Language.limitConfig`,
  `PaperLib.FirstOrder.Language.measurable_limitConfig`,
  `PaperLib.FirstOrder.Language.limitConfig_smul`: measurable `Equiv.Perm V`-equivariant limit
  configuration map.
- `PaperLib.FirstOrder.Language.MenuTriggered`, `PaperLib.FirstOrder.Language.MenuHit`,
  `PaperLib.FirstOrder.Language.GoodSample`,
  `PaperLib.FirstOrder.Language.goodSample_mem_isoClass`,
  `PaperLib.FirstOrder.Language.exists_goodSample_of_countable_infinite`: deterministic menu-hit
  events and back-and-forth isomorphism criterion on `GoodSample`.

## References

* Clinton Conley, Colin Jahel, Aristotelis Panagiotopoulos, *Quasi-invariant measures
  concentrating on countable structures*, arXiv:2408.07454 (2024) (source licensed under CC BY
  4.0).
-/

public section

universe u v w

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure
  MeasureTheory Set TauCeti
open scoped Pointwise PaperLib.FirstOrder.Language.AutGroup

private theorem ite_pos' {P : Prop} {α : Sort*} {a b : α} (h : P) [Decidable P] :
    (if P then a else b) = a := by split_ifs; rfl

private theorem ite_neg' {P : Prop} {α : Sort*} {a b : α} (h : ¬P) [Decidable P] :
    (if P then a else b) = b := by split_ifs; rfl

private theorem dite_pos' {P : Prop} {α : Sort*} {a : P → α} {b : ¬P → α} (h : P)
    [Decidable P] : (if hp : P then a hp else b hp) = a h := by split_ifs; rfl

private theorem dite_neg' {P : Prop} {α : Sort*} {a : P → α} {b : ¬P → α} (h : ¬P)
    [Decidable P] : (if hp : P then a hp else b hp) = b h := by split_ifs; rfl

/-! ### 1. Positive-Length Injective Tuples and Enumeration -/

/-- Canonical sigma-subtype of positive-length injective tuples `Fin (k + 1) → V`. -/
abbrev InjTuple (V : Type w) : Type w := Σ k : ℕ, {x : Fin (k + 1) → V // Function.Injective x}

private theorem nonempty_injTuple {V : Type w} [Nonempty V] : Nonempty (InjTuple V) :=
  ⟨⟨0, ⟨fun _ ↦ Classical.arbitrary V, fun _ _ _ ↦ Fin.ext (by omega)⟩⟩⟩

/-- Surjective enumeration of all positive-length injective tuples in `V`. -/
noncomputable def injOrbitEnumeration (V : Type w) [Countable V] [Infinite V] : ℕ → InjTuple V :=
  let _ := nonempty_injTuple (V := V); (exists_surjective_nat (InjTuple V)).choose

/-- `injOrbitEnumeration V` hits every positive-length injective tuple in `V`. -/
theorem injOrbitEnumeration_surjective {V : Type w} [Countable V] [Infinite V] :
    Function.Surjective (injOrbitEnumeration V) :=
  let _ := nonempty_injTuple (V := V); (exists_surjective_nat (InjTuple V)).choose_spec

private theorem injTuple_val_of_eq {V : Type w} {t₁ t₂ : InjTuple V} (h : t₁ = t₂)
    (i : Fin (t₁.1 + 1)) :
    t₁.2.val i = t₂.2.val (Fin.cast (congrArg (· + 1) (congrArg Sigma.fst h)) i) := by subst h; rfl

/-! ### 2. Sequential Cloning Automorphisms and Fresh Orbit-Menu Tower -/

/-- One stage of the recursive clone-extension and fresh-menu tower on `V`. -/
structure CloneStage (L : Language.{u, v}) (V : Type w) [L.Structure V] where
  /-- Current vertex pool `G_N`. -/ pool : Finset V
  /-- Doubled vertex pool `Gtilde_N`. -/ doubled : Finset V
  /-- Cloning injection `G_N × Bool → V` onto `Gtilde_N`. -/ cloneMap : pool × Bool → V
  /-- Injectivity of `cloneMap`. -/ cloneMap_injective : Function.Injective cloneMap
  /-- Coin `false` fixes `u ∈ pool`. -/ cloneMap_false : ∀ u : pool, cloneMap (u, false) = u.val
  /-- Membership characterization of `doubled`. -/
  mem_doubled_iff : ∀ v : V, v ∈ doubled ↔ ∃ p : pool × Bool, cloneMap p = v
  /-- Cloning automorphisms for `ε : pool → Bool`. -/ cloneAut : (pool → Bool) → (V ≃[L] V)
  /-- Automorphism action agrees with `cloneMap`. -/
  cloneAut_apply : ∀ (ε : pool → Bool) (u : pool), cloneAut ε u.val = cloneMap (u, ε u)
  /-- Fresh nonempty orbit-menu `A_{N+1}` disjoint from `doubled`. -/ menu : Finset V
  /-- Nonemptiness of `menu`. -/ menu_nonempty : menu.Nonempty
  /-- Disjointness of `doubled` and `menu`. -/ disjoint_doubled_menu : Disjoint doubled menu
  /-- Enumeration `Fin menu.card ≃ menu`. -/ menuEnum : Fin menu.card ≃ menu

section Tower
variable {L : Language.{u, v}} {V : Type w} [L.Structure V]

private theorem exists_cloneFamily_aux (hno : HasNoAlgebraicity L V)
    (G : Finset V) : ∀ K : Finset V, K ⊆ G →
    ∃ (H : Finset V) (y : K → V) (aut : (K → Bool) → (V ≃[L] V)),
      G ⊆ H ∧ Function.Injective y ∧ (∀ u : K, y u ∈ H ∧ y u ∉ G) ∧
      (∀ (ε : K → Bool) (u : K), aut ε u.val = if ε u then y u else u.val) ∧
      (∀ (ε : K → Bool) (z : V), z ∈ G → z ∉ K → aut ε z = z) := by
  classical
  refine Finset.induction (fun _ ↦ ⟨G, fun u ↦ (Finset.notMem_empty _ u.property).elim, fun _ ↦ 1,
    Finset.Subset.rfl, fun u ↦ (Finset.notMem_empty _ u.property).elim,
    fun u ↦ (Finset.notMem_empty _ u.property).elim, fun _ u ↦
        (Finset.notMem_empty _ u.property).elim,
    fun _ _ _ _ ↦ rfl⟩) fun a K haK ih hKG ↦ ?_
  obtain ⟨H, y, aut, hGH, hy_inj, hy_HG, haut_in, haut_out⟩ :=
    ih ((Finset.subset_insert a K).trans hKG)
  have haG : a ∈ G := hKG (Finset.mem_insert_self a K)
  have hex := (hasNoAlgebraicity_iff_forall_infinite_orbit.mp hno (H.erase a) a
    (Finset.notMem_erase _ _)).exists_notMem_finset H
  let y₀ := hex.choose; have hyH : y₀ ∉ H := hex.choose_spec.2
  have hy₀_orb := mem_autOrbit_iff.mp hex.choose_spec.1
  let φ₀ : V ≃[L] V := hy₀_orb.choose
  have hfix {z} (hz : z ∈ H) (hza : z ≠ a) : φ₀ z = z :=
    mem_autFixingSubgroup_iff.mp hy₀_orb.choose_spec.1 _ (Finset.mem_erase.mpr ⟨hza, hz⟩)
  let aK : ↥(insert a K) := ⟨a, Finset.mem_insert_self a K⟩
  let res (ε : ↥(insert a K) → Bool) : K → Bool :=
      fun u ↦ ε ⟨u.val, Finset.mem_insert_of_mem u.property⟩
  let y' : ↥(insert a K) → V := fun u ↦
    if hu : u.val = a then y₀ else y ⟨u.val, (Finset.mem_insert.mp u.property).resolve_left hu⟩
  let aut' : (↥(insert a K) → Bool) → (V ≃[L] V) :=
    fun ε ↦ if ε aK then φ₀.comp (aut (res ε)) else aut (res ε)
  refine ⟨insert y₀ H, y', aut', hGH.trans (Finset.subset_insert _ _), ?_, ?_, ?_, ?_⟩
  · intro u₁ u₂ h; dsimp only [y'] at h; split_ifs at h with h₁ h₂
    exacts [Subtype.ext (h₁.trans h₂.symm), (hyH (h ▸ (hy_HG _).1)).elim,
      (hyH (h.symm ▸ (hy_HG _).1)).elim, Subtype.ext (Subtype.mk.inj (hy_inj h))]
  · intro u; dsimp only [y']; split_ifs
    exacts [⟨Finset.mem_insert_self _ _, fun hg ↦ hyH (hGH hg)⟩,
      ⟨Finset.mem_insert_of_mem (hy_HG _).1, (hy_HG _).2⟩]
  · intro ε u; dsimp only [aut', y']; by_cases hu : u.val = a
    · rw [dite_pos' hu, (Subtype.ext hu.symm : aK = u), hu]
      cases ε u <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact haut_out _ a haG haK
      · change φ₀ (aut (res ε) a) = y₀; rw [haut_out _ a haG haK]
        exact hy₀_orb.choose_spec.2
    · let uK : K := ⟨u.val, (Finset.mem_insert.mp u.property).resolve_left hu⟩
      have hB : φ₀ (aut (res ε) u.val) = aut (res ε) u.val := by
        rw [haut_in (res ε) uK]; split_ifs
        exacts [hfix (hy_HG uK).1 fun h ↦ (hy_HG uK).2 (h ▸ haG),
          hfix (hGH (hKG (Finset.mem_insert_of_mem uK.property))) hu]
      rw [dite_neg' hu]; by_cases hε : ε aK = true
      · rw [ite_pos' hε]; exact hB.trans (haut_in _ uK)
      · rw [ite_neg' hε]; exact haut_in _ uK
  · intro ε z hzG hz; dsimp only [aut']; by_cases hε : ε aK = true
    · rw [ite_pos' hε]
      exact (congrArg φ₀ (haut_out _ z hzG fun h ↦ hz (Finset.mem_insert_of_mem h))).trans
        (hfix (hGH hzG) fun h ↦ hz (h ▸ Finset.mem_insert_self a K))
    · rw [ite_neg' hε]; exact haut_out _ z hzG fun h ↦ hz (Finset.mem_insert_of_mem h)

private theorem exists_menuWitness [Countable V] [Infinite V] (hno : HasNoAlgebraicity L V)
    (doubled : Finset V) (r : ℕ) (b : Fin (injOrbitEnumeration V r).1 → doubled) :
    ∃ a : V, a ∉ doubled ∧ ((∃ (w : V) (ψ : V ≃[L] V), ψ ∘ Fin.snoc (fun i ↦ (b i).val) w =
      (injOrbitEnumeration V r).2.val) →
      ∃ ψ' : V ≃[L] V, ψ' ∘ Fin.snoc (fun i ↦ (b i).val) a = (injOrbitEnumeration V r).2.val) := by
  let _ := Classical.decEq V
  by_cases hex : ∃ (w : V) (ψ : V ≃[L] V),
      ψ ∘ Fin.snoc (fun i ↦ (b i).val) w = (injOrbitEnumeration V r).2.val
  · obtain ⟨w, ψ, hψ⟩ := hex; let Sb : Finset V := Finset.univ.image (fun i ↦ (b i).val)
    have hwnot : w ∉ Sb := fun hw ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hw
      Fin.castSucc_ne_last i (Function.Injective.of_comp
        (hψ.symm ▸ (injOrbitEnumeration V r).2.property) (by simpa using hi))
    obtain ⟨a, ha_orb, had⟩ := (hasNoAlgebraicity_iff_forall_infinite_orbit.mp hno
      Sb w hwnot).exists_notMem_finset doubled
    obtain ⟨g0, hgfix, hg0⟩ := mem_autOrbit_iff.mp ha_orb
    refine ⟨a, had, fun _ ↦ ⟨ψ.comp g0.symm, funext <| Fin.lastCases ?_ fun i ↦ ?_⟩⟩
    · simp only [Function.comp_apply, Fin.snoc_last]; change ψ (g0.symm a) = _
      rw [← hg0, g0.symm_apply_apply]
      simpa using congrFun hψ (Fin.last _)
    · have hfix : g0 (b i).val = (b i).val := mem_autFixingSubgroup_iff.mp hgfix
        (b i).val (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      simp only [Function.comp_apply, Fin.snoc_castSucc]; change ψ (g0.symm (b i).val) = _
      rw [← hfix, g0.symm_apply_apply]; simpa using congrFun hψ i.castSucc
  · obtain ⟨a, had⟩ := Infinite.exists_notMem_finset doubled; exact ⟨a, had, fun h ↦ (hex h).elim⟩

private noncomputable def cloneStep [Countable V] [Infinite V] (hno : HasNoAlgebraicity L V)
    (N : ℕ) (G : Finset V) : CloneStage L V :=
  let _ := Classical.decEq V; let hex := exists_cloneFamily_aux hno G G Finset.Subset.rfl
  let y := hex.choose_spec.choose; let aut := hex.choose_spec.choose_spec.choose
  let hspec := hex.choose_spec.choose_spec.choose_spec
  let cloneMap : G × Bool → V := fun p ↦ if p.2 then y p.1 else p.1.val
  let doubled := Finset.univ.image cloneMap; let z := (Infinite.exists_notMem_finset doubled).choose
  let menu := insert z (Finset.univ.image fun p :
    (Σ r : Fin (N + 1), Fin (injOrbitEnumeration V r.val).1 → doubled) ↦
      (exists_menuWitness hno doubled p.1.val p.2).choose)
  { pool := G, doubled := doubled, cloneMap := cloneMap
    cloneMap_injective := fun ⟨x, bx⟩ ⟨y_, by_⟩ hpq ↦ by
      cases bx <;> cases by_ <;> simp only [cloneMap, Bool.false_eq_true, ↓reduceIte] at hpq
      exacts [Prod.ext (Subtype.ext hpq) rfl,
        ((hspec.2.2.1 y_).2 (by dsimp only [y] at hpq; rw [← hpq]; exact x.property)).elim,
        ((hspec.2.2.1 x).2 (by dsimp only [y] at hpq; rw [hpq]; exact y_.property)).elim,
        Prod.ext (hspec.2.1 hpq) rfl]
    cloneMap_false := fun _ ↦ rfl
    mem_doubled_iff := fun _ ↦ by simp only [doubled, Finset.mem_image, Finset.mem_univ, true_and]
    cloneAut := aut, cloneAut_apply := fun ε u ↦ (hspec.2.2.2.1 ε u).trans (by cases ε u <;> rfl)
    menu := menu, menu_nonempty := ⟨z, Finset.mem_insert_self z _⟩
    disjoint_doubled_menu := Finset.disjoint_left.mpr fun v hv hvm ↦ by
      rcases Finset.mem_insert.mp hvm with rfl | himg
      · exact (Infinite.exists_notMem_finset doubled).choose_spec hv
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp himg
        exact (exists_menuWitness hno doubled p.1.val p.2).choose_spec.1 hv
    menuEnum := (Fin.castOrderIso (Fintype.card_coe menu)).symm.toEquiv.trans
      (Fintype.equivFin menu).symm }

variable [Countable V] [Infinite V]

/-- Recursive clone-extension and fresh-orbit-menu tower `(cloneStage hno N)_{N : ℕ}`. -/
noncomputable def cloneStage (hno : HasNoAlgebraicity L V) : ℕ → CloneStage L V
  | 0 => cloneStep hno 0 ∅
  | N + 1 => cloneStep hno (N + 1) ((cloneStage hno N).doubled.disjUnion
      (cloneStage hno N).menu (cloneStage hno N).disjoint_doubled_menu)

@[simp] theorem cloneStage_zero_pool (hno : HasNoAlgebraicity L V) :
    (cloneStage hno 0).pool = ∅ := by rfl

@[simp, grind =] theorem mem_cloneStage_pool_succ_iff (hno : HasNoAlgebraicity L V)
    (N : ℕ) (v : V) : v ∈ (cloneStage hno (N + 1)).pool ↔
      v ∈ (cloneStage hno N).doubled ∨ v ∈ (cloneStage hno N).menu := by
  dsimp only [cloneStage, cloneStep]; exact Finset.mem_disjUnion

private theorem doubled_subset_pool_succ (hno : HasNoAlgebraicity L V) (N : ℕ) :
    (cloneStage hno N).doubled ⊆ (cloneStage hno (N + 1)).pool :=
  fun _ hv ↦ (mem_cloneStage_pool_succ_iff hno N _).mpr (Or.inl hv)

private theorem menu_subset_pool_succ (hno : HasNoAlgebraicity L V) (N : ℕ) :
    (cloneStage hno N).menu ⊆ (cloneStage hno (N + 1)).pool :=
  fun _ hv ↦ (mem_cloneStage_pool_succ_iff hno N _).mpr (Or.inr hv)

/-- Canonical fresh-menu index witnessing orbit `r ≤ N` over `b`. -/
noncomputable def cloneMenuIdx (hno : HasNoAlgebraicity L V) (N r : ℕ)
    (b : Fin (injOrbitEnumeration V r).1 → (cloneStage hno N).doubled) :
    Fin (cloneStage hno N).menu.card :=
  if hr : r ≤ N then (cloneStage hno N).menuEnum.symm
    ⟨(exists_menuWitness hno (cloneStage hno N).doubled r b).choose, by
      let _ := Classical.decEq V; cases N <;> exact Finset.mem_insert_of_mem
        ((@Finset.mem_image _ _ (Classical.decEq V) _ Finset.univ _).mpr
          ⟨⟨⟨r, Nat.lt_succ_of_le hr⟩, b⟩, Finset.mem_univ _, rfl⟩)⟩
  else ⟨0, (cloneStage hno N).menu_nonempty.card_pos⟩

/-- Realization property of `cloneMenuIdx` when `r ≤ N` and `b` admits an extension. -/
theorem cloneMenuIdx_spec (hno : HasNoAlgebraicity L V) {N r : ℕ} (hr : r ≤ N)
    (b : Fin (injOrbitEnumeration V r).1 → (cloneStage hno N).doubled)
    (hex : ∃ (w : V) (ψ : V ≃[L] V), ψ ∘ Fin.snoc (fun i ↦ (b i).val) w =
      (injOrbitEnumeration V r).2.val) : ∃ ψ' : V ≃[L] V, ψ' ∘ Fin.snoc (fun i ↦ (b i).val)
        ((cloneStage hno N).menuEnum (cloneMenuIdx hno N r b)).val =
      (injOrbitEnumeration V r).2.val := by
  have hm : ((cloneStage hno N).menuEnum (cloneMenuIdx hno N r b)).val =
      (exists_menuWitness hno (cloneStage hno N).doubled r b).choose := by simp [cloneMenuIdx, hr]
  rw [hm]; exact (exists_menuWitness hno (cloneStage hno N).doubled r b).choose_spec.2 hex

end Tower

/-! ### 3. Discrete Code Space, Stabilizing Trajectories, and Limit Configurations -/

/-- Discrete code space `(ℕ × ℕ) × (ℕ → Bool)` encoding arrival, menu slot, and coin flips. -/
@[expose] def CloneCode : Type := (ℕ × ℕ) × (ℕ → Bool)

namespace CloneCode
/-- Construct a `CloneCode` from arrival stage, menu slot, and coin sequence. -/
@[expose] def mk (a s : ℕ) (c : ℕ → Bool) : CloneCode := ((a, s), c)

/-- Arrival stage of `ξ : CloneCode`. -/ @[expose] def arrival (ξ : CloneCode) : ℕ := ξ.1.1

/-- Menu slot index of `ξ : CloneCode`. -/ @[expose] def slot (ξ : CloneCode) : ℕ := ξ.1.2

/-- Infinite coin-flip sequence of `ξ : CloneCode`. -/
@[expose] def coin (ξ : CloneCode) : ℕ → Bool := ξ.2

@[ext] theorem ext {ξ η : CloneCode} (ha : ξ.arrival = η.arrival) (hs : ξ.slot = η.slot)
    (hc : ξ.coin = η.coin) : ξ = η := Prod.ext (Prod.ext ha hs) hc

@[simp, grind =] theorem arrival_mk (a s : ℕ) (c : ℕ → Bool) : (mk a s c).arrival = a := by rfl

@[simp, grind =] theorem slot_mk (a s : ℕ) (c : ℕ → Bool) : (mk a s c).slot = s := by rfl

@[simp, grind =] theorem coin_mk (a s : ℕ) (c : ℕ → Bool) : (mk a s c).coin = c := by rfl

@[simp] theorem mk_arrival_slot_coin (ξ : CloneCode) : mk ξ.arrival ξ.slot ξ.coin = ξ := by rfl

/-- Product measurable space on `CloneCode`. -/
instance instMeasurableSpace : MeasurableSpace CloneCode :=
  inferInstanceAs (MeasurableSpace ((ℕ × ℕ) × (ℕ → Bool)))

/-- `CloneCode` is nonempty. -/
instance instNonempty : Nonempty CloneCode :=
  inferInstanceAs (Nonempty ((ℕ × ℕ) × (ℕ → Bool)))

/-- `CloneCode` is inhabited. -/
instance instInhabited : Inhabited CloneCode :=
  inferInstanceAs (Inhabited ((ℕ × ℕ) × (ℕ → Bool)))

/-- Measurable equivalence identifying `CloneCode` with `(ℕ × ℕ) × (ℕ → Bool)`. -/
def measurableEquiv : CloneCode ≃ᵐ (ℕ × ℕ) × (ℕ → Bool) := MeasurableEquiv.refl _

@[simp, grind =] theorem measurableEquiv_symm_apply (a s : ℕ) (c : ℕ → Bool) :
    measurableEquiv.symm ((a, s), c) = mk a s c := by rfl

@[fun_prop] theorem measurable_arrival : Measurable arrival := measurable_fst.comp measurable_fst

@[fun_prop] theorem measurable_slot : Measurable slot := measurable_snd.comp measurable_fst

@[fun_prop] theorem measurable_coin : Measurable coin := measurable_snd

@[fun_prop] theorem measurable_coin_apply (N : ℕ) :
    Measurable (fun ξ : CloneCode ↦ ξ.coin N) := (measurable_pi_apply N).comp measurable_coin

@[fun_prop] theorem measurable_mk {α : Type*} [MeasurableSpace α] {a s : α → ℕ}
    {c : α → ℕ → Bool} (ha : Measurable a) (hs : Measurable s) (hc : Measurable c) :
    Measurable (fun x ↦ mk (a x) (s x) (c x)) := (ha.prodMk hs).prodMk hc
end CloneCode

section Trajectory
variable {L : Language.{u, v}} {V : Type w} [L.Structure V] [Countable V] [Infinite V]

/-- Totalized vertex trajectory `trajVal hno N ξ ∈ V`. -/
noncomputable def trajVal (hno : HasNoAlgebraicity L V) : ℕ → CloneCode → V
  | 0, _ => Classical.arbitrary V
  | N + 1, ξ => by
      classical
      exact if N = ξ.arrival then ((cloneStage hno N).menuEnum
        ⟨ξ.slot % (cloneStage hno N).menu.card,
          Nat.mod_lt _ (cloneStage hno N).menu_nonempty.card_pos⟩).val
      else if hmem : trajVal hno N ξ ∈ (cloneStage hno N).pool then
        (cloneStage hno N).cloneMap (⟨trajVal hno N ξ, hmem⟩, ξ.coin N)
      else Classical.arbitrary V

/-- For `N ≥ ξ.arrival + 1`, `trajVal hno N ξ` belongs to `(cloneStage hno N).pool`. -/
theorem trajVal_mem_pool (hno : HasNoAlgebraicity L V) :
    ∀ {N : ℕ} {ξ : CloneCode}, ξ.arrival + 1 ≤ N → trajVal hno N ξ ∈ (cloneStage hno N).pool
  | 0, _, hN => (Nat.not_succ_le_zero _ hN).elim
  | N + 1, ξ, hN => by
      classical
      dsimp only [trajVal]; by_cases harr : N = ξ.arrival
      · rw [ite_pos' harr]; exact menu_subset_pool_succ hno N (Subtype.coe_prop _)
      · have hm :=
          trajVal_mem_pool hno (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hN) (Ne.symm harr))
        rw [ite_neg' harr, dite_pos' hm]
        exact doubled_subset_pool_succ hno N (((cloneStage hno N).mem_doubled_iff _).mpr ⟨_, rfl⟩)

@[simp] theorem trajVal_arrival_succ (hno : HasNoAlgebraicity L V) (ξ : CloneCode) :
    trajVal hno (ξ.arrival + 1) ξ = ((cloneStage hno ξ.arrival).menuEnum
      ⟨ξ.slot % (cloneStage hno ξ.arrival).menu.card,
        Nat.mod_lt _ (cloneStage hno ξ.arrival).menu_nonempty.card_pos⟩).val := by
  classical
  change (if ξ.arrival = ξ.arrival then _ else _) = _; rw [ite_pos' rfl]

/-- Recursive step for `trajVal` strictly after `ξ.arrival + 1`. -/
theorem trajVal_succ_of_le (hno : HasNoAlgebraicity L V) {N : ℕ} {ξ : CloneCode}
    (hN : ξ.arrival + 1 ≤ N) : trajVal hno (N + 1) ξ =
      (cloneStage hno N).cloneMap (⟨trajVal hno N ξ, trajVal_mem_pool hno hN⟩, ξ.coin N) := by
  classical
  change (if N = ξ.arrival then _ else if h : _ then _ else _) = _
  rw [ite_neg' (Nat.ne_of_gt hN), dite_pos' (trajVal_mem_pool hno hN)]

/-- For `N ≥ ξ.arrival + 1`, `trajVal hno (N + 1) ξ ∈ (cloneStage hno N).doubled`. -/
theorem trajVal_succ_mem_doubled (hno : HasNoAlgebraicity L V) {N : ℕ} {ξ : CloneCode}
    (hN : ξ.arrival + 1 ≤ N) : trajVal hno (N + 1) ξ ∈ (cloneStage hno N).doubled := by
  rw [trajVal_succ_of_le hno hN]; exact ((cloneStage hno N).mem_doubled_iff _).mpr ⟨_, rfl⟩

private theorem trajVal_congr_prefix (hno : HasNoAlgebraicity L V) :
    ∀ {N : ℕ} {ξ₁ ξ₂ : CloneCode}, ξ₁.arrival = ξ₂.arrival → ξ₁.slot = ξ₂.slot →
      (∀ i < N, ξ₁.coin i = ξ₂.coin i) → trajVal hno N ξ₁ = trajVal hno N ξ₂
  | 0, _, _, _, _, _ => rfl
  | N + 1, ξ₁, ξ₂, ha, hs, hc => by
      classical
      have ih := trajVal_congr_prefix hno ha hs fun i hi ↦ hc i (Nat.lt_succ_of_lt hi)
      dsimp only [trajVal]; simp only [ha, hs, ih, hc N (Nat.lt_succ_self N)]

@[fun_prop] theorem measurable_trajVal [MeasurableSpace V] (hno : HasNoAlgebraicity L V)
    (N : ℕ) : Measurable (trajVal hno N) := by
  let enc : CloneCode → (ℕ × ℕ) × (Fin N → Bool) :=
    fun ξ ↦ ((ξ.arrival, ξ.slot), fun i ↦ ξ.coin i.val)
  let dec : (ℕ × ℕ) × (Fin N → Bool) → V := fun p ↦
    trajVal hno N (CloneCode.mk p.1.1 p.1.2 fun n ↦ if hn : n < N then p.2 ⟨n, hn⟩ else false)
  have heq : trajVal hno N = dec ∘ enc := funext fun ξ ↦ trajVal_congr_prefix hno rfl rfl
    fun i hi ↦ by simp [CloneCode.mk, CloneCode.coin, enc, hi]
  exact heq ▸ Measurable.of_discrete.comp ((CloneCode.measurable_arrival.prodMk
    CloneCode.measurable_slot).prodMk (measurable_pi_iff.mpr fun i ↦
      CloneCode.measurable_coin_apply i.val))

private theorem measurableSet_trajTuple (hno : HasNoAlgebraicity L V) {k : ℕ} (x : Fin k → V)
    (N : ℕ) (P : (Fin k → V) → Prop) :
    MeasurableSet {ω : V → CloneCode | P (fun i ↦ trajVal hno N (ω (x i)))} := by
  let _ : MeasurableSpace V := ⊤; have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  exact (measurable_pi_iff.mpr fun i ↦
    (measurable_trajVal hno N).comp (measurable_pi_apply (x i))) MeasurableSet.of_discrete

end Trajectory

section CoinSeparationAndLimitConfig
variable {L : Language.{u, v}} {V : Type w}

/-- Eventual coin separation for `ω : V → CloneCode`. -/
def CoinSeparated (ω : V → CloneCode) : Prop := ∀ x y : V, x ≠ y →
  ∃ N : ℕ, max (ω x).arrival (ω y).arrival + 1 ≤ N ∧ (ω x).coin N ≠ (ω y).coin N

@[grind =] theorem coinSeparated_iff (ω : V → CloneCode) : CoinSeparated ω ↔ ∀ x y : V, x ≠ y →
    ∃ N : ℕ, max (ω x).arrival (ω y).arrival + 1 ≤ N ∧ (ω x).coin N ≠ (ω y).coin N := by rfl

@[simp] theorem coinSeparated_comp_perm (σ : _root_.Equiv.Perm V) (ω : V → CloneCode) :
    CoinSeparated (fun v ↦ ω (σ.symm v)) ↔ CoinSeparated ω :=
  ⟨fun h x y hxy ↦ by simpa using h (σ x) (σ y) (σ.injective.ne hxy),
    fun h x y hxy ↦ h (σ.symm x) (σ.symm y) (σ.symm.injective.ne hxy)⟩

/-- When `V` is countable, `{ω : V → CloneCode | CoinSeparated ω}` is measurable. -/
@[measurability] theorem measurableSet_coinSeparated [Countable V] :
    MeasurableSet {ω : V → CloneCode | CoinSeparated ω} := by
  have heq : {ω : V → CloneCode | CoinSeparated ω} = ⋂ p : {p : V × V // p.1 ≠ p.2}, ⋃ N : ℕ,
      {ω | max (ω p.val.1).arrival (ω p.val.2).arrival + 1 ≤ N} ∩
        {ω | (ω p.val.1).coin N ≠ (ω p.val.2).coin N} := by ext ω; simp [CoinSeparated]
  exact heq ▸ MeasurableSet.iInter fun ⟨⟨x, y⟩, _⟩ ↦ MeasurableSet.iUnion fun N ↦
    ((((CloneCode.measurable_arrival.comp (measurable_pi_apply x)).max
      (CloneCode.measurable_arrival.comp (measurable_pi_apply y))).add_const 1)
      (measurableSet_Iic (a := N))).inter
    ((((CloneCode.measurable_coin_apply N).comp (measurable_pi_apply x)).prodMk
      ((CloneCode.measurable_coin_apply N).comp (measurable_pi_apply y)))
      (MeasurableSet.of_discrete (s := {q : Bool × Bool | q.1 ≠ q.2})))

/-- Finite-tuple image `Finset V` without requiring `[DecidableEq V]`. -/
noncomputable def finRange {k : ℕ} (x : Fin k → V) : Finset V :=
  @Finset.image (Fin k) V (Classical.decEq V) x Finset.univ

@[simp, grind =] theorem mem_finRange {k : ℕ} (x : Fin k → V) (v : V) :
    v ∈ finRange x ↔ v ∈ Set.range x := by
  let _ := Classical.decEq V; change v ∈ Finset.univ.image x ↔ _; simp [Set.mem_range]

private theorem finRange_snoc_mem {k : ℕ} (x : Fin k → V) (y v : V) :
    v ∈ finRange (Fin.snoc (α := fun _ ↦ V) x y) ↔ v = y ∨ v ∈ finRange x := by
  simp only [mem_finRange, mem_range]
  exact ⟨fun ⟨j, hj⟩ ↦ Fin.lastCases (fun hj ↦ Or.inl (by simpa using hj.symm))
      (fun i hj ↦ Or.inr ⟨i, by simpa using hj⟩) j hj,
    Or.rec (fun hv ↦ ⟨Fin.last k, by simp [hv]⟩) fun ⟨i, hi⟩ ↦ ⟨i.castSucc, by simp [hi]⟩⟩

section SeparationStage
variable [L.Structure V] [Countable V] [Infinite V]

private def IsSepStage (hno : HasNoAlgebraicity L V) (F : Finset V) (ω : V → CloneCode)
    (N : ℕ) : Prop :=
  (∀ x ∈ F, (ω x).arrival + 1 ≤ N) ∧ Set.InjOn (fun x ↦ trajVal hno N (ω x)) F

private theorem trajVal_eq_of_le (hno : HasNoAlgebraicity L V) {ξ₁ ξ₂ : CloneCode} {M N : ℕ}
    (h1 : ξ₁.arrival + 1 ≤ M) (h2 : ξ₂.arrival + 1 ≤ M) (hMN : M ≤ N) :
    trajVal hno N ξ₁ = trajVal hno N ξ₂ → trajVal hno M ξ₁ = trajVal hno M ξ₂ := by
  induction hMN with
  | refl => exact id
  | @step k hk ih => intro heq; rw [trajVal_succ_of_le hno (le_trans h1 hk),
      trajVal_succ_of_le hno (le_trans h2 hk)] at heq; exact ih (congrArg
        (fun p : _ × Bool ↦ p.1.val) ((cloneStage hno k).cloneMap_injective heq))

private theorem isSepStage_of_le (hno : HasNoAlgebraicity L V) {F : Finset V} {ω : V → CloneCode}
    {N M : ℕ} (hN : IsSepStage hno F ω N) (hNM : N ≤ M) : IsSepStage hno F ω M :=
  ⟨fun x hx ↦ le_trans (hN.1 x hx) hNM, fun x hx y hy hxy ↦
    hN.2 hx hy (trajVal_eq_of_le hno (hN.1 x hx) (hN.1 y hy) hNM hxy)⟩

private theorem exists_isSepStage (hno : HasNoAlgebraicity L V) (F : Finset V)
    {ω : V → CloneCode} (hω : CoinSeparated ω) : ∃ N : ℕ, IsSepStage hno F ω N := by
  classical
  let ws (p : V × V) : ℕ := if h : p.1 ≠ p.2 then (hω p.1 p.2 h).choose + 1 else 0
  let N₀ := max (F.sup (fun x ↦ (ω x).arrival + 1)) ((F ×ˢ F).sup ws)
  refine ⟨N₀, fun x hx ↦ le_trans (Finset.le_sup (f := fun z ↦ (ω z).arrival + 1) hx)
    (le_max_left _ _), fun x hx y hy heq ↦ ?_⟩
  by_contra hne; have hs := (hω x y hne).choose_spec; let M := (hω x y hne).choose
  have hws : ws (x, y) = M + 1 := dite_pos' hne
  have hle : M + 1 ≤ N₀ := by
    rw [← hws]; exact le_trans (Finset.le_sup (f := ws) (Finset.mem_product.mpr ⟨hx, hy⟩))
      (le_max_right _ _)
  have hM := trajVal_eq_of_le hno (le_trans (Nat.succ_le_succ (le_max_left _ _))
    (Nat.le_succ_of_le hs.1)) (le_trans (Nat.succ_le_succ (le_max_right _ _))
    (Nat.le_succ_of_le hs.1)) hle heq
  rw [trajVal_succ_of_le hno (le_trans (Nat.succ_le_succ (le_max_left _ _)) hs.1),
    trajVal_succ_of_le hno (le_trans (Nat.succ_le_succ (le_max_right _ _)) hs.1)] at hM
  exact hs.2 (congrArg Prod.snd ((cloneStage hno M).cloneMap_injective hM))

/-- Least stage `N ≥ F.sup (fun x ↦ (ω x).arrival + 1)` separating `trajVal hno N` on `F`. -/
noncomputable def sepStage (hno : HasNoAlgebraicity L V) (F : Finset V) (ω : V → CloneCode) :
    ℕ := by
  classical
  exact if h : ∃ N : ℕ, IsSepStage hno F ω N then Nat.find h else 0

private theorem isSepStage_sepStage (hno : HasNoAlgebraicity L V) {F : Finset V}
    {ω : V → CloneCode} (hω : CoinSeparated ω) : IsSepStage hno F ω (sepStage hno F ω) := by
  classical
  have hex := exists_isSepStage hno F hω; dsimp only [sepStage]; rw [dite_pos' hex]
  exact Nat.find_spec hex

/-- `sepStage` dominates `F.sup (fun x ↦ (ω x).arrival + 1)` on `CoinSeparated ω`. -/
theorem sepStage_ge (hno : HasNoAlgebraicity L V) {F : Finset V} {ω : V → CloneCode}
    (hω : CoinSeparated ω) : F.sup (fun x ↦ (ω x).arrival + 1) ≤ sepStage hno F ω :=
  Finset.sup_le (isSepStage_sepStage hno hω).1

/-- Each vertex arrival plus one is bounded by `sepStage` on `CoinSeparated ω`. -/
theorem arrival_succ_le_sepStage (hno : HasNoAlgebraicity L V) {F : Finset V} {ω : V → CloneCode}
    (hω : CoinSeparated ω) {x : V} (hx : x ∈ F) : (ω x).arrival + 1 ≤ sepStage hno F ω :=
  (isSepStage_sepStage hno hω).1 x hx

/-- Above `sepStage hno F ω`, `trajVal hno N (ω ·)` is injective on `F`. -/
theorem injOn_trajVal_of_sepStage_le (hno : HasNoAlgebraicity L V) {F : Finset V}
    {ω : V → CloneCode} (hω : CoinSeparated ω) {N : ℕ} (hN : sepStage hno F ω ≤ N) :
    Set.InjOn (fun x ↦ trajVal hno N (ω x)) F :=
  (isSepStage_of_le hno (isSepStage_sepStage hno hω) hN).2

/-- Minimality bound for `sepStage hno F ω`. -/
theorem sepStage_le_of_injOn (hno : HasNoAlgebraicity L V) {F : Finset V} {ω : V → CloneCode}
    {N : ℕ} (harr : ∀ x ∈ F, (ω x).arrival + 1 ≤ N)
    (hinj : Set.InjOn (fun x ↦ trajVal hno N (ω x)) F) : sepStage hno F ω ≤ N := by
  classical
  have hex : ∃ M, IsSepStage hno F ω M := ⟨N, harr, hinj⟩
  dsimp only [sepStage]; rw [dite_pos' hex]; exact Nat.find_min' hex ⟨harr, hinj⟩

/-- Monotonicity of `sepStage` in the finite vertex set `F`. -/
theorem sepStage_mono (hno : HasNoAlgebraicity L V) {F₁ F₂ : Finset V} (hsub : F₁ ⊆ F₂)
    {ω : V → CloneCode} (hω : CoinSeparated ω) : sepStage hno F₁ ω ≤ sepStage hno F₂ ω :=
  sepStage_le_of_injOn hno (fun _ hx ↦ arrival_succ_le_sepStage hno hω (hsub hx))
    ((injOn_trajVal_of_sepStage_le hno hω le_rfl).mono hsub)

/-- One-step automorphism stabilization along a trajectory above `sepStage hno F ω`. -/
theorem exists_equiv_trajVal_succ (hno : HasNoAlgebraicity L V) {F : Finset V}
    {ω : V → CloneCode} (hω : CoinSeparated ω) {N : ℕ} (hN : sepStage hno F ω ≤ N) :
    ∃ Φ : V ≃[L] V, ∀ x ∈ F, Φ (trajVal hno N (ω x)) = trajVal hno (N + 1) (ω x) := by
  classical
  have hst := isSepStage_of_le hno (isSepStage_sepStage hno hω) hN
  let ε : (cloneStage hno N).pool → Bool := fun u ↦
    if h : ∃ x ∈ F, trajVal hno N (ω x) = u.val then (ω h.choose).coin N else false
  refine ⟨(cloneStage hno N).cloneAut ε, fun x hx ↦ ?_⟩
  let u : (cloneStage hno N).pool := ⟨trajVal hno N (ω x), trajVal_mem_pool hno (hst.1 x hx)⟩
  have hex : ∃ y ∈ F, trajVal hno N (ω y) = u.val := ⟨x, hx, rfl⟩
  have hε : ε u = (ω x).coin N := by
    dsimp only [ε]; rw [dite_pos' hex, hst.2 hex.choose_spec.1 hx hex.choose_spec.2]
  rw [show trajVal hno N (ω x) = u.val from rfl, (cloneStage hno N).cloneAut_apply ε u, hε,
    trajVal_succ_of_le hno (hst.1 x hx)]

/-- Multi-step automorphism stabilization between any two stages `N₁, N₂ ≥ sepStage hno F ω`. -/
theorem exists_equiv_trajVal_of_le (hno : HasNoAlgebraicity L V) {F : Finset V}
    {ω : V → CloneCode} (hω : CoinSeparated ω) {N₁ N₂ : ℕ}
    (hN₁ : sepStage hno F ω ≤ N₁) (hN₂ : sepStage hno F ω ≤ N₂) :
    ∃ Φ : V ≃[L] V, ∀ x ∈ F, Φ (trajVal hno N₁ (ω x)) = trajVal hno N₂ (ω x) := by
  have up {A B : ℕ} (hA : sepStage hno F ω ≤ A) (hAB : A ≤ B) :
      ∃ Φ : V ≃[L] V, ∀ x ∈ F, Φ (trajVal hno A (ω x)) = trajVal hno B (ω x) := by
    induction hAB with
    | refl => exact ⟨Language.Equiv.refl L V, fun _ _ ↦ rfl⟩
    | @step B hB ih =>
        obtain ⟨Φ₁, h₁⟩ := ih; obtain ⟨Φ₂, h₂⟩ := exists_equiv_trajVal_succ hno hω (hA.trans hB)
        exact ⟨Φ₂.comp Φ₁, fun x hx ↦ by change Φ₂ (Φ₁ _) = _; rw [h₁ x hx, h₂ x hx]⟩
  rcases le_total N₁ N₂ with h | h
  · exact up hN₁ h
  · obtain ⟨Φ, hΦ⟩ := up hN₂ h; exact ⟨Φ.symm, fun x hx ↦ by rw [← hΦ x hx, Φ.symm_apply_apply]⟩

private theorem sepStage_eq_of_iff (hno : HasNoAlgebraicity L V) {F₁ F₂ : Finset V}
    {ω₁ ω₂ : V → CloneCode} (hiff : ∀ N : ℕ, IsSepStage hno F₁ ω₁ N ↔ IsSepStage hno F₂ ω₂ N) :
    sepStage hno F₁ ω₁ = sepStage hno F₂ ω₂ := by
  classical
  simp only [sepStage]; have hex := exists_congr hiff
  by_cases h₁ : ∃ N, IsSepStage hno F₁ ω₁ N
  · have h₂ := hex.mp h₁; rw [dite_pos' h₁, dite_pos' h₂]
    exact le_antisymm (Nat.find_min' h₁ ((hiff _).mpr (Nat.find_spec h₂)))
      (Nat.find_min' h₂ ((hiff _).mp (Nat.find_spec h₁)))
  · rw [dite_neg' h₁, dite_neg' (fun h' ↦ h₁ (hex.mpr h'))]

/-- Congruence of `sepStage` for samples agreeing on `F`. -/
theorem sepStage_congr (hno : HasNoAlgebraicity L V) {F : Finset V} {ω₁ ω₂ : V → CloneCode}
    (h : ∀ x ∈ F, ω₁ x = ω₂ x) : sepStage hno F ω₁ = sepStage hno F ω₂ :=
  sepStage_eq_of_iff hno fun _ ↦ and_congr (forall₂_congr fun x hx ↦ by rw [h x hx])
    ⟨fun hi x hx y hy e ↦ hi hx hy (by dsimp only at e ⊢; rwa [h x hx, h y hy]),
      fun hi x hx y hy e ↦ hi hx hy (by dsimp only at e ⊢; rwa [← h x hx, ← h y hy])⟩

/-- Equivariance of `sepStage` under permutations of `V`. -/
theorem sepStage_perm (hno : HasNoAlgebraicity L V) (σ : _root_.Equiv.Perm V) (F : Finset V)
    (ω : V → CloneCode) :
    sepStage hno F (fun v ↦ ω (σ.symm v)) = sepStage hno (F.map σ.symm.toEmbedding) ω :=
  sepStage_eq_of_iff hno fun _ ↦ ⟨fun ⟨ha, hi⟩ ↦
    ⟨fun _ hw ↦ let ⟨x, hx, he⟩ := Finset.mem_map.mp hw; he ▸ ha x hx, fun _ hw₁ _ hw₂ e ↦
      let ⟨x₁, hx₁, he₁⟩ := Finset.mem_map.mp hw₁; let ⟨x₂, hx₂, he₂⟩ := Finset.mem_map.mp hw₂
      he₁ ▸ he₂ ▸ congrArg σ.symm (hi hx₁ hx₂ (by simpa [← he₁, ← he₂] using e))⟩,
    fun ⟨ha, hi⟩ ↦ ⟨fun x hx ↦ ha _ (Finset.mem_map_of_mem _ hx), fun _ hx₁ _ hx₂ e ↦
      σ.symm.injective (hi (Finset.mem_map_of_mem _ hx₁) (Finset.mem_map_of_mem _ hx₂) e)⟩⟩

private theorem measurableSet_isSepStage (hno : HasNoAlgebraicity L V) (F : Finset V) (N : ℕ) :
    MeasurableSet {ω : V → CloneCode | IsSepStage hno F ω N} := by
  classical
  have heq : {ω : V → CloneCode | IsSepStage hno F ω N} =
      (⋂ x ∈ F, {ω : V → CloneCode | (ω x).arrival + 1 ≤ N}) ∩ ⋂ p ∈ F.offDiag,
        {ω : V → CloneCode | trajVal hno N (ω p.1) ≠ trajVal hno N (ω p.2)} := by
    ext ω; simp only [IsSepStage, mem_inter_iff, mem_iInter, mem_ofPred_eq, Finset.mem_offDiag]
    exact ⟨fun ⟨ha, hi⟩ ↦ ⟨ha, fun p ⟨h1, h2, hn⟩ h ↦ hn (hi h1 h2 h)⟩,
      fun ⟨ha, hi⟩ ↦ ⟨ha, fun x hx y hy h ↦ by_contra fun hn ↦ hi (x, y) ⟨hx, hy, hn⟩ h⟩⟩
  rw [heq]; exact (F.measurableSet_biInter fun x _ ↦
    ((CloneCode.measurable_arrival.comp (measurable_pi_apply x)).add_const 1)
      (measurableSet_Iic (a := N))).inter (F.offDiag.measurableSet_biInter fun p _ ↦
        measurableSet_trajTuple hno ![p.1, p.2] N fun t ↦ t 0 ≠ t 1)

@[fun_prop] theorem measurable_sepStage (hno : HasNoAlgebraicity L V) (F : Finset V) :
    Measurable (sepStage hno F) := by
  classical
  refine measurable_to_countable' fun N ↦ ?_
  have hpre : sepStage hno F ⁻¹' {N} = ({ω | IsSepStage hno F ω N} \
      ⋃ M < N, {ω | IsSepStage hno F ω M}) ∪
      (if N = 0 then (⋃ M : ℕ, {ω | IsSepStage hno F ω M})ᶜ else ∅) := by
    ext ω; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_sdiff, mem_iUnion,
      mem_ofPred_eq, sepStage]
    by_cases h : ∃ M, IsSepStage hno F ω M
    · rw [dite_pos' h, Nat.find_eq_iff]; by_cases hN : N = 0 <;> simp [hN, h]
    · rw [dite_neg' h]; have h' := not_exists.mp h; by_cases hN : N = 0
      · simp [hN, h']
      · simp [hN, Ne.symm hN, h']
  rw [hpre]; refine ((measurableSet_isSepStage hno F N).diff
    (MeasurableSet.iUnion fun M ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_isSepStage hno F M)).union ?_
  by_cases hN : N = 0
  · rw [ite_pos' hN]; exact (MeasurableSet.iUnion (measurableSet_isSepStage hno F)).compl
  · rw [ite_neg' hN]; exact MeasurableSet.empty

@[instance_reducible]
private noncomputable def limitRelStructure (hno : HasNoAlgebraicity L V)
    (ω : V → CloneCode) : L.Structure V where
  funMap _ _ := Classical.arbitrary V
  RelMap R x := @Structure.RelMap L V _ _ R
    (fun i ↦ trajVal hno (sepStage hno (finRange x) ω) (ω (x i)))

/-- Limit relational configuration along trajectories (`false` off `CoinSeparated`). -/
noncomputable def limitConfig (hno : HasNoAlgebraicity L V) (ω : V → CloneCode) :
    RelationalConfiguration L V := by
  classical
  exact if CoinSeparated ω then @RelationalConfiguration.ofStructure L V (limitRelStructure hno ω)
  else RelationalConfiguration.mk fun _ ↦ false

/-- Evaluation of `limitConfig hno ω` when `CoinSeparated ω` holds. -/
theorem eval_limitConfig_of_coinSeparated (hno : HasNoAlgebraicity L V) {ω : V → CloneCode}
    (hω : CoinSeparated ω) {n : ℕ} (R : L.Relations n) (x : Fin n → V) :
    (limitConfig hno ω).eval (RelationalConfiguration.atom R x) = true ↔
      @Structure.RelMap L V _ n R
        (fun i ↦ trajVal hno (sepStage hno (finRange x) ω) (ω (x i))) := by
  classical
  dsimp only [limitConfig]; rw [ite_pos' hω, @RelationalConfiguration.eval_ofStructure L V
    (limitRelStructure hno ω) n R x]; exact decide_eq_true_iff

/-- Off `CoinSeparated`, `limitConfig hno ω` evaluates every atom to `false`. -/
theorem eval_limitConfig_of_not_coinSeparated (hno : HasNoAlgebraicity L V) {ω : V → CloneCode}
    (hω : ¬ CoinSeparated ω) (a : RelationalConfiguration.Atom L V) :
    (limitConfig hno ω).eval a = false := by
  classical
  dsimp only [limitConfig]; rw [ite_neg' hω, RelationalConfiguration.eval_mk]

/-- Evaluation of `limitConfig hno ω` stabilizes at every `N ≥ sepStage hno (finRange x) ω`. -/
theorem eval_limitConfig_eq_of_le (hno : HasNoAlgebraicity L V) {ω : V → CloneCode}
    (hω : CoinSeparated ω) {n : ℕ} (R : L.Relations n) (x : Fin n → V) {N : ℕ}
    (hN : sepStage hno (finRange x) ω ≤ N) :
    (limitConfig hno ω).eval (RelationalConfiguration.atom R x) = true ↔
      @Structure.RelMap L V _ n R (fun i ↦ trajVal hno N (ω (x i))) := by
  rw [eval_limitConfig_of_coinSeparated hno hω R x]
  obtain ⟨Φ, hΦ⟩ := exists_equiv_trajVal_of_le hno hω le_rfl hN
  rw [← (funext fun i ↦ hΦ (x i) ((mem_finRange x _).mpr ⟨i, rfl⟩) :
    (fun i ↦ Φ (trajVal hno (sepStage hno (finRange x) ω) (ω (x i)))) =
      fun i ↦ trajVal hno N (ω (x i)))]
  exact (Φ.map_rel R _).symm

/-- Relation interpretation in `(limitConfig hno ω).toStructure` above `sepStage`. -/
theorem relMap_limitConfig_toStructure_iff [L.IsRelational] (hno : HasNoAlgebraicity L V)
    {ω : V → CloneCode} (hω : CoinSeparated ω) {n : ℕ} (R : L.Relations n)
    (x : Fin n → V) {N : ℕ} (hN : sepStage hno (finRange x) ω ≤ N) :
    @Structure.RelMap L V (limitConfig hno ω).toStructure n R x ↔
      @Structure.RelMap L V _ n R (fun i ↦ trajVal hno N (ω (x i))) :=
  (RelationalConfiguration.toStructure_relMap _ R x).trans
    (eval_limitConfig_eq_of_le hno hω R x hN)

@[fun_prop] theorem measurable_limitConfig (hno : HasNoAlgebraicity L V) :
    Measurable (limitConfig hno) := by
  classical
  refine RelationalConfiguration.measurable_iff.mpr fun a ↦ ?_
  induction a using RelationalConfiguration.Atom.induction_atom with | h R x =>
  refine measurable_to_countable' fun b ↦ ?_
  let T : Set (V → CloneCode) := {ω | CoinSeparated ω} ∩ ⋃ N : ℕ,
    {ω | sepStage hno (finRange x) ω = N} ∩
    {ω | @Structure.RelMap L V _ _ R (fun i ↦ trajVal hno N (ω (x i)))}
  have hTm : MeasurableSet T := measurableSet_coinSeparated.inter (MeasurableSet.iUnion fun N ↦
    ((measurable_sepStage hno _) (measurableSet_singleton N)).inter
      (measurableSet_trajTuple hno x N (fun t ↦ @Structure.RelMap L V _ _ R t)))
  have hTeq : {ω | (limitConfig hno ω).eval (RelationalConfiguration.atom R x) = true} = T := by
    ext ω; simp only [T, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun hev ↦ ?_, fun ⟨hω, _N, hN, hr⟩ ↦
      (eval_limitConfig_of_coinSeparated hno hω R x).mpr (hN ▸ hr)⟩
    by_cases hω : CoinSeparated ω
    · exact ⟨hω, sepStage hno (finRange x) ω, rfl,
        (eval_limitConfig_of_coinSeparated hno hω R x).mp hev⟩
    · rw [eval_limitConfig_of_not_coinSeparated hno hω] at hev; exact Bool.noConfusion hev
  cases b
  · have hfalse : ((fun ω ↦ (limitConfig hno ω).eval (RelationalConfiguration.atom R x)) ⁻¹'
        {false}) = Tᶜ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, Bool.eq_false_iff, ne_eq, mem_compl_iff,
        ← hTeq, mem_ofPred_eq]
    exact hfalse ▸ hTm.compl
  · have htrue : ((fun ω ↦ (limitConfig hno ω).eval (RelationalConfiguration.atom R x)) ⁻¹'
        {true}) = T := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, ← hTeq, mem_ofPred_eq]
    exact htrue ▸ hTm

@[simp] theorem limitConfig_smul (hno : HasNoAlgebraicity L V) (σ : _root_.Equiv.Perm V)
    (ω : V → CloneCode) : limitConfig hno (fun v ↦ ω (σ.symm v)) = σ • limitConfig hno ω := by
  ext a; induction a using RelationalConfiguration.Atom.induction_atom with | h R x =>
  rw [RelationalConfiguration.eval_perm_smul, RelationalConfiguration.Atom.map_atom]
  by_cases hω : CoinSeparated ω
  · have hω' := (coinSeparated_comp_perm σ ω).mpr hω
    have himg : (finRange x).map σ.symm.toEmbedding = finRange (σ.symm ∘ x) := by
      ext w; simp [Function.comp_apply, _root_.Equiv.symm_apply_eq]
    rw [Bool.eq_iff_iff, eval_limitConfig_of_coinSeparated hno hω' R x,
      eval_limitConfig_of_coinSeparated hno hω R (σ.symm ∘ x),
      sepStage_perm hno σ (finRange x) ω, himg]; rfl
  · have hω' : ¬ CoinSeparated (fun v ↦ ω (σ.symm v)) :=
      fun h ↦ hω ((coinSeparated_comp_perm σ ω).mp h)
    rw [eval_limitConfig_of_not_coinSeparated hno hω',
      eval_limitConfig_of_not_coinSeparated hno hω]

end SeparationStage
end CoinSeparationAndLimitConfig

/-! ### 4. Menu-Hit Events, Factorization, and Deterministic Back-and-Forth Isomorphism -/

section GoodSampleAndIsomorphism
variable {L : Language.{u, v}} {V : Type w}

private noncomputable def extendOn (S : Set V) (η : S → CloneCode) : V → CloneCode :=
  fun v ↦ by classical exact if hv : v ∈ S then η ⟨v, hv⟩ else default

@[fun_prop] private theorem measurable_extendOn (S : Set V) :
    Measurable (extendOn S : (S → CloneCode) → (V → CloneCode)) := by
  classical
  refine measurable_pi_iff.mpr fun v ↦ ?_; by_cases hv : v ∈ S
  · have h : (fun η : S → CloneCode ↦ extendOn S η v) = fun η ↦ η ⟨v, hv⟩ :=
      funext fun η ↦ by dsimp only [extendOn]; rw [dite_pos' hv]
    exact h ▸ measurable_pi_apply (a := (⟨v, hv⟩ : S))
  · have h : (fun η : S → CloneCode ↦ extendOn S η v) = fun _ ↦ default :=
      funext fun η ↦ by dsimp only [extendOn]; rw [dite_neg' hv]
    exact h ▸ measurable_const

private theorem measurable_domRestrict_of_eq {α : Type*} [MeasurableSpace α] (S : Set V)
    {f : (V → CloneCode) → α} (hm : Measurable f)
    (hcongr : ∀ ω₁ ω₂ : V → CloneCode, (∀ v ∈ S, ω₁ v = ω₂ v) → f ω₁ = f ω₂) :
    Measurable[MeasurableSpace.comap S.domRestrict MeasurableSpace.pi] f := by
  have h : f = (f ∘ extendOn S) ∘ S.domRestrict := funext fun ω ↦
    hcongr ω (extendOn S (S.domRestrict ω)) fun _ hv ↦ by
      dsimp only [extendOn]; split_ifs; rfl
  exact h ▸ (hm.comp (measurable_extendOn S)).comp (comap_measurable (m := MeasurableSpace.pi) _)

private theorem measurableSet_domRestrict_of_eq (S : Set V) {P : (V → CloneCode) → Prop}
    (hm : MeasurableSet {ω | P ω})
    (hcongr : ∀ ω₁ ω₂ : V → CloneCode, (∀ v ∈ S, ω₁ v = ω₂ v) → (P ω₁ ↔ P ω₂)) :
    MeasurableSet[MeasurableSpace.comap S.domRestrict MeasurableSpace.pi] {ω | P ω} := by
  have heq : {ω | P ω} = S.domRestrict ⁻¹' (extendOn S ⁻¹' {ω | P ω}) := by
    ext ω; simp only [mem_preimage, mem_ofPred_eq]
    exact hcongr ω (extendOn S (S.domRestrict ω)) fun _ hv ↦ by
      dsimp only [extendOn]; split_ifs; rfl
  exact heq ▸ (hm.preimage (measurable_extendOn _)).preimage
    (comap_measurable (m := MeasurableSpace.pi) _)

variable [L.Structure V] [Countable V] [Infinite V]

/-- Deterministic stage `max (sepStage hno (finRange x) ω) r` governing menu hits for `(r, x)`. -/
noncomputable def menuStage (hno : HasNoAlgebraicity L V) (r : ℕ) {k : ℕ} (x : Fin k → V)
    (ω : V → CloneCode) : ℕ := max (sepStage hno (finRange x) ω) r

/-- Deterministic menu slot index targeted by `(r, x, ω)` inside `(cloneStage hno N).menu`. -/
noncomputable def menuTargetIdx (hno : HasNoAlgebraicity L V) (r : ℕ)
    (x : Fin (injOrbitEnumeration V r).1 → V) (ω : V → CloneCode) : ℕ := by
  classical
  let N := menuStage hno r x ω
  exact if h : ∀ i : Fin (injOrbitEnumeration V r).1,
      trajVal hno (N + 1) (ω (x i)) ∈ (cloneStage hno N).doubled
    then (cloneMenuIdx hno N r fun i ↦ ⟨trajVal hno (N + 1) (ω (x i)), h i⟩).val else 0

/-- Orbit-extension trigger asserting that `trajVal (N + 1) (ω (x ·))` extends in `V`. -/
def MenuTriggered (hno : HasNoAlgebraicity L V) (r : ℕ)
    (x : Fin (injOrbitEnumeration V r).1 → V) (ω : V → CloneCode) : Prop :=
  let N := menuStage hno r x ω
  ∃ (w : V) (ψ : V ≃[L] V),
    ψ ∘ Fin.snoc (fun i ↦ trajVal hno (N + 1) (ω (x i))) w = (injOrbitEnumeration V r).2.val

/-- Deterministic menu-hit event for `(r, x)`. -/
def MenuHit (hno : HasNoAlgebraicity L V) (r : ℕ)
    (x : Fin (injOrbitEnumeration V r).1 → V) (ω : V → CloneCode) : Prop :=
  MenuTriggered hno r x ω → ∃ y : V, y ∉ Set.range x ∧
    (ω y).arrival = menuStage hno r x ω ∧ (ω y).slot = menuTargetIdx hno r x ω

/-- Good sample locus: eventual coin separation and `MenuHit` for all `r` and injective `x`. -/
def GoodSample (hno : HasNoAlgebraicity L V) (ω : V → CloneCode) : Prop :=
  CoinSeparated ω ∧
    ∀ (r : ℕ) (x : Fin (injOrbitEnumeration V r).1 → V), Function.Injective x → MenuHit hno r x ω

/-- Unfolding identity for `menuStage`. -/
theorem menuStage_def (hno : HasNoAlgebraicity L V) (r : ℕ) {k : ℕ} (x : Fin k → V)
    (ω : V → CloneCode) : menuStage hno r x ω = max (sepStage hno (finRange x) ω) r := by rfl

/-- Unfolding identity for `MenuHit`. -/
theorem menuHit_def (hno : HasNoAlgebraicity L V) (r : ℕ)
    (x : Fin (injOrbitEnumeration V r).1 → V) (ω : V → CloneCode) :
    MenuHit hno r x ω = (MenuTriggered hno r x ω → ∃ y : V, y ∉ Set.range x ∧
      (ω y).arrival = menuStage hno r x ω ∧ (ω y).slot = menuTargetIdx hno r x ω) := by rfl

@[grind =] theorem goodSample_iff (hno : HasNoAlgebraicity L V) (ω : V → CloneCode) :
    GoodSample hno ω ↔ CoinSeparated ω ∧ ∀ (r : ℕ) (x : Fin (injOrbitEnumeration V r).1 → V),
      Function.Injective x → MenuHit hno r x ω := by rfl

/-- `menuStage` depends only on `ω` restricted to `Set.range x`. -/
theorem menuStage_congr (hno : HasNoAlgebraicity L V) (r : ℕ) {k : ℕ} (x : Fin k → V)
    {ω₁ ω₂ : V → CloneCode} (h : ∀ v ∈ Set.range x, ω₁ v = ω₂ v) :
    menuStage hno r x ω₁ = menuStage hno r x ω₂ := by
  dsimp only [menuStage]; rw [sepStage_congr hno fun v hv ↦ h v ((mem_finRange x v).mp hv)]

/-- `menuTargetIdx` depends only on `ω` restricted to `Set.range x`. -/
theorem menuTargetIdx_congr (hno : HasNoAlgebraicity L V) (r : ℕ)
    (x : Fin (injOrbitEnumeration V r).1 → V) {ω₁ ω₂ : V → CloneCode}
    (h : ∀ v ∈ Set.range x, ω₁ v = ω₂ v) :
    menuTargetIdx hno r x ω₁ = menuTargetIdx hno r x ω₂ := by
  classical
  have hω : ∀ i, ω₁ (x i) = ω₂ (x i) := fun i ↦ h (x i) ⟨i, rfl⟩
  dsimp only [menuTargetIdx]; rw [menuStage_congr hno r x h]; simp only [hω]

/-- `MenuTriggered` depends only on `ω` restricted to `Set.range x`. -/
theorem menuTriggered_congr (hno : HasNoAlgebraicity L V) (r : ℕ)
    (x : Fin (injOrbitEnumeration V r).1 → V) {ω₁ ω₂ : V → CloneCode}
    (h : ∀ v ∈ Set.range x, ω₁ v = ω₂ v) :
    MenuTriggered hno r x ω₁ ↔ MenuTriggered hno r x ω₂ := by
  have hω : ∀ i, ω₁ (x i) = ω₂ (x i) := fun i ↦ h (x i) ⟨i, rfl⟩
  dsimp only [MenuTriggered]; rw [menuStage_congr hno r x h]; simp only [hω]

/-- `menuTargetIdx` lies strictly below the menu cardinality at `menuStage`. -/
theorem menuTargetIdx_lt_card (hno : HasNoAlgebraicity L V) (r : ℕ)
    (x : Fin (injOrbitEnumeration V r).1 → V) (ω : V → CloneCode) :
    menuTargetIdx hno r x ω < (cloneStage hno (menuStage hno r x ω)).menu.card := by
  classical
  dsimp only [menuTargetIdx]; split_ifs
  exacts [Fin.isLt _, (cloneStage hno (menuStage hno r x ω)).menu_nonempty.card_pos]

@[fun_prop] theorem measurable_menuStage (hno : HasNoAlgebraicity L V) (r : ℕ) {k : ℕ}
    (x : Fin k → V) : Measurable (menuStage hno r x) :=
  (measurable_sepStage hno (finRange x)).max measurable_const

/-- Measurability of `menuStage` with respect to the coordinates in `Set.range x`. -/
theorem measurable_domRestrict_menuStage (hno : HasNoAlgebraicity L V) (r : ℕ) {k : ℕ}
    (x : Fin k → V) :
    Measurable[MeasurableSpace.comap (Set.range x).domRestrict MeasurableSpace.pi]
      (menuStage hno r x) :=
  measurable_domRestrict_of_eq (Set.range x) (measurable_menuStage hno r x)
    fun _ _ h ↦ menuStage_congr hno r x h

private theorem measurableSet_menuSlice (hno : HasNoAlgebraicity L V) (r : ℕ)
    (x : Fin (injOrbitEnumeration V r).1 → V)
    (P : ℕ → (Fin (injOrbitEnumeration V r).1 → V) → Prop) :
    MeasurableSet {ω : V → CloneCode |
      P (menuStage hno r x ω) (fun i ↦ trajVal hno (menuStage hno r x ω + 1) (ω (x i)))} := by
  have heq : {ω | P (menuStage hno r x ω)
      (fun i ↦ trajVal hno (menuStage hno r x ω + 1) (ω (x i)))} = ⋃ N : ℕ,
      {ω | menuStage hno r x ω = N} ∩ {ω | P N (fun i ↦ trajVal hno (N + 1) (ω (x i)))} := by
    ext ω; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_N, hN, h⟩ ↦ hN ▸ h⟩
  exact heq ▸ MeasurableSet.iUnion fun N ↦ ((measurable_menuStage hno r x)
    (measurableSet_singleton N)).inter (measurableSet_trajTuple hno x (N + 1) (P N))

@[fun_prop] theorem measurable_menuTargetIdx (hno : HasNoAlgebraicity L V) (r : ℕ)
    (x : Fin (injOrbitEnumeration V r).1 → V) : Measurable (menuTargetIdx hno r x) := by
  classical
  refine measurable_to_countable' fun m ↦ measurableSet_menuSlice hno r x fun N t ↦
    (if h : ∀ i, t i ∈ (cloneStage hno N).doubled
      then (cloneMenuIdx hno N r fun i ↦ ⟨t i, h i⟩).val else 0) = m

/-- Measurability of `menuTargetIdx` with respect to the coordinates in `Set.range x`. -/
theorem measurable_domRestrict_menuTargetIdx (hno : HasNoAlgebraicity L V) (r : ℕ)
    (x : Fin (injOrbitEnumeration V r).1 → V) :
    Measurable[MeasurableSpace.comap (Set.range x).domRestrict MeasurableSpace.pi]
      (menuTargetIdx hno r x) :=
  measurable_domRestrict_of_eq (Set.range x) (measurable_menuTargetIdx hno r x)
    fun _ _ h ↦ menuTargetIdx_congr hno r x h

@[measurability] theorem measurableSet_menuTriggered (hno : HasNoAlgebraicity L V) (r : ℕ)
    (x : Fin (injOrbitEnumeration V r).1 → V) :
    MeasurableSet {ω : V → CloneCode | MenuTriggered hno r x ω} :=
  measurableSet_menuSlice hno r x fun _ t ↦
    ∃ (w : V) (ψ : V ≃[L] V), ψ ∘ Fin.snoc t w = (injOrbitEnumeration V r).2.val

/-- Measurability of `MenuTriggered` with respect to the coordinates in `Set.range x`. -/
theorem measurableSet_domRestrict_menuTriggered (hno : HasNoAlgebraicity L V) (r : ℕ)
    (x : Fin (injOrbitEnumeration V r).1 → V) :
    MeasurableSet[MeasurableSpace.comap (Set.range x).domRestrict MeasurableSpace.pi]
      {ω : V → CloneCode | MenuTriggered hno r x ω} :=
  measurableSet_domRestrict_of_eq (Set.range x) (measurableSet_menuTriggered hno r x)
    fun _ _ h ↦ menuTriggered_congr hno r x h

omit [L.Structure V] [Infinite V] in
/-- Measurability of finding a complementary vertex with given `(arrival, slot)` off `S`. -/
theorem measurableSet_compl_domRestrict_exists_arrival_slot (S : Set V) (N idx : ℕ) :
    MeasurableSet[MeasurableSpace.comap (Sᶜ : Set V).domRestrict MeasurableSpace.pi]
      {ω : V → CloneCode | ∃ y : V, y ∉ S ∧ (ω y).arrival = N ∧ (ω y).slot = idx} := by
  have heq : {ω : V → CloneCode | ∃ y : V, y ∉ S ∧ (ω y).arrival = N ∧ (ω y).slot = idx} =
      ⋃ y : (Sᶜ : Set V), {ω | ((Sᶜ : Set V).domRestrict ω y).arrival = N ∧
        ((Sᶜ : Set V).domRestrict ω y).slot = idx} := by
    ext ω; simp only [mem_iUnion, mem_ofPred_eq, Set.domRestrict_apply]
    exact ⟨fun ⟨y, hy, ha, hs⟩ ↦ ⟨⟨y, hy⟩, ha, hs⟩, fun ⟨y, ha, hs⟩ ↦ ⟨y.val, y.property, ha, hs⟩⟩
  exact heq ▸ MeasurableSet.iUnion fun y ↦
    let hy : Measurable[MeasurableSpace.comap (Sᶜ : Set V).domRestrict MeasurableSpace.pi]
        (fun ω : V → CloneCode ↦ (Sᶜ : Set V).domRestrict ω y) :=
      (measurable_pi_apply y).comp
        (comap_measurable (m := MeasurableSpace.pi) (Sᶜ : Set V).domRestrict)
    ((CloneCode.measurable_arrival.comp hy) (measurableSet_singleton N)).inter
      ((CloneCode.measurable_slot.comp hy) (measurableSet_singleton idx))

/-- Set decomposition of `MenuHit hno r x` separating range and complement coordinates. -/
theorem menuHit_set_eq (hno : HasNoAlgebraicity L V) (r : ℕ)
    (x : Fin (injOrbitEnumeration V r).1 → V) :
    {ω : V → CloneCode | MenuHit hno r x ω} = {ω | MenuTriggered hno r x ω}ᶜ ∪
      ⋃ (N : ℕ) (idx : ℕ), ({ω | menuStage hno r x ω = N ∧ menuTargetIdx hno r x ω = idx} ∩
        {ω | ∃ y : V, y ∉ Set.range x ∧ (ω y).arrival = N ∧ (ω y).slot = idx}) := by
  classical
  ext ω; simp only [MenuHit, mem_union, mem_compl_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ if ht : MenuTriggered hno r x ω then let ⟨y, hy, ha, hs⟩ := h ht
    Or.inr ⟨menuStage hno r x ω, menuTargetIdx hno r x ω, ⟨rfl, rfl⟩, y, hy, ha, hs⟩
    else Or.inl ht, ?_⟩
  rintro (hnt | ⟨N, idx, ⟨rfl, rfl⟩, hy⟩) ht; exacts [(hnt ht).elim, hy]

/-- Measurability of `{ω | MenuHit hno r x ω}`. -/
@[measurability] theorem measurableSet_menuHit (hno : HasNoAlgebraicity L V) (r : ℕ)
    (x : Fin (injOrbitEnumeration V r).1 → V) :
    MeasurableSet {ω : V → CloneCode | MenuHit hno r x ω} :=
  menuHit_set_eq hno r x ▸ (measurableSet_menuTriggered hno r x).compl.union
    (MeasurableSet.iUnion fun N ↦ MeasurableSet.iUnion fun idx ↦
      (((measurable_menuStage hno r x) (measurableSet_singleton N)).inter
        ((measurable_menuTargetIdx hno r x) (measurableSet_singleton idx))).inter
        ((measurable_pi_iff.mpr fun y : ↥(Set.range x)ᶜ ↦ measurable_pi_apply y.val).comap_le _
          (measurableSet_compl_domRestrict_exists_arrival_slot (Set.range x) N idx)))

/-- Measurability of the good sample locus `{ω | GoodSample hno ω}`. -/
@[measurability] theorem measurableSet_goodSample (hno : HasNoAlgebraicity L V) :
    MeasurableSet {ω : V → CloneCode | GoodSample hno ω} := by
  have heq : {ω : V → CloneCode | GoodSample hno ω} = {ω | CoinSeparated ω} ∩
      ⋂ (r : ℕ) (x : {x : Fin (injOrbitEnumeration V r).1 → V // Function.Injective x}),
        {ω | MenuHit hno r x.val ω} := by
    ext ω; simp only [GoodSample, mem_inter_iff, mem_iInter, mem_ofPred_eq, Subtype.forall]
  exact heq ▸ measurableSet_coinSeparated.inter
    (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun x ↦ measurableSet_menuHit hno r x.val)

end GoodSampleAndIsomorphism

section BackAndForth
variable {L : Language.{u, v}} {V : Type w} [L.Structure V] [Countable V] [Infinite V]

private structure LimitHost (V : Type w) where of :: toV : V

private instance instCountableLimitHost : Countable (LimitHost V) :=
  Function.Injective.countable (f := LimitHost.toV) (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg LimitHost.of h)

@[instance_reducible] private def hostStruct (S : L.Structure V) :
    L.Structure (LimitHost V) where
  funMap f x := ⟨@Structure.funMap L V S _ f (fun i ↦ (x i).toV)⟩
  RelMap R x := @Structure.RelMap L V S _ R (fun i ↦ (x i).toV)

private def IsOrbMatch (hno : HasNoAlgebraicity L V) (ω : V → CloneCode) {k : ℕ}
    (x u : Fin k → V) : Prop :=
  ∃ N ≥ sepStage hno (finRange x) ω, ∃ ψ : V ≃[L] V, ψ ∘ (fun i ↦ trajVal hno N (ω (x i))) = u

private theorem isOrbMatch_sameAtomicType [L.IsRelational] (hno : HasNoAlgebraicity L V)
    {ω : V → CloneCode} (hω : CoinSeparated ω) {k : ℕ} {x u : Fin k → V}
    (horb : IsOrbMatch hno ω x u) :
    let _ := hostStruct (limitConfig hno ω).toStructure
    SameAtomicType (L := L) (LimitHost.of ∘ x) u := by
  let _ := hostStruct (limitConfig hno ω).toStructure; obtain ⟨N, hN, ψ, hψ⟩ := horb
  refine (sameAtomicType_iff _ _).mpr ⟨fun i j ↦ ⟨fun h ↦ (congrFun hψ i).symm.trans (by
      simp only [Function.comp_apply, show x i = x j from congrArg LimitHost.toV h]
      exact congrFun hψ j),
    fun h ↦ congrArg LimitHost.of <| injOn_trajVal_of_sepStage_le hno hω hN
      ((mem_finRange x _).mpr ⟨i, rfl⟩) ((mem_finRange x _).mpr ⟨j, rfl⟩)
      (ψ.injective ((congrFun hψ i).trans (h.trans (congrFun hψ j).symm)))⟩, fun {m} R f ↦ ?_⟩
  have hsub : finRange (x ∘ f) ⊆ finRange x := fun v hv ↦
    let ⟨j, hj⟩ := (mem_finRange _ v).mp hv; (mem_finRange _ _).mpr ⟨f j, hj⟩
  change @Structure.RelMap L V (limitConfig hno ω).toStructure m R (x ∘ f) ↔
    Structure.RelMap R (u ∘ f)
  rw [relMap_limitConfig_toStructure_iff hno hω R (x ∘ f)
      (le_trans (sepStage_mono hno hsub hω) hN),
    ← (funext fun j ↦ congrFun hψ (f j) :
      (fun j ↦ ψ (trajVal hno N (ω ((x ∘ f) j)))) = u ∘ f)]
  exact (ψ.map_rel R _).symm

private theorem isOrbMatch_forth (hno : HasNoAlgebraicity L V) {ω : V → CloneCode}
    (hω : CoinSeparated ω) {k : ℕ} {x u : Fin k → V} (horb : IsOrbMatch hno ω x u) (yV : V) :
    ∃ b : V, IsOrbMatch hno ω (Fin.snoc (α := fun _ ↦ V) x yV) (Fin.snoc u b) := by
  obtain ⟨N₀, hN₀, ψ₀, hψ₀⟩ := horb
  let N := max N₀ (sepStage hno (finRange (Fin.snoc (α := fun _ ↦ V) x yV)) ω)
  have hsub : finRange x ⊆ finRange (Fin.snoc (α := fun _ ↦ V) x yV) := fun v hv ↦
    let ⟨i, hi⟩ := (mem_finRange _ v).mp hv; (mem_finRange _ _).mpr ⟨i.castSucc, by simpa⟩
  obtain ⟨Φ, hΦ⟩ := exists_equiv_trajVal_of_le hno hω hN₀
    (le_trans (sepStage_mono hno hsub hω) (le_max_right _ _))
  let ψ : V ≃[L] V := ψ₀.comp Φ.symm
  refine ⟨ψ (trajVal hno N (ω yV)), N, le_max_right _ _, ψ,
    funext <| Fin.lastCases (by simp [ψ]) fun i ↦ ?_⟩
  simp only [Function.comp_apply, Fin.snoc_castSucc]; change ψ₀ (Φ.symm _) = _
  rw [← hΦ (x i) ((mem_finRange _ _).mpr ⟨i, rfl⟩), Φ.symm_apply_apply]; exact congrFun hψ₀ i

private theorem exists_snoc_traj_inj_of_menuHit (hno : HasNoAlgebraicity L V) {ω : V → CloneCode}
    (hω : CoinSeparated ω) (hmenu : ∀ (r : ℕ) (x : Fin (injOrbitEnumeration V r).1 → V),
      Function.Injective x → MenuHit hno r x ω) {k : ℕ} (x u : Fin k → V)
    (hx : Function.Injective x) (hu : Function.Injective u) (horb : IsOrbMatch hno ω x u)
    {b : V} (hb : b ∉ Set.range u) :
    ∃ y : V, IsOrbMatch hno ω (Fin.snoc (α := fun _ ↦ V) x y) (Fin.snoc u b) := by
  obtain ⟨r, hr⟩ := injOrbitEnumeration_surjective ⟨k, ⟨Fin.snoc u b,
    Fin.snoc_injective_of_injective hu hb⟩⟩
  have hk : k = (injOrbitEnumeration V r).1 := (congrArg Sigma.fst hr).symm
  have hval : ∀ j, (injOrbitEnumeration V r).2.val j =
      Fin.snoc (α := fun _ ↦ V) u b (Fin.cast (congrArg (· + 1) hk.symm) j) :=
    fun j ↦ injTuple_val_of_eq hr j
  clear hr; subst hk
  have hval' : (injOrbitEnumeration V r).2.val = Fin.snoc (α := fun _ ↦ V) u b :=
    funext fun j ↦ (hval j).trans rfl
  let N := menuStage hno r x ω
  have hsep_le : sepStage hno (finRange x) ω ≤ N + 1 :=
    le_trans (le_max_left _ r) (Nat.le_succ _)
  obtain ⟨N₀, hN₀, ψ₀, hψ₀⟩ := horb
  obtain ⟨Φ, hΦ⟩ := exists_equiv_trajVal_of_le hno hω hN₀ hsep_le
  let ψ₁ : V ≃[L] V := ψ₀.comp Φ.symm
  have htrig : MenuTriggered hno r x ω := by
    refine ⟨ψ₁.symm b, ψ₁, ?_⟩; rw [hval']
    refine funext <| Fin.lastCases (by simp [ψ₁.apply_symm_apply]) fun i ↦ ?_
    simp only [Function.comp_apply, Fin.snoc_castSucc]; change ψ₀ (Φ.symm _) = _
    rw [← hΦ (x i) ((mem_finRange x _).mpr ⟨i, rfl⟩), Φ.symm_apply_apply]; exact congrFun hψ₀ i
  obtain ⟨y, -, hyarr, hyslot⟩ := hmenu r x hx htrig
  have hdoubled : ∀ i, trajVal hno (N + 1) (ω (x i)) ∈ (cloneStage hno N).doubled := fun i ↦
    trajVal_succ_mem_doubled hno (le_trans (arrival_succ_le_sepStage hno hω
      ((mem_finRange x _).mpr ⟨i, rfl⟩)) (le_max_left _ r))
  let bT : Fin _ → (cloneStage hno N).doubled := fun i ↦ ⟨_, hdoubled i⟩
  have hidx : menuTargetIdx hno r x ω = (cloneMenuIdx hno N r bT).val := by
    classical
    exact dite_pos' hdoubled
  have htraj_y : trajVal hno (N + 1) (ω y) =
      ((cloneStage hno N).menuEnum (cloneMenuIdx hno N r bT)).val := by
    have hmod : (ω y).slot % (cloneStage hno N).menu.card = (cloneMenuIdx hno N r bT).val := by
      rw [hyslot.trans hidx]; exact Nat.mod_eq_of_lt (Fin.isLt _)
    have hev := trajVal_arrival_succ hno (ω y); rw [hyarr] at hev
    simpa [N, hmod, Fin.eta] using hev
  have hrN : r ≤ N := le_max_right _ r
  obtain ⟨ψ', hψ'⟩ := cloneMenuIdx_spec hno hrN bT htrig
  rw [hval'] at hψ'
  have hψ'_snoc : ψ' ∘ (fun i ↦ trajVal hno (N + 1) (ω (Fin.snoc (α := fun _ ↦ V) x y i))) =
      Fin.snoc u b := funext <| Fin.lastCases (by
        have hl := congrFun hψ' (Fin.last _)
        simp only [Function.comp_apply, Fin.snoc_last] at hl ⊢
        change ψ' ((cloneStage hno N).menuEnum (cloneMenuIdx hno N r bT)).val = b at hl
        rwa [← htraj_y] at hl) fun i ↦ by
      have hi := congrFun hψ' i.castSucc; simpa [bT] using hi
  refine ⟨y, N + 1, sepStage_le_of_injOn hno (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heqv ↦ ?_),
    ψ', hψ'_snoc⟩
  · obtain ⟨j, rfl⟩ := (mem_finRange _ v).mp hv
    refine Fin.lastCases (by rw [Fin.snoc_last, hyarr]) (fun i ↦ ?_) j
    rw [Fin.snoc_castSucc]
    exact le_trans (arrival_succ_le_sepStage hno hω ((mem_finRange x _).mpr ⟨i, rfl⟩)) hsep_le
  · obtain ⟨j₁, rfl⟩ := (mem_finRange _ v₁).mp hv₁; obtain ⟨j₂, rfl⟩ := (mem_finRange _ v₂).mp hv₂
    exact congrArg (Fin.snoc x y) ((Fin.snoc_injective_of_injective hu hb)
      ((congrFun hψ'_snoc j₁).symm.trans ((congrArg ψ' heqv).trans (congrFun hψ'_snoc j₂))))

private theorem isOrbMatch_back (hno : HasNoAlgebraicity L V) {ω : V → CloneCode}
    (hω : CoinSeparated ω) (hmenu : ∀ (r : ℕ) (x : Fin (injOrbitEnumeration V r).1 → V),
      Function.Injective x → MenuHit hno r x ω) {k : ℕ} {x u : Fin k → V}
    (horb : IsOrbMatch hno ω x u) (b : V) :
    ∃ y : V, IsOrbMatch hno ω (Fin.snoc (α := fun _ ↦ V) x y) (Fin.snoc u b) := by
  classical
  by_cases hb : b ∈ Set.range u
  · obtain ⟨i, rfl⟩ := hb; obtain ⟨N₀, hN₀, ψ₀, hψ₀⟩ := horb
    have hsub : finRange (Fin.snoc (α := fun _ ↦ V) x (x i)) = finRange x := by
      ext v; simp only [finRange_snoc_mem, or_iff_right_iff_imp]
      rintro rfl; exact (mem_finRange x _).mpr ⟨i, rfl⟩
    exact ⟨x i, N₀, hsub ▸ hN₀, ψ₀, funext <| Fin.lastCases
      (by simpa using congrFun hψ₀ i) (fun j ↦ by simpa using congrFun hψ₀ j)⟩
  · obtain ⟨N₀, hN₀, ψ₀, hψ₀⟩ := horb
    let eF : Fin (Fintype.card (finRange x)) ≃ finRange x := (Fintype.equivFin (finRange x)).symm
    let x₀ : Fin _ → V := fun j ↦ (eF j).val
    have hx₀ : Function.Injective x₀ := Subtype.val_injective.comp eF.injective
    have himg₀ : finRange x₀ = finRange x := by
      ext v; simp only [mem_finRange, mem_range, x₀]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (mem_finRange x _).mp (eF j).property,
        fun hv ↦ ⟨eF.symm ⟨v, (mem_finRange x _).mpr hv⟩, by simp⟩⟩
    let u₀ : Fin _ → V := fun j ↦ ψ₀ (trajVal hno N₀ (ω (x₀ j)))
    have hu₀ : Function.Injective u₀ := fun j₁ j₂ h ↦ hx₀ <|
      injOn_trajVal_of_sepStage_le hno hω (himg₀.symm ▸ hN₀) ((mem_finRange x₀ _).mpr ⟨j₁, rfl⟩)
        ((mem_finRange x₀ _).mpr ⟨j₂, rfl⟩) (ψ₀.injective h)
    have hb₀ : b ∉ Set.range u₀ := fun ⟨j, hj⟩ ↦ by
      obtain ⟨i, hi⟩ := (mem_finRange x _).mp (eF j).property
      exact hb ⟨i, (congrFun hψ₀ i).symm.trans (by simp only [Function.comp_apply, hi]; exact hj)⟩
    obtain ⟨y, N, hN, ψ, hψ⟩ := exists_snoc_traj_inj_of_menuHit hno hω hmenu x₀ u₀ hx₀ hu₀
      ⟨N₀, himg₀.symm ▸ hN₀, ψ₀, rfl⟩ hb₀
    have himg₁ : finRange (Fin.snoc (α := fun _ ↦ V) x y) = finRange (Fin.snoc x₀ y) := by
      ext v; simp only [finRange_snoc_mem, himg₀]
    refine ⟨y, N, himg₁ ▸ hN, ψ, funext <| Fin.lastCases (by simpa using congrFun hψ (Fin.last _))
      fun i ↦ ?_⟩
    let j := eF.symm ⟨x i, (mem_finRange x _).mpr ⟨i, rfl⟩⟩
    have hxj : x₀ j = x i := by simp [x₀, j]
    have huj : u₀ j = u i :=
      (congrArg (fun v ↦ ψ₀ (trajVal hno N₀ (ω v))) hxj).trans (congrFun hψ₀ i)
    simpa [hxj, huj] using congrFun hψ j.castSucc

private theorem goodSample_host_equiv [L.IsRelational] (hno : HasNoAlgebraicity L V)
    (ω : V → CloneCode) (hω : GoodSample hno ω) : Nonempty
      (@Language.Equiv L (LimitHost V) V (hostStruct (limitConfig hno ω).toStructure) _) := by
  let _ := hostStruct (limitConfig hno ω).toStructure; obtain ⟨hsep, hmenu⟩ := hω
  let S : Set (Σ k, (Fin k → LimitHost V) × (Fin k → V)) :=
    {p | IsOrbMatch hno ω (LimitHost.toV ∘ p.2.1) p.2.2}
  have hS : @IsTupleBFSystem L _ (LimitHost V) V _ _ S :=
    { empty_mem := ⟨sepStage hno (finRange (LimitHost.toV ∘ Fin.elim0)) ω, le_rfl,
        Language.Equiv.refl L V, funext fun i ↦ i.elim0⟩
      sameAtomicType := fun {_ a _} horb ↦ isOrbMatch_sameAtomicType hno hsep horb
      forth := fun {_ a _} horb ⟨yV⟩ ↦ by
        obtain ⟨b, hb⟩ := isOrbMatch_forth hno hsep horb yV
        exact ⟨b, show IsOrbMatch hno ω (LimitHost.toV ∘ Fin.snoc a ⟨yV⟩) _ by
          rwa [Fin.comp_snoc]⟩
      back := fun {_ a _} horb b ↦ by
        obtain ⟨yV, hy⟩ := isOrbMatch_back hno hsep hmenu horb b
        exact ⟨⟨yV⟩, show IsOrbMatch hno ω (LimitHost.toV ∘ Fin.snoc a ⟨yV⟩) _ by
          rwa [Fin.comp_snoc]⟩ }
  exact countable_potentialIso_iff_iso.mp hS.potentialIso

/-- **Deterministic back-and-forth isomorphism**: every good sample `ω` induces a limit structure
isomorphic to `V`. -/
theorem goodSample_nonempty_equiv [L.IsRelational] (hno : HasNoAlgebraicity L V)
    {ω : V → CloneCode} (hω : GoodSample hno ω) :
    Nonempty (@Language.Equiv L V V (limitConfig hno ω).toStructure ‹L.Structure V›) := by
  let instH := hostStruct (limitConfig hno ω).toStructure
  obtain ⟨e⟩ := goodSample_host_equiv hno ω hω
  let e0 : LimitHost V ≃ V := @Language.Equiv.toEquiv L (LimitHost V) V instH ‹L.Structure V› e
  exact ⟨@Language.Equiv.mk L V V (limitConfig hno ω).toStructure ‹L.Structure V›
    ⟨fun v ↦ e0 ⟨v⟩, fun v ↦ (e0.symm v).toV, fun v ↦ congrArg LimitHost.toV (e0.left_inv ⟨v⟩),
      e0.right_inv⟩ (fun f ↦ isEmptyElim f) fun {n} R x ↦
      @Language.Equiv.map_rel' L (LimitHost V) V instH ‹L.Structure V› e n R (fun i ↦ ⟨x i⟩)⟩

/-- Every good sample `ω` places `StructureSpace.mkSpace (limitConfig hno ω) isEmptyElim` in the
isomorphism orbit of `StructureSpace.ofStructure L V`. -/
theorem goodSample_mem_isoClass [L.IsRelational] (hno : HasNoAlgebraicity L V)
    {ω : V → CloneCode} (hω : GoodSample hno ω) : StructureSpace.mkSpace
      (limitConfig hno ω) isEmptyElim ∈ (StructureSpace.ofStructure L V).isoClass := by
  rw [StructureSpace.mem_isoClass_iff, ← StructureSpace.toStructure_relConfig,
    StructureSpace.relConfig_mkSpace, StructureSpace.toStructure_ofStructure]
  exact goodSample_nonempty_equiv hno hω

/-- Deterministic existence of a `GoodSample` configuration on any countable infinite structure
satisfying `HasNoAlgebraicity`, demonstrating joint non-vacuity of the hypothesis bundle. -/
theorem exists_goodSample_of_countable_infinite (hno : HasNoAlgebraicity L V) :
    ∃ ω : V → CloneCode, GoodSample hno ω := by
  classical
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := V) (β := ℕ)
  let ω : V → CloneCode := fun v ↦ CloneCode.mk (Nat.unpair (e v)).1
    (Nat.unpair (Nat.unpair (e v)).2).1 (fun m ↦ decide ((Nat.unpair m).1 = e v))
  refine ⟨ω, fun x y hxy ↦ ?_, fun r x _ _ ↦ ?_⟩
  · refine ⟨Nat.pair (e x) (max (ω x).arrival (ω y).arrival + 1), Nat.right_le_pair _ _, ?_⟩
    have hx : (ω x).coin (Nat.pair (e x) (max (ω x).arrival (ω y).arrival + 1)) = true := by
      simp [ω, Nat.unpair_pair]
    have hy : (ω y).coin (Nat.pair (e x) (max (ω x).arrival (ω y).arrival + 1)) = false := by
      simp only [ω, CloneCode.coin_mk, Nat.unpair_pair, decide_eq_false_iff_not]
      exact fun h ↦ hxy (e.injective h)
    rw [hx, hy]; decide
  · let f : ℕ → V := fun t ↦ e.symm (Nat.pair (menuStage hno r x ω)
      (Nat.pair (menuTargetIdx hno r x ω) t))
    have hf : Function.Injective f := fun _ _ h ↦ by
      simpa [Nat.unpair_pair] using congrArg (fun p ↦ (Nat.unpair (Nat.unpair p).2).2)
        (e.symm.injective h)
    obtain ⟨_, ⟨t, rfl⟩, hnot⟩ := (Set.infinite_range_of_injective hf).exists_notMem_finset
      (finRange x)
    exact ⟨f t, fun ⟨i, hi⟩ ↦ hnot ((mem_finRange x _).mpr ⟨i, hi⟩),
      by simp [ω, f, Nat.unpair_pair], by simp [ω, f, Nat.unpair_pair]⟩

end BackAndForth

/-! ### 5. Concrete Positive and Negative Benchmark Witnesses -/

section ConcreteWitnesses

private theorem goodSample_witness_aux {L : Language.{u, v}} {V : Type w} [L.Structure V]
    [Countable V] [Infinite V] [L.IsRelational] (hno : HasNoAlgebraicity L V) :
    ∃ ω : V → CloneCode, CoinSeparated ω ∧ GoodSample hno ω ∧
      StructureSpace.mkSpace (limitConfig hno ω) isEmptyElim ∈
        (StructureSpace.ofStructure L V).isoClass :=
  let ⟨ω, hω⟩ := exists_goodSample_of_countable_infinite hno
  ⟨ω, hω.1, hω, goodSample_mem_isoClass hno hω⟩

/-- Positive benchmark witness on `(ℕ, Language.empty)`. -/
private theorem cloneExtension_empty_nat_witness :
    ∃ ω : ℕ → CloneCode, CoinSeparated ω ∧
      @GoodSample Language.empty ℕ Language.emptyStructure _ _ hasNoAlgebraicity_empty_nat ω ∧
      StructureSpace.mkSpace (@limitConfig Language.empty ℕ Language.emptyStructure _ _
        hasNoAlgebraicity_empty_nat ω) isEmptyElim ∈
        (@StructureSpace.ofStructure Language.empty ℕ Language.emptyStructure).isoClass :=
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  goodSample_witness_aux hasNoAlgebraicity_empty_nat

/-- Positive benchmark witness on `(ℚ, Language.order)`. -/
private theorem cloneExtension_rat_order_witness :
    ∃ ω : ℚ → CloneCode, CoinSeparated ω ∧
      @GoodSample Language.order ℚ (Language.orderStructure ℚ) _ _ hasNoAlgebraicity_rat_order ω ∧
      StructureSpace.mkSpace (@limitConfig Language.order ℚ (Language.orderStructure ℚ) _ _
        hasNoAlgebraicity_rat_order ω) isEmptyElim ∈
        (@StructureSpace.ofStructure Language.order ℚ (Language.orderStructure ℚ)).isoClass :=
  let _ := Language.orderStructure ℚ; goodSample_witness_aux hasNoAlgebraicity_rat_order

private theorem not_coinSeparated_const_aux {L : Language.{u, v}} {V : Type w}
    [L.Structure V] [Countable V] [Infinite V] [L.IsRelational] (hno : HasNoAlgebraicity L V)
    (v₀ v₁ : V) (hne : v₀ ≠ v₁) {n : ℕ} (R : L.Relations n)
    (hrel : Structure.RelMap R (fun _ : Fin n ↦ v₀)) :
    let ω₀ : V → CloneCode := fun _ ↦ CloneCode.mk 0 0 (fun _ ↦ false)
    ¬ CoinSeparated ω₀ ∧ ¬ GoodSample hno ω₀ ∧
      StructureSpace.mkSpace (limitConfig hno ω₀) isEmptyElim ∉
        (StructureSpace.ofStructure L V).isoClass := by
  let ω₀ : V → CloneCode := fun _ ↦ CloneCode.mk 0 0 (fun _ ↦ false)
  have hnsep : ¬ CoinSeparated ω₀ := fun h ↦ by obtain ⟨_, _, hc⟩ := h v₀ v₁ hne; exact hc rfl
  refine ⟨hnsep, fun hgood ↦ hnsep hgood.1, fun hiso ↦ ?_⟩
  rw [StructureSpace.mem_isoClass_iff, ← StructureSpace.toStructure_relConfig,
    StructureSpace.relConfig_mkSpace, StructureSpace.toStructure_ofStructure] at hiso
  obtain ⟨e⟩ := hiso
  let e0 := @Language.Equiv.toEquiv L V V (limitConfig hno ω₀).toStructure ‹L.Structure V› e
  have hfalse := (@Language.Equiv.map_rel' L V V (limitConfig hno ω₀).toStructure ‹L.Structure V›
    e n R (fun _ ↦ e0.symm v₀)).mp ((funext fun _ ↦ e0.apply_symm_apply v₀) ▸ hrel)
  rw [@RelationalConfiguration.toStructure_relMap L V _ (limitConfig hno ω₀) n R,
    eval_limitConfig_of_not_coinSeparated hno hnsep] at hfalse
  exact Bool.noConfusion hfalse

/-- Negative sharpness witness on `(ℚ, Language.order)`. -/
theorem not_coinSeparated_const_and_not_mem_isoClass_rat_order :
    let ω₀ : ℚ → CloneCode := fun _ ↦ CloneCode.mk 0 0 (fun _ ↦ false)
    ¬ CoinSeparated ω₀ ∧ ¬ @GoodSample Language.order ℚ (Language.orderStructure ℚ) _ _
        hasNoAlgebraicity_rat_order ω₀ ∧
      StructureSpace.mkSpace (@limitConfig Language.order ℚ (Language.orderStructure ℚ) _ _
        hasNoAlgebraicity_rat_order ω₀) isEmptyElim ∉
        (@StructureSpace.ofStructure Language.order ℚ (Language.orderStructure ℚ)).isoClass :=
  @not_coinSeparated_const_aux Language.order ℚ (Language.orderStructure ℚ) _ _ _
    hasNoAlgebraicity_rat_order 0 1 zero_ne_one 2 orderRel.le le_rfl

end ConcreteWitnesses
end PaperLib.FirstOrder.Language

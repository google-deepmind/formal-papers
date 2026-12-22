module

public import PaperLib.Order.Lattice.HorizontalSum
public import PaperLib.Order.Lattice.ZeroOneCongruence
public import Mathlib.Order.WithBotTop

import PaperLib.Order.Lattice.WithBotTop

/-!
# Height-Two Modular Lattices $\mathcal{M}_I$

This module develops the height-two modular lattice $\mathcal{M}_I$ (`ModularM`) with a bottom
element, a top element, and an antichain of $|I|$ pairwise complementary atoms, building on
`HorizontalSum` and `WithBotTop`:

1. **Bounded modular lattice structure (`ModularM`)**:
   - Carrier `ModularM I` with `ModularM.bot`, `ModularM.top`, and pairwise incomparable atoms
     `ModularM.atom` (`i : I`), equipped with computable decidable equality
     `ModularM.instDecidableEq`, bounded lattice structure `ModularM.instLattice`, and modularity
     `ModularM.instIsModularLattice`.
2. **Canonical presentations and non-distributivity**:
   - Canonical order isomorphisms `ModularM.orderIsoHorizontalSum` identifying $\mathcal{M}_I$ with
     $\boxplus_{i \in I} \mathrm{WithBotTop}(\mathrm{Unit})$ and `ModularM.orderIsoBoolProdBool`
     identifying $\mathcal{M}_{1+1}$ with the four-element Boolean diamond $\mathcal{L}_2^2$, plus
     non-distributivity of $\mathcal{M}_3$ (`ModularM.not_distrib_fin_three`).
3. **Congruence simplicity and reducibility**:
   - Congruence simplicity `ModularM.isSimpleLattice_of_exists_three` and
     `ModularM.isSimpleOrder_latticeCon_of_exists_three` whenever $I$ has at least three distinct
     elements (instantiated on `Fin 3`), contrasted with the counterexample
     `ModularM.not_isSimpleLattice_unit_sum_unit` via `ModularM.fstCon` at $|I| = 2$.

## Main declarations

- `ModularM`, `ModularM.instDecidableEq`, `ModularM.instLattice`, `ModularM.instIsModularLattice`:
  height-two modular lattices $\mathcal{M}_I$.
- `ModularM.orderIsoHorizontalSum`, `ModularM.orderIsoBoolProdBool`,
  `ModularM.not_distrib_fin_three`: horizontal-sum presentation, four-element diamond isomorphism,
  and non-distributivity of $\mathcal{M}_3$.
- `ModularM.isSimpleLattice_of_exists_three`, `ModularM.isSimpleOrder_latticeCon_of_exists_three`,
  `ModularM.card_latticeCon_of_exists_three`, `ModularM.isSimpleLattice_fin_three`,
  `ModularM.fstCon`, `ModularM.not_isSimpleLattice_unit_sum_unit`: congruence simplicity for
  $|I| \ge 3$ and failure at $|I| = 2$.

## References

* Ivan Chajda, Helmut Länger, *The logic with unsharp implication and negation*,
  arXiv:2301.02205 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section ModularMLattice

/-- The height-$2$ modular lattice $\mathcal{M}_I = \boxplus_{i \in I} \mathcal{L}_3$
consisting of `bot`, `top`, and pairwise incomparable atoms `atom i` for `i : I`. -/
inductive ModularM (I : Type*) : Type _
  /-- Bottom element $0$ of $\mathcal{M}_I$. -/
  | bot : ModularM I
  /-- The $i$-th atom of $\mathcal{M}_I$. -/
  | atom (i : I) : ModularM I
  /-- Top element $1$ of $\mathcal{M}_I$. -/
  | top : ModularM I

namespace ModularM

variable {I : Type*}

/- Explicit kernel-reducible `DecidableEq` instance (`docs/STYLE.md`): avoids tactic-mode
`deriving DecidableEq` so `decide` reduces cleanly across `module` boundaries. -/
/-- Computable decidable equality on `ModularM I` when `I` has decidable equality. -/
instance instDecidableEq [DecidableEq I] : DecidableEq (ModularM I)
  | .bot, .bot => isTrue rfl
  | .bot, .atom _ => isFalse (fun h ↦ nomatch h)
  | .bot, .top => isFalse (fun h ↦ nomatch h)
  | .atom _, .bot => isFalse (fun h ↦ nomatch h)
  | .atom i, .atom j =>
    match decEq i j with
    | isTrue h => isTrue (congr_arg ModularM.atom h)
    | isFalse h => isFalse (fun heq ↦ h (ModularM.atom.inj heq))
  | .atom _, .top => isFalse (fun h ↦ nomatch h)
  | .top, .bot => isFalse (fun h ↦ nomatch h)
  | .top, .atom _ => isFalse (fun h ↦ nomatch h)
  | .top, .top => isTrue rfl

/- Safe global instance: `ModularM` is a freshly defined inductive type. -/
/-- Bottom element of `ModularM I`. -/
instance instBot : Bot (ModularM I) :=
  ⟨bot⟩

/- Safe global instance: `ModularM` is a freshly defined inductive type. -/
/-- Top element of `ModularM I`. -/
instance instTop : Top (ModularM I) :=
  ⟨top⟩

/-- The bottom element `⊥` of `ModularM I` equals the constructor `ModularM.bot`. -/
@[simp] lemma bot_eq : (⊥ : ModularM I) = bot := rfl

/-- The top element `⊤` of `ModularM I` equals the constructor `ModularM.top`. -/
@[simp] lemma top_eq : (⊤ : ModularM I) = top := rfl

/- Safe global instance: canonical height-two partial order on `ModularM I`. -/
/-- Partial order on `ModularM I`: `x ≤ y ↔ x = bot ∨ y = top ∨ x = y`. -/
instance instPartialOrder : PartialOrder (ModularM I) where
  le x y := x = bot ∨ y = top ∨ x = y
  le_refl _ := Or.inr (Or.inr rfl)
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hyz with h | rfl | rfl <;> first | cases h | exact Or.inr (Or.inl rfl)
    · exact hyz
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | rfl | rfl <;> rcases hyx with h₁ | h₂ | h₃ <;>
      first | rfl | exact h₁.symm | exact h₂ | exact h₃.symm | cases h₁ | cases h₂

/-- Definitional characterization of `≤` on `ModularM I`. -/
@[grind =]
lemma le_def {x y : ModularM I} : x ≤ y ↔ x = bot ∨ y = top ∨ x = y := Iff.rfl

/- Safe global instance: `bot` and `top` match `instBot` and `instTop` definitionally. -/
/-- Bounded order on `ModularM I`. -/
instance instBoundedOrder : BoundedOrder (ModularM I) where
  bot := bot
  bot_le _ := Or.inl rfl
  top := top
  le_top _ := Or.inr (Or.inl rfl)

/- Safe global instance: `ModularM.bot` and `ModularM.top` are distinct constructors. -/
/-- `ModularM I` is nontrivial since `bot ≠ top`. -/
instance instNontrivial : Nontrivial (ModularM I) :=
  ⟨⟨bot, top, fun h ↦ nomatch h⟩⟩

/-- Join operation on `ModularM I`, enumerated with non-overlapping constructor arms. -/
noncomputable def sup : ModularM I → ModularM I → ModularM I
  | bot, bot => bot
  | bot, atom j => atom j
  | bot, top => top
  | atom i, bot => atom i
  | atom i, atom j => @ite _ (i = j) (Classical.propDecidable _) (atom i) top
  | atom _, top => top
  | top, bot => top
  | top, atom _ => top
  | top, top => top

/-- Meet operation on `ModularM I`, enumerated with non-overlapping constructor arms. -/
noncomputable def inf : ModularM I → ModularM I → ModularM I
  | bot, bot => bot
  | bot, atom _ => bot
  | bot, top => bot
  | atom _, bot => bot
  | atom i, atom j => @ite _ (i = j) (Classical.propDecidable _) (atom i) bot
  | atom i, top => atom i
  | top, bot => bot
  | top, atom j => atom j
  | top, top => top

/-- Least-upper-bound characterization of `ModularM.sup`. -/
lemma sup_le_iff_aux (x y z : ModularM I) : sup x y ≤ z ↔ x ≤ z ∧ y ≤ z := by
  classical
  rcases x with _ | i | _ <;> rcases y with _ | j | _ <;> rcases z with _ | k | _ <;>
    simp only [sup, le_def, reduceCtorEq, atom.injEq, or_self, or_true, true_or, false_or,
      or_false, true_and, and_true, false_and, and_false]
  · by_cases hij : i = j <;> simp [hij]
  · by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, ite_false, reduceCtorEq, false_or, false_iff, not_and]
      rintro rfl
      exact Ne.symm hij

/-- Greatest-lower-bound characterization of `ModularM.inf`. -/
lemma le_inf_iff_aux (x y z : ModularM I) : z ≤ inf x y ↔ z ≤ x ∧ z ≤ y := by
  classical
  rcases x with _ | i | _ <;> rcases y with _ | j | _ <;> rcases z with _ | k | _ <;>
    simp only [inf, le_def, reduceCtorEq, atom.injEq, or_self, or_true, true_or, false_or,
      or_false, true_and, and_true, false_and, and_false]
  · by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, ite_false, reduceCtorEq, or_false, false_iff, not_and]
      rintro rfl
      exact hij
  · by_cases hij : i = j <;> simp [hij]

/- Safe global instance: canonical `Lattice` structure on `ModularM I`. -/
/-- Lattice structure on `ModularM I`. -/
noncomputable instance instLattice : Lattice (ModularM I) where
  sup := sup
  le_sup_left x y := ((sup_le_iff_aux x y (sup x y)).mp le_rfl).1
  le_sup_right x y := ((sup_le_iff_aux x y (sup x y)).mp le_rfl).2
  sup_le x y z h₁ h₂ := (sup_le_iff_aux x y z).mpr ⟨h₁, h₂⟩
  inf := inf
  inf_le_left x y := ((le_inf_iff_aux x y (inf x y)).mp le_rfl).1
  inf_le_right x y := ((le_inf_iff_aux x y (inf x y)).mp le_rfl).2
  le_inf x y z h₁ h₂ := (le_inf_iff_aux y z x).mpr ⟨h₁, h₂⟩

/-- Definitional equation for the join `⊔` on `ModularM I` via `ModularM.sup`. -/
lemma sup_def (x y : ModularM I) : x ⊔ y = sup x y := rfl

/-- Definitional equation for the meet `⊓` on `ModularM I` via `ModularM.inf`. -/
lemma inf_def (x y : ModularM I) : x ⊓ y = inf x y := rfl

/-- Joining `ModularM.bot` on the left is the identity on `ModularM I`. -/
@[simp, grind =] lemma bot_sup (x : ModularM I) : bot ⊔ x = x := by
  rcases x <;> rfl

/-- Joining `ModularM.bot` on the right is the identity on `ModularM I`. -/
@[simp, grind =] lemma sup_bot (x : ModularM I) : x ⊔ bot = x := by
  rcases x <;> rfl

/-- Joining `ModularM.top` on the left yields `ModularM.top`. -/
@[simp, grind =] lemma top_sup (x : ModularM I) : top ⊔ x = top := by
  rcases x <;> rfl

/-- Joining `ModularM.top` on the right yields `ModularM.top`. -/
@[simp, grind =] lemma sup_top (x : ModularM I) : x ⊔ top = top := by
  rcases x <;> rfl

/-- Meeting `ModularM.bot` on the left yields `ModularM.bot`. -/
@[simp, grind =] lemma bot_inf (x : ModularM I) : bot ⊓ x = bot := by
  rcases x <;> rfl

/-- Meeting `ModularM.bot` on the right yields `ModularM.bot`. -/
@[simp, grind =] lemma inf_bot (x : ModularM I) : x ⊓ bot = bot := by
  rcases x <;> rfl

/-- Meeting `ModularM.top` on the left is the identity on `ModularM I`. -/
@[simp, grind =] lemma top_inf (x : ModularM I) : top ⊓ x = x := by
  rcases x <;> rfl

/-- Meeting `ModularM.top` on the right is the identity on `ModularM I`. -/
@[simp, grind =] lemma inf_top (x : ModularM I) : x ⊓ top = x := by
  rcases x <;> rfl

/-- Distinct atoms in `ModularM I` join to `ModularM.top`. -/
@[simp, grind =]
lemma atom_sup_atom_of_ne {i j : I} (h : i ≠ j) : (atom i ⊔ atom j : ModularM I) = top := by
  classical
  simp [sup_def, sup, h]

/-- Distinct atoms in `ModularM I` meet to `ModularM.bot`. -/
@[simp, grind =]
lemma atom_inf_atom_of_ne {i j : I} (h : i ≠ j) : (atom i ⊓ atom j : ModularM I) = bot := by
  classical
  simp [inf_def, inf, h]

/- Safe global instance: every height-two lattice `ModularM I` satisfies the modular law. -/
/-- Every height-two lattice `ModularM I` ($\mathcal{M}_I$) is modular. -/
instance instIsModularLattice : IsModularLattice (ModularM I) where
  sup_inf_le_assoc_of_le {_} _ {_} hxz := by
    rcases le_def.mp hxz with rfl | rfl | rfl
    · rw [bot_sup, bot_sup]
    · rw [inf_top, inf_top]
    · exact inf_le_right.trans le_sup_left

/-- Forward map from `ModularM I` to the horizontal sum $\boxplus_{i \in I}
\mathrm{WithBotTop}(\mathrm{Unit})$ of three-element chains. -/
def toHorizontalSum : ModularM I → HorizontalSum (fun _ : I ↦ WithBotTop Unit)
  | bot => .bot
  | atom i => .mid i (WithBotTop.coe ()) (WithBotTop.coe_ne_bot ()) (WithBotTop.coe_ne_top ())
  | top => .top

/-- `ModularM.toHorizontalSum` maps `ModularM.bot` to `HorizontalSum.bot`. -/
@[simp, grind =]
lemma toHorizontalSum_bot :
    toHorizontalSum (bot : ModularM I) = .bot := rfl

/-- `ModularM.toHorizontalSum` maps `ModularM.atom i` to the unique interior element in the `i`-th
summand. -/
@[simp, grind =]
lemma toHorizontalSum_atom (i : I) :
    toHorizontalSum (atom i : ModularM I) =
      .mid i (WithBotTop.coe ()) (WithBotTop.coe_ne_bot ()) (WithBotTop.coe_ne_top ()) := rfl

/-- `ModularM.toHorizontalSum` maps `ModularM.top` to `HorizontalSum.top`. -/
@[simp, grind =]
lemma toHorizontalSum_top :
    toHorizontalSum (top : ModularM I) = .top := rfl

/-- Inverse map from $\boxplus_{i \in I} \mathrm{WithBotTop}(\mathrm{Unit})$ to `ModularM I`. -/
def ofHorizontalSum : HorizontalSum (fun _ : I ↦ WithBotTop Unit) → ModularM I
  | .bot => bot
  | .mid i _ _ _ => atom i
  | .top => top

/-- `ModularM.ofHorizontalSum` maps `⊥` to `ModularM.bot`. -/
@[simp, grind =]
lemma ofHorizontalSum_bot :
    ofHorizontalSum (⊥ : HorizontalSum (fun _ : I ↦ WithBotTop Unit)) = bot := rfl

/-- `ModularM.ofHorizontalSum` maps any interior element in the `i`-th summand to
`ModularM.atom i`. -/
@[simp, grind =]
lemma ofHorizontalSum_mid (i : I) (u : WithBotTop Unit) (hbot : u ≠ ⊥) (htop : u ≠ ⊤) :
    ofHorizontalSum (.mid i u hbot htop : HorizontalSum (fun _ : I ↦ WithBotTop Unit)) = atom i :=
  rfl

/-- `ModularM.ofHorizontalSum` maps `⊤` to `ModularM.top`. -/
@[simp, grind =]
lemma ofHorizontalSum_top :
    ofHorizontalSum (⊤ : HorizontalSum (fun _ : I ↦ WithBotTop Unit)) = top := rfl

variable (I) in
/-- Canonical order isomorphism $\mathcal{M}_I \simeq_o \boxplus_{i \in I} \mathcal{L}_3$
identifying `ModularM I` with the horizontal sum of $I$ copies of the three-element chain
`WithBotTop Unit`. -/
def orderIsoHorizontalSum : ModularM I ≃o HorizontalSum (fun _ : I ↦ WithBotTop Unit) where
  toFun := toHorizontalSum
  invFun := ofHorizontalSum
  left_inv x := by rcases x <;> rfl
  right_inv z := by
    rcases z with _ | ⟨i, u, hu_bot, hu_top⟩ | _
    · rfl
    · rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe u with rfl | rfl | ⟨⟨⟩, rfl⟩
      · exact (hu_bot rfl).elim
      · exact (hu_top rfl).elim
      · rfl
    · rfl
  map_rel_iff' {x y} := by
    rcases x with _ | i | _ <;> rcases y with _ | j | _
    · exact iff_of_true le_rfl (Or.inl rfl)
    · exact iff_of_true (HorizontalSum.le_def.mpr trivial) (Or.inl rfl)
    · exact iff_of_true (HorizontalSum.le_def.mpr trivial) (Or.inl rfl)
    · exact iff_of_false HorizontalSum.le_def.mp (by simp [le_def])
    · simp only [Equiv.coe_fn_mk, toHorizontalSum_atom, HorizontalSum.mid_le_mid_iff, le_def,
        reduceCtorEq, atom.injEq, false_or]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ h ▸ ⟨rfl, le_rfl⟩⟩
    · exact iff_of_true (HorizontalSum.le_def.mpr trivial) (Or.inr (Or.inl rfl))
    · exact iff_of_false HorizontalSum.le_def.mp (by simp [le_def])
    · exact iff_of_false HorizontalSum.le_def.mp (by simp [le_def])
    · exact iff_of_true le_rfl (Or.inr (Or.inl rfl))

variable (I) in
/-- The underlying function of `ModularM.orderIsoHorizontalSum I` is `ModularM.toHorizontalSum`. -/
lemma orderIsoHorizontalSum_def :
    (orderIsoHorizontalSum I : ModularM I → HorizontalSum (fun _ : I ↦ WithBotTop Unit)) =
      toHorizontalSum :=
  rfl

/-- `ModularM.orderIsoHorizontalSum I` maps `ModularM.bot` to `HorizontalSum.bot`. -/
@[simp, grind =]
lemma orderIsoHorizontalSum_bot :
    orderIsoHorizontalSum I bot = .bot := rfl

/-- `ModularM.orderIsoHorizontalSum I` maps `ModularM.atom i` to the unique interior element in the
`i`-th summand. -/
@[simp, grind =]
lemma orderIsoHorizontalSum_atom (i : I) :
    orderIsoHorizontalSum I (atom i) =
      .mid i (WithBotTop.coe ()) (WithBotTop.coe_ne_bot ()) (WithBotTop.coe_ne_top ()) := rfl

/-- `ModularM.orderIsoHorizontalSum I` maps `ModularM.top` to `HorizontalSum.top`. -/
@[simp, grind =]
lemma orderIsoHorizontalSum_top :
    orderIsoHorizontalSum I top = .top := rfl

/-- The inverse of `ModularM.orderIsoHorizontalSum I` maps `HorizontalSum.bot` to `ModularM.bot`. -/
@[grind =]
lemma orderIsoHorizontalSum_symm_bot :
    (orderIsoHorizontalSum I).symm .bot = bot := rfl

/-- The inverse of `ModularM.orderIsoHorizontalSum I` maps any interior element in the `i`-th
summand to `ModularM.atom i`. -/
@[simp, grind =]
lemma orderIsoHorizontalSum_symm_mid (i : I) (u : WithBotTop Unit) (hbot : u ≠ ⊥)
    (htop : u ≠ ⊤) :
    (orderIsoHorizontalSum I).symm (.mid i u hbot htop) = atom i := rfl

/-- The inverse of `ModularM.orderIsoHorizontalSum I` maps `HorizontalSum.top` to `ModularM.top`. -/
@[grind =]
lemma orderIsoHorizontalSum_symm_top :
    (orderIsoHorizontalSum I).symm .top = top := rfl

/-- Forward map from `ModularM (Unit ⊕ Unit)` to the four-element Boolean diamond `Bool × Bool`. -/
def toBoolProdBool : ModularM (Unit ⊕ Unit) → Bool × Bool
  | bot => (false, false)
  | atom (Sum.inl ()) => (true, false)
  | atom (Sum.inr ()) => (false, true)
  | top => (true, true)

/-- `ModularM.toBoolProdBool` maps `ModularM.bot` to `(false, false)`. -/
@[simp, grind =]
lemma toBoolProdBool_bot : toBoolProdBool bot = (false, false) := rfl

/-- `ModularM.toBoolProdBool` maps `ModularM.atom (Sum.inl u)` to `(true, false)`. -/
@[simp, grind =]
lemma toBoolProdBool_atom_inl (u : Unit) :
    toBoolProdBool (atom (Sum.inl u)) = (true, false) := rfl

/-- `ModularM.toBoolProdBool` maps `ModularM.atom (Sum.inr u)` to `(false, true)`. -/
@[simp, grind =]
lemma toBoolProdBool_atom_inr (u : Unit) :
    toBoolProdBool (atom (Sum.inr u)) = (false, true) := rfl

/-- `ModularM.toBoolProdBool` maps `ModularM.top` to `(true, true)`. -/
@[simp, grind =]
lemma toBoolProdBool_top : toBoolProdBool top = (true, true) := rfl

/-- Inverse map from `Bool × Bool` to `ModularM (Unit ⊕ Unit)`. -/
def ofBoolProdBool : Bool × Bool → ModularM (Unit ⊕ Unit)
  | (false, false) => bot
  | (true, false) => atom (Sum.inl ())
  | (false, true) => atom (Sum.inr ())
  | (true, true) => top

/-- `ModularM.ofBoolProdBool` maps `(false, false)` to `ModularM.bot`. -/
@[simp, grind =]
lemma ofBoolProdBool_ff : ofBoolProdBool (false, false) = bot := rfl

/-- `ModularM.ofBoolProdBool` maps `(true, false)` to `ModularM.atom (Sum.inl ())`. -/
@[simp, grind =]
lemma ofBoolProdBool_tf : ofBoolProdBool (true, false) = atom (Sum.inl ()) := rfl

/-- `ModularM.ofBoolProdBool` maps `(false, true)` to `ModularM.atom (Sum.inr ())`. -/
@[simp, grind =]
lemma ofBoolProdBool_ft : ofBoolProdBool (false, true) = atom (Sum.inr ()) := rfl

/-- `ModularM.ofBoolProdBool` maps `(true, true)` to `ModularM.top`. -/
@[simp, grind =]
lemma ofBoolProdBool_tt : ofBoolProdBool (true, true) = top := rfl

/-- Canonical order isomorphism $\mathcal{M}_{1+1} \simeq_o \mathcal{L}_2 \times \mathcal{L}_2$
identifying `ModularM (Unit ⊕ Unit)` with `Bool × Bool`. -/
def orderIsoBoolProdBool : ModularM (Unit ⊕ Unit) ≃o Bool × Bool where
  toFun := toBoolProdBool
  invFun := ofBoolProdBool
  left_inv x := by rcases x with _ | (⟨⟩ | ⟨⟩) | _ <;> rfl
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> rfl
  map_rel_iff' {x y} := by
    rcases x with _ | (⟨⟩ | ⟨⟩) | _ <;> rcases y with _ | (⟨⟩ | ⟨⟩) | _ <;>
      simp [le_def]

/-- The underlying function of `ModularM.orderIsoBoolProdBool` is `ModularM.toBoolProdBool`. -/
lemma orderIsoBoolProdBool_def :
    (orderIsoBoolProdBool : ModularM (Unit ⊕ Unit) → Bool × Bool) = toBoolProdBool :=
  rfl

/-- `ModularM.orderIsoBoolProdBool` maps `ModularM.bot` to `(false, false)`. -/
@[simp, grind =]
lemma orderIsoBoolProdBool_bot : orderIsoBoolProdBool bot = (false, false) := rfl

/-- `ModularM.orderIsoBoolProdBool` maps `ModularM.atom (Sum.inl ())` to `(true, false)`. -/
@[simp, grind =]
lemma orderIsoBoolProdBool_atom_inl :
    orderIsoBoolProdBool (atom (Sum.inl ())) = (true, false) := rfl

/-- `ModularM.orderIsoBoolProdBool` maps `ModularM.atom (Sum.inr ())` to `(false, true)`. -/
@[simp, grind =]
lemma orderIsoBoolProdBool_atom_inr :
    orderIsoBoolProdBool (atom (Sum.inr ())) = (false, true) := rfl

/-- `ModularM.orderIsoBoolProdBool` maps `ModularM.top` to `(true, true)`. -/
@[simp, grind =]
lemma orderIsoBoolProdBool_top : orderIsoBoolProdBool top = (true, true) := rfl

/-- The inverse of `ModularM.orderIsoBoolProdBool` maps `(false, false)` to `ModularM.bot`. -/
@[simp, grind =]
lemma orderIsoBoolProdBool_symm_ff : orderIsoBoolProdBool.symm (false, false) = bot := rfl

/-- The inverse of `ModularM.orderIsoBoolProdBool` maps `(true, false)` to
`ModularM.atom (Sum.inl ())`. -/
@[simp, grind =]
lemma orderIsoBoolProdBool_symm_tf :
    orderIsoBoolProdBool.symm (true, false) = atom (Sum.inl ()) := rfl

/-- The inverse of `ModularM.orderIsoBoolProdBool` maps `(false, true)` to
`ModularM.atom (Sum.inr ())`. -/
@[simp, grind =]
lemma orderIsoBoolProdBool_symm_ft :
    orderIsoBoolProdBool.symm (false, true) = atom (Sum.inr ()) := rfl

/-- The inverse of `ModularM.orderIsoBoolProdBool` maps `(true, true)` to `ModularM.top`. -/
@[simp, grind =]
lemma orderIsoBoolProdBool_symm_tt : orderIsoBoolProdBool.symm (true, true) = top := rfl

/-- The five-element diamond lattice $\mathcal{M}_3$ (`ModularM (Fin 3)`) fails the distributive
inequality $(x \vee y) \wedge (x \vee z) \le x \vee (y \wedge z)$. -/
theorem not_distrib_fin_three :
    ∃ x y z : ModularM (Fin 3), ¬ ((x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) := by
  refine ⟨atom 0, atom 1, atom 2, ?_⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [atom_sup_atom_of_ne h01, atom_sup_atom_of_ne h02, atom_inf_atom_of_ne h12, top_inf, sup_bot,
    le_def]
  rintro (h | h | h) <;> cases h

/-- If `I` has at least three distinct elements, then `ModularM I` is a simple lattice. -/
theorem isSimpleLattice_of_exists_three {i₁ i₂ i₃ : I}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    IsSimpleLattice (ModularM I) := by
  intro c
  classical
  suffices hbot_top : (∃ x y : ModularM I, x ≠ y ∧ c x y) → c bot top by
    by_cases h : ∃ x y : ModularM I, x ≠ y ∧ c x y
    · right
      have hbt : c bot top := hbot_top h
      ext x y
      refine iff_of_true ?_ trivial
      have hbx : c bot x := by simpa using c.inf hbt (c.refl x)
      have hby : c bot y := by simpa using c.inf hbt (c.refl y)
      exact c.trans (c.symm hbx) hby
    · left
      push Not at h
      ext x y
      exact ⟨fun hxy ↦ by_contra fun hne ↦ h x y hne hxy, fun hxy ↦ hxy ▸ c.refl x⟩
  rintro ⟨x, y, hne, hxy⟩
  have h_atom_atom : ∀ {a b : I}, a ≠ b → c (atom a) (atom b) → c bot top := by
    intro a b hab hc
    have h₁ : c bot (atom a) := by
      simpa [atom_inf_atom_of_ne hab] using c.inf (c.refl (atom a)) (c.symm hc)
    have h₂ : c (atom a) top := by
      simpa [atom_sup_atom_of_ne hab] using c.sup (c.refl (atom a)) hc
    exact c.trans h₁ h₂
  have h_bot_atom : ∀ a : I, c bot (atom a) → c bot top := by
    intro a hc
    obtain ⟨b, d, hab, had, hbd⟩ : ∃ b d : I, a ≠ b ∧ a ≠ d ∧ b ≠ d := by
      by_cases ha₁ : a = i₁
      · subst ha₁
        exact ⟨i₂, i₃, h₁₂, h₁₃, h₂₃⟩
      · by_cases ha₂ : a = i₂
        · subst ha₂
          exact ⟨i₁, i₃, h₁₂.symm, h₂₃, h₁₃⟩
        · exact ⟨i₁, i₂, ha₁, ha₂, h₁₂⟩
    have htop_b : c (atom b) top := by
      simpa [atom_sup_atom_of_ne hab] using c.sup hc (c.refl (atom b))
    have hbot_d : c bot (atom d) := by
      simpa [atom_inf_atom_of_ne hbd] using c.inf htop_b (c.refl (atom d))
    have htop_a : c (atom a) top := by
      simpa [atom_sup_atom_of_ne had.symm] using c.sup hbot_d (c.refl (atom a))
    exact c.trans hc htop_a
  have h_top_atom : ∀ a : I, c top (atom a) → c bot top := by
    intro a hc
    obtain ⟨b, hab⟩ : ∃ b : I, a ≠ b := by
      by_cases ha₁ : a = i₁
      · exact ⟨i₂, ha₁ ▸ h₁₂⟩
      · exact ⟨i₁, ha₁⟩
    have hbot_b : c (atom b) bot := by
      simpa [atom_inf_atom_of_ne hab] using c.inf hc (c.refl (atom b))
    exact h_bot_atom b (c.symm hbot_b)
  rcases x with _ | a | _ <;> rcases y with _ | b | _
  · exact (hne rfl).elim
  · exact h_bot_atom b hxy
  · exact hxy
  · exact h_bot_atom a (c.symm hxy)
  · exact h_atom_atom (fun h ↦ hne (congr_arg atom h)) hxy
  · exact h_top_atom a (c.symm hxy)
  · exact c.symm hxy
  · exact h_top_atom b hxy
  · exact (hne rfl).elim

/-- If `I` has at least three distinct elements, then `LatticeCon (ModularM I)` is a simple bounded
order, derived via `LatticeCon.isSimpleOrder_iff`. -/
theorem isSimpleOrder_latticeCon_of_exists_three {i₁ i₂ i₃ : I}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    IsSimpleOrder (LatticeCon (ModularM I)) :=
  (LatticeCon.isSimpleOrder_iff (L := ModularM I)).mpr
    (isSimpleLattice_of_exists_three h₁₂ h₁₃ h₂₃)

/-- If `I` has at least three distinct elements, then `#(LatticeCon (ModularM I)) = 2`. -/
theorem card_latticeCon_of_exists_three {i₁ i₂ i₃ : I}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    Cardinal.mk (LatticeCon (ModularM I)) = 2 :=
  (isSimpleLattice_iff_card_eq_two (ModularM I)).mp
    (isSimpleLattice_of_exists_three h₁₂ h₁₃ h₂₃)

/-- Positive concrete witness: the five-element diamond $\mathcal{M}_3$ (`ModularM (Fin 3)`) is a
simple lattice. -/
theorem isSimpleLattice_fin_three : IsSimpleLattice (ModularM (Fin 3)) :=
  isSimpleLattice_of_exists_three (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)

/- Safe global instance: `LatticeCon (ModularM (Fin 3))` is a simple order. -/
/-- The congruence lattice of $\mathcal{M}_3$ (`ModularM (Fin 3)`) is a simple order. -/
instance instIsSimpleOrderLatticeConFinThree : IsSimpleOrder (LatticeCon (ModularM (Fin 3))) :=
  (LatticeCon.isSimpleOrder_iff (L := ModularM (Fin 3))).mpr isSimpleLattice_fin_three

/-- First-projection congruence on $\mathcal{M}_{1+1} \cong \mathcal{L}_2 \times \mathcal{L}_2$,
relating two elements iff their images under `orderIsoBoolProdBool` agree in the first
coordinate. -/
def fstCon : LatticeCon (ModularM (Unit ⊕ Unit)) where
  r x y := (orderIsoBoolProdBool x).1 = (orderIsoBoolProdBool y).1
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }
  inf {w x y z} h₁ h₂ := by
    have hm₁ := congr_arg Prod.fst (orderIsoBoolProdBool.map_inf w y)
    have hm₂ := congr_arg Prod.fst (orderIsoBoolProdBool.map_inf x z)
    rw [hm₁, hm₂]
    exact congr_arg₂ (· ⊓ ·) h₁ h₂
  sup {w x y z} h₁ h₂ := by
    have hm₁ := congr_arg Prod.fst (orderIsoBoolProdBool.map_sup w y)
    have hm₂ := congr_arg Prod.fst (orderIsoBoolProdBool.map_sup x z)
    rw [hm₁, hm₂]
    exact congr_arg₂ (· ⊔ ·) h₁ h₂

/-- Definitional relation of the first-projection congruence `ModularM.fstCon`. -/
lemma fstCon_def :
    fstCon.r = fun x y ↦ (orderIsoBoolProdBool x).1 = (orderIsoBoolProdBool y).1 :=
  rfl

/-- Relational characterization of `ModularM.fstCon`: two elements are equivalent iff their first
coordinates under `ModularM.orderIsoBoolProdBool` coincide. -/
@[simp, grind =]
lemma fstCon_apply (x y : ModularM (Unit ⊕ Unit)) :
    fstCon x y ↔ (orderIsoBoolProdBool x).1 = (orderIsoBoolProdBool y).1 :=
  Iff.rfl

/-- Negative concrete witness at $|I| = 2$: the four-element Boolean diamond
$\mathcal{M}_{1+1}$ (`ModularM (Unit ⊕ Unit)`) is not a simple lattice, because `fstCon` is
strictly between `⊥` and `⊤`. -/
theorem not_isSimpleLattice_unit_sum_unit : ¬ IsSimpleLattice (ModularM (Unit ⊕ Unit)) := by
  intro hS
  rcases hS fstCon with hbot | htop
  · have hrel : fstCon bot (atom (Sum.inr ())) := rfl
    rw [hbot, LatticeCon.bot_apply] at hrel
    cases hrel
  · have hrel : fstCon bot top := by
      rw [htop]
      exact trivial
    rw [fstCon_apply, orderIsoBoolProdBool_bot, orderIsoBoolProdBool_top] at hrel
    exact Bool.noConfusion hrel

/-- Consequently, `LatticeCon (ModularM (Unit ⊕ Unit))` is not a simple order. -/
theorem not_isSimpleOrder_latticeCon_unit_sum_unit :
    ¬ IsSimpleOrder (LatticeCon (ModularM (Unit ⊕ Unit))) := by
  rw [LatticeCon.isSimpleOrder_iff]
  exact not_isSimpleLattice_unit_sum_unit

end ModularM

end ModularMLattice

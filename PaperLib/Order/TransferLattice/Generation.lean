module

public import PaperLib.Order.TransferLattice.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice.Nat

/-!
# Transfer Closure, the Rubin Construction, and Minimal Generating Sets

This module develops generation theory for transfer orders on a partial order `P`: the transfer
closure operator `Order.transferClosure`, Rubin's explicit reflexive-transitive restriction
construction on a meet-semilattice `P`, generating sets, minimal generating sets, the minimal
generating number `Order.TransferOrder.minGenNumber`, and exact witness computations on `Fin 3`.

## Main declarations

- `Order.transferClosure`: the least transfer order containing a relation `F : P → P → Prop`,
  together with `Order.le_transferClosure`, `Order.transferClosure_le_iff`,
  `Order.transferClosure_mono`, `Order.transferClosure_rel`,
  `Order.transferClosure_transferClosure`, `Order.transferClosure_false`,
  `Order.transferClosure_eq`, `Order.transferClosure_le`, `Order.transferClosure_sup`, and
  `Order.transferClosure_erase_diag`.
- `Order.transferClosure_eq_reflTransGen_restrict`: Rubin's explicit characterization of
  `(transferClosure F).rel` on a meet-semilattice `P` as the reflexive-transitive closure of
  single-step meet restrictions.
- `Order.TransferOrder.IsGeneratingSet`, `Order.TransferOrder.minGenNumber`,
  `Order.TransferOrder.IsMinGenSet`: generating sets, minimal generating sets, and minimal
  generating numbers of transfer orders, with
  `Order.TransferOrder.minGenNumber_le_of_isGeneratingSet`,
  `Order.TransferOrder.IsMinGenSet.ncard_eq`, `Order.TransferOrder.IsMinGenSet.lt_of_rel`,
  `Order.TransferOrder.exists_isMinGenSet`, `Order.TransferOrder.minGenNumber_bot`, and
  `Order.TransferOrder.minGenNumber_eq_zero_iff`.
- `Order.TransferOrder.finThreeOneTwo`, `Order.TransferOrder.finThreeZeroLe`,
  `Order.TransferOrder.minGenNumber_bot_finThree`,
  `Order.TransferOrder.minGenNumber_finThreeZeroOne`,
  `Order.TransferOrder.minGenNumber_top_finThree`: explicit minimal generating number
  computations on `Fin 3`.

## References

* Evan E. Franchere, Kyle Ormsby, Angélica M Osorno, Weihang Qin, Riley Waugh, *Self-duality of
  the lattice of transfer systems via weak factorization systems*, arXiv:2102.04415 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

universe u

section TransferClosure

variable {P : Type u} [PartialOrder P]

/-- The transfer closure of an arbitrary binary relation `F : P → P → Prop`, defined as the
infimum in `TransferOrder P` of all transfer orders containing `F`. -/
def transferClosure (F : P → P → Prop) : TransferOrder P :=
  sInf {R : TransferOrder P | ∀ x y : P, F x y → R.rel x y}

/-- Definitional unfolding of `Order.transferClosure`. -/
lemma transferClosure_def (F : P → P → Prop) :
    transferClosure F = sInf {R : TransferOrder P | ∀ x y : P, F x y → R.rel x y} := rfl

/-- Pointwise relation characterization of `transferClosure F` when `F` respects `≤`. -/
theorem transferClosure_rel_iff {F : P → P → Prop} (hF : ∀ x y : P, F x y → x ≤ y) (x y : P) :
    (transferClosure F).rel x y ↔
      ∀ R : TransferOrder P, (∀ a b : P, F a b → R.rel a b) → R.rel x y := by
  have hne : {R : TransferOrder P | ∀ a b : P, F a b → R.rel a b}.Nonempty :=
    ⟨⊤, fun a b hab ↦ hF a b hab⟩
  rw [transferClosure_def, TransferOrder.sInf_rel_of_nonempty hne]
  rfl

/-- Every pair in `F` lies in `transferClosure F`, provided `F` respects `≤`. -/
theorem le_transferClosure {F : P → P → Prop} (hF : ∀ x y : P, F x y → x ≤ y)
    {x y : P} (hxy : F x y) : (transferClosure F).rel x y :=
  (transferClosure_rel_iff hF x y).mpr fun _ hR ↦ hR x y hxy

/-- Universal property of `transferClosure F` when `F` respects `≤`. -/
theorem transferClosure_le_iff {F : P → P → Prop} (hF : ∀ x y : P, F x y → x ≤ y)
    {R : TransferOrder P} :
    transferClosure F ≤ R ↔ ∀ x y : P, F x y → R.rel x y :=
  ⟨fun h _ _ hxy ↦ h (le_transferClosure hF hxy), fun h ↦ sInf_le h⟩

/-- Monotonicity of `transferClosure` with respect to relation inclusion. -/
theorem transferClosure_mono {F₁ F₂ : P → P → Prop} (h : ∀ x y : P, F₁ x y → F₂ x y) :
    transferClosure F₁ ≤ transferClosure F₂ :=
  sInf_le_sInf fun _ hR x y hxy ↦ hR x y (h x y hxy)

/-- The transfer closure of the underlying relation of a transfer order `R` is `R`. -/
@[simp]
theorem transferClosure_rel (R : TransferOrder P) :
    transferClosure R.rel = R :=
  le_antisymm (sInf_le fun _ _ h ↦ h) (le_sInf fun _ hR _ _ h ↦ hR _ _ h)

/-- Idempotence of `transferClosure`. -/
theorem transferClosure_transferClosure (F : P → P → Prop) :
    transferClosure (transferClosure F).rel = transferClosure F :=
  transferClosure_rel (transferClosure F)

/-- The transfer closure of the empty relation is `⊥`. -/
@[simp]
theorem transferClosure_false :
    transferClosure (fun _ _ : P ↦ False) = ⊥ :=
  le_antisymm (sInf_le fun _ _ h ↦ h.elim) bot_le

/-- The transfer closure of equality is `⊥`. -/
@[simp]
theorem transferClosure_eq :
    transferClosure (fun x y : P ↦ x = y) = ⊥ :=
  transferClosure_rel ⊥

/-- The transfer closure of the ambient order `≤` is `⊤`. -/
@[simp]
theorem transferClosure_le :
    transferClosure (fun x y : P ↦ x ≤ y) = ⊤ :=
  transferClosure_rel ⊤

/-- `transferClosure` sends the disjunction of two `≤`-respecting relations to their join. -/
theorem transferClosure_sup {F₁ F₂ : P → P → Prop}
    (h₁ : ∀ x y : P, F₁ x y → x ≤ y) (h₂ : ∀ x y : P, F₂ x y → x ≤ y) :
    transferClosure (fun x y ↦ F₁ x y ∨ F₂ x y) = transferClosure F₁ ⊔ transferClosure F₂ := by
  have h₁₂ : ∀ x y : P, F₁ x y ∨ F₂ x y → x ≤ y := fun x y h ↦ h.elim (h₁ x y) (h₂ x y)
  refine le_antisymm ?_ (sup_le (transferClosure_mono fun _ _ ↦ Or.inl)
    (transferClosure_mono fun _ _ ↦ Or.inr))
  refine (transferClosure_le_iff h₁₂).mpr fun x y hxy ↦ ?_
  rcases hxy with hx | hx
  · exact (le_sup_left : transferClosure F₁ ≤ transferClosure F₁ ⊔ transferClosure F₂)
      (le_transferClosure h₁ hx)
  · exact (le_sup_right : transferClosure F₂ ≤ transferClosure F₁ ⊔ transferClosure F₂)
      (le_transferClosure h₂ hx)

/-- Deleting diagonal pairs from `F` does not change `transferClosure F`. -/
theorem transferClosure_erase_diag (F : P → P → Prop) :
    transferClosure (fun x y : P ↦ F x y ∧ x ≠ y) = transferClosure F := by
  refine congrArg sInf (Set.ext fun R ↦ ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ h x y hxy.1⟩)
  by_cases heq : x = y
  · exact R.rel_of_eq heq
  · exact h x y ⟨hxy, heq⟩

end TransferClosure

section RubinConstruction

private def rubinStep {P : Type u} [SemilatticeInf P] (F : P → P → Prop) (u v : P) : Prop :=
  u ≤ v ∧ ∃ x y : P, F x y ∧ v ≤ y ∧ u = x ⊓ v

private lemma reflTransGen_rubinStep_le {P : Type u} [SemilatticeInf P]
    {F : P → P → Prop} {a b : P} (hab : Relation.ReflTransGen (rubinStep F) a b) : a ≤ b := by
  induction hab with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans hbc.1

private lemma reflTransGen_rubinStep_inf_closed {P : Type u} [SemilatticeInf P]
    {F : P → P → Prop} {a b z : P}
    (hab : Relation.ReflTransGen (rubinStep F) a b) (hzb : z ≤ b) :
    Relation.ReflTransGen (rubinStep F) (a ⊓ z) z := by
  induction hab generalizing z with
  | refl =>
    rw [inf_of_le_right hzb]
  | @tail c b hab' hcb ih =>
    have hc : Relation.ReflTransGen (rubinStep F) (a ⊓ (c ⊓ z)) (c ⊓ z) :=
      ih inf_le_left
    have hac : a ≤ c := reflTransGen_rubinStep_le hab'
    rw [← inf_assoc, inf_of_le_left hac] at hc
    obtain ⟨_, x, y, hxy, hby, hceq⟩ := hcb
    have hcz : rubinStep F (c ⊓ z) z := by
      refine ⟨inf_le_right, x, y, hxy, hzb.trans hby, ?_⟩
      rw [hceq, inf_assoc, inf_of_le_right hzb]
    exact hc.tail hcz

/-- Rubin's explicit characterization of the transfer closure on a meet-semilattice `P`: when `F`
respects `≤`, `(transferClosure F).rel a b` holds if and only if `a` and `b` are linked by a finite
chain of single-step meet restrictions `u = x ⊓ v` along `v ≤ y` for `F x y`. -/
theorem transferClosure_eq_reflTransGen_restrict {P : Type u} [SemilatticeInf P]
    {F : P → P → Prop} (hF : ∀ x y : P, F x y → x ≤ y) (a b : P) :
    (transferClosure F).rel a b ↔
      Relation.ReflTransGen (fun u v ↦ u ≤ v ∧ ∃ x y, F x y ∧ v ≤ y ∧ u = x ⊓ v) a b := by
  change (transferClosure F).rel a b ↔ Relation.ReflTransGen (rubinStep F) a b
  refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
  · let R : TransferOrder P :=
      TransferOrder.mkOfInf (Relation.ReflTransGen (rubinStep F))
        reflTransGen_rubinStep_le
        (fun _ ↦ Relation.ReflTransGen.refl)
        Relation.ReflTransGen.trans
        (fun hxy hzy ↦ reflTransGen_rubinStep_inf_closed hxy hzy)
    have hFR : transferClosure F ≤ R :=
      (transferClosure_le_iff hF).mpr fun x y hxy ↦
        Relation.ReflTransGen.single
          ⟨hF x y hxy, x, y, hxy, le_rfl, (inf_of_le_left (hF x y hxy)).symm⟩
    exact (TransferOrder.mkOfInf_rel _ _ _ _ _ a b).mp (hFR hab)
  · induction hab using Relation.ReflTransGen.trans_induction_on with
    | refl x => exact (transferClosure F).rel_refl x
    | single h =>
      obtain ⟨_, x, y, hxy, hvy, rfl⟩ := h
      exact (transferClosure F).inf_closed (le_transferClosure hF hxy) hvy
    | trans _ _ ih₁ ih₂ => exact (transferClosure F).rel_trans ih₁ ih₂

end RubinConstruction

section GeneratingSets

namespace TransferOrder

variable {P : Type u} [PartialOrder P]

/-- A relation `F : P → P → Prop` is a generating set for a transfer order `R` if `F` respects
`≤` and its transfer closure equals `R`. -/
def IsGeneratingSet (R : TransferOrder P) (F : P → P → Prop) : Prop :=
  (∀ x y : P, F x y → x ≤ y) ∧ transferClosure F = R

/-- Definitional unfolding of `TransferOrder.IsGeneratingSet`. -/
lemma isGeneratingSet_def (R : TransferOrder P) (F : P → P → Prop) :
    R.IsGeneratingSet F = ((∀ x y : P, F x y → x ≤ y) ∧ transferClosure F = R) := rfl

/-- Equivalence characterization of `TransferOrder.IsGeneratingSet`. -/
@[simp, grind =]
lemma isGeneratingSet_iff (R : TransferOrder P) (F : P → P → Prop) :
    R.IsGeneratingSet F ↔ (∀ x y : P, F x y → x ≤ y) ∧ transferClosure F = R := Iff.rfl

/-- Every pair in a generating set for `R` respects `≤`. -/
theorem IsGeneratingSet.le {R : TransferOrder P} {F : P → P → Prop} (hF : R.IsGeneratingSet F)
    {x y : P} (hxy : F x y) : x ≤ y :=
  hF.1 x y hxy

/-- Every pair in a generating set for `R` is related in `R`. -/
theorem IsGeneratingSet.subset_rel {R : TransferOrder P} {F : P → P → Prop}
    (hF : R.IsGeneratingSet F) {x y : P} (hxy : F x y) : R.rel x y := by
  have hcl : (transferClosure F).rel x y := le_transferClosure hF.1 hxy
  rwa [hF.2] at hcl

/-- Every transfer order `R` is generated by its own underlying relation `R.rel`. -/
lemma isGeneratingSet_self (R : TransferOrder P) : R.IsGeneratingSet R.rel :=
  ⟨fun _ _ h ↦ R.le_of_rel h, transferClosure_rel R⟩

/-- The empty relation generates the discrete transfer order `⊥`. -/
lemma isGeneratingSet_bot_false : (⊥ : TransferOrder P).IsGeneratingSet (fun _ _ ↦ False) :=
  ⟨fun _ _ h ↦ h.elim, transferClosure_false⟩

/-- Minimal generating number of a transfer order `R`: the infimum in `ℕ` of cardinalities of
finite generating sets for `R` (taking `0` if no finite generating set exists). -/
noncomputable def minGenNumber (R : TransferOrder P) : ℕ :=
  sInf {k : ℕ | ∃ F : P → P → Prop, R.IsGeneratingSet F ∧
    {p : P × P | F p.1 p.2}.Finite ∧ {p : P × P | F p.1 p.2}.ncard = k}

/-- Definitional unfolding of `TransferOrder.minGenNumber`. -/
lemma minGenNumber_def (R : TransferOrder P) :
    R.minGenNumber = sInf {k : ℕ | ∃ F : P → P → Prop, R.IsGeneratingSet F ∧
      {p : P × P | F p.1 p.2}.Finite ∧ {p : P × P | F p.1 p.2}.ncard = k} := rfl

/-- A relation `F` is a minimal generating set for `R` if it is a finite generating set for `R`
whose cardinality is minimal among all finite generating sets for `R`. -/
def IsMinGenSet (R : TransferOrder P) (F : P → P → Prop) : Prop :=
  R.IsGeneratingSet F ∧ {p : P × P | F p.1 p.2}.Finite ∧
    ∀ F' : P → P → Prop, R.IsGeneratingSet F' → {p : P × P | F' p.1 p.2}.Finite →
      {p : P × P | F p.1 p.2}.ncard ≤ {p : P × P | F' p.1 p.2}.ncard

/-- Definitional unfolding of `TransferOrder.IsMinGenSet`. -/
lemma isMinGenSet_def (R : TransferOrder P) (F : P → P → Prop) :
    R.IsMinGenSet F = (R.IsGeneratingSet F ∧ {p : P × P | F p.1 p.2}.Finite ∧
      ∀ F' : P → P → Prop, R.IsGeneratingSet F' → {p : P × P | F' p.1 p.2}.Finite →
        {p : P × P | F p.1 p.2}.ncard ≤ {p : P × P | F' p.1 p.2}.ncard) := rfl

/-- Equivalence characterization of `TransferOrder.IsMinGenSet`. -/
@[simp, grind =]
lemma isMinGenSet_iff (R : TransferOrder P) (F : P → P → Prop) :
    R.IsMinGenSet F ↔ R.IsGeneratingSet F ∧ {p : P × P | F p.1 p.2}.Finite ∧
      ∀ F' : P → P → Prop, R.IsGeneratingSet F' → {p : P × P | F' p.1 p.2}.Finite →
        {p : P × P | F p.1 p.2}.ncard ≤ {p : P × P | F' p.1 p.2}.ncard := Iff.rfl

/-- Any finite generating set for `R` bounds `R.minGenNumber` from above. -/
theorem minGenNumber_le_of_isGeneratingSet {R : TransferOrder P} {F : P → P → Prop}
    (hF : R.IsGeneratingSet F) (hfin : {p : P × P | F p.1 p.2}.Finite) :
    R.minGenNumber ≤ {p : P × P | F p.1 p.2}.ncard :=
  Nat.sInf_le ⟨F, hF, hfin, rfl⟩

/-- When `P` is finite, any generating set for `R` bounds `R.minGenNumber` from above. -/
theorem minGenNumber_le_of_isGeneratingSet_of_finite [Finite P] {R : TransferOrder P}
    {F : P → P → Prop} (hF : R.IsGeneratingSet F) :
    R.minGenNumber ≤ {p : P × P | F p.1 p.2}.ncard :=
  minGenNumber_le_of_isGeneratingSet hF (Set.toFinite _)

/-- A minimal generating set for `R` has cardinality equal to `R.minGenNumber`. -/
theorem IsMinGenSet.ncard_eq {R : TransferOrder P} {F : P → P → Prop}
    (hF : R.IsMinGenSet F) :
    {p : P × P | F p.1 p.2}.ncard = R.minGenNumber := by
  refine le_antisymm ?_ (minGenNumber_le_of_isGeneratingSet hF.1 hF.2.1)
  have hne : {k : ℕ | ∃ F' : P → P → Prop, R.IsGeneratingSet F' ∧
      {p : P × P | F' p.1 p.2}.Finite ∧ {p : P × P | F' p.1 p.2}.ncard = k}.Nonempty :=
    ⟨_, F, hF.1, hF.2.1, rfl⟩
  obtain ⟨F', hF'gen, hF'fin, hF'card⟩ := Nat.sInf_mem hne
  rw [minGenNumber_def, ← hF'card]
  exact hF.2.2 F' hF'gen hF'fin

/-- A finite generating set for `R` is minimal if and only if its cardinality equals
`R.minGenNumber`. -/
theorem isMinGenSet_iff_ncard_eq {R : TransferOrder P} {F : P → P → Prop} :
    R.IsMinGenSet F ↔
      R.IsGeneratingSet F ∧ {p : P × P | F p.1 p.2}.Finite ∧
        {p : P × P | F p.1 p.2}.ncard = R.minGenNumber :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.ncard_eq⟩,
    fun ⟨hgen, hfin, hcard⟩ ↦ ⟨hgen, hfin, fun _ hF' hfin' ↦
      hcard.symm ▸ minGenNumber_le_of_isGeneratingSet hF' hfin'⟩⟩

/-- Minimal generating sets contain no diagonal pairs `(x, x)`. -/
theorem IsMinGenSet.irrefl {R : TransferOrder P} {F : P → P → Prop}
    (hF : R.IsMinGenSet F) (x : P) : ¬ F x x := by
  intro hxx
  let F' : P → P → Prop := fun a b ↦ F a b ∧ a ≠ b
  have hgen' : R.IsGeneratingSet F' :=
    ⟨fun a b hab ↦ hF.1.1 a b hab.1, by rw [transferClosure_erase_diag F, hF.1.2]⟩
  have hsub : {p : P × P | F' p.1 p.2} ⊂ {p : P × P | F p.1 p.2} := by
    refine ⟨fun p hp ↦ hp.1, fun hle ↦ ?_⟩
    exact (hle (a := (x, x)) hxx).2 rfl
  have hlt : {p : P × P | F' p.1 p.2}.ncard < {p : P × P | F p.1 p.2}.ncard :=
    Set.ncard_lt_ncard hsub hF.2.1
  exact hlt.not_ge (hF.2.2 F' hgen' (hF.2.1.subset hsub.subset))

/-- Every pair related by a minimal generating set is strictly ordered in `P`. -/
theorem IsMinGenSet.lt_of_rel {R : TransferOrder P} {F : P → P → Prop}
    (hF : R.IsMinGenSet F) {x y : P} (hxy : F x y) : x < y :=
  lt_of_le_of_ne (hF.1.le hxy) fun h ↦ hF.irrefl x (h ▸ hxy)

/-- Every transfer order on a finite partial order `P` admits a minimal generating set. -/
theorem exists_isMinGenSet [Finite P] (R : TransferOrder P) :
    ∃ F : P → P → Prop, R.IsMinGenSet F := by
  have hne : {k : ℕ | ∃ F : P → P → Prop, R.IsGeneratingSet F ∧
      {p : P × P | F p.1 p.2}.Finite ∧ {p : P × P | F p.1 p.2}.ncard = k}.Nonempty :=
    ⟨_, R.rel, isGeneratingSet_self R, Set.toFinite _, rfl⟩
  obtain ⟨F, hFgen, hFfin, hFcard⟩ := Nat.sInf_mem hne
  exact ⟨F, isMinGenSet_iff_ncard_eq.mpr ⟨hFgen, hFfin, hFcard⟩⟩

/-- The discrete transfer order `⊥` has minimal generating number `0`. -/
@[simp]
theorem minGenNumber_bot : (⊥ : TransferOrder P).minGenNumber = 0 := by
  have hle : (⊥ : TransferOrder P).minGenNumber ≤ 0 := by
    simpa using minGenNumber_le_of_isGeneratingSet isGeneratingSet_bot_false Set.finite_empty
  exact Nat.eq_zero_of_le_zero hle

/-- On a finite partial order `P`, `R.minGenNumber = 0` if and only if `R = ⊥`. -/
theorem minGenNumber_eq_zero_iff [Finite P] {R : TransferOrder P} :
    R.minGenNumber = 0 ↔ R = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ minGenNumber_bot⟩
  obtain ⟨F, hF⟩ := exists_isMinGenSet R
  have hcard : {p : P × P | F p.1 p.2}.ncard = 0 := hF.ncard_eq.trans h
  have hempty : {p : P × P | F p.1 p.2} = ∅ := (Set.ncard_eq_zero hF.2.1).mp hcard
  have hFfalse : F = fun _ _ ↦ False := by
    ext x y
    exact iff_false_intro (Set.eq_empty_iff_forall_notMem.mp hempty (x, y))
  rw [← hF.1.2, hFfalse, transferClosure_false]

end TransferOrder

end GeneratingSets

section FinThreeGenerationWitnesses

namespace TransferOrder

/-- Proper intermediate transfer order on `Fin 3` generated by the single arrow `1 → 2`. -/
def finThreeOneTwo : TransferOrder (Fin 3) :=
  mkOfInf (fun x y : Fin 3 ↦ x = y ∨ x = 1 ∧ y = 2)
    (by
      rintro x y (rfl | ⟨rfl, rfl⟩)
      · exact le_rfl
      · decide)
    (fun x ↦ Or.inl rfl)
    (by
      rintro x y z (rfl | ⟨rfl, rfl⟩) h₂
      · exact h₂
      · rcases h₂ with rfl | ⟨h1, _⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · contradiction)
    (by
      rintro x y z (rfl | ⟨rfl, rfl⟩) hzy
      · rw [inf_of_le_right hzy]; exact Or.inl rfl
      · have hz : z = 0 ∨ z = 1 ∨ z = 2 := by omega
        rcases hz with rfl | rfl | rfl
        · exact Or.inl (by decide)
        · exact Or.inl (by decide)
        · exact Or.inr ⟨by decide, rfl⟩)

/-- Pointwise relation characterization for `finThreeOneTwo`. -/
@[simp, grind =]
lemma finThreeOneTwo_rel (x y : Fin 3) :
    finThreeOneTwo.rel x y ↔ x = y ∨ x = 1 ∧ y = 2 := Iff.rfl

/-- Proper intermediate transfer order on `Fin 3` generated by the single arrow `0 → 2` (containing
`0 → 1` and `0 → 2`, while missing `1 → 2`). -/
def finThreeZeroLe : TransferOrder (Fin 3) :=
  mkOfInf (fun x y : Fin 3 ↦ x = y ∨ x = 0)
    (by
      rintro x y (rfl | rfl)
      · exact le_rfl
      · exact Fin.zero_le y)
    (fun x ↦ Or.inl rfl)
    (by
      rintro x y z (rfl | rfl) h₂
      · exact h₂
      · exact Or.inr rfl)
    (by
      rintro x y z (rfl | rfl) hzy
      · rw [inf_of_le_right hzy]; exact Or.inl rfl
      · rw [min_eq_left (Fin.zero_le z)]; exact Or.inr rfl)

/-- Pointwise relation characterization for `finThreeZeroLe`. -/
@[simp, grind =]
lemma finThreeZeroLe_rel (x y : Fin 3) :
    finThreeZeroLe.rel x y ↔ x = y ∨ x = 0 := Iff.rfl

/-- Concrete minimal generating number computation:
`minGenNumber (⊥ : TransferOrder (Fin 3)) = 0`. -/
theorem minGenNumber_bot_finThree : (⊥ : TransferOrder (Fin 3)).minGenNumber = 0 :=
  minGenNumber_bot

/-- Concrete minimal generating number computation on the intermediate transfer order
`finThreeZeroOne`: `minGenNumber finThreeZeroOne = 1`. -/
theorem minGenNumber_finThreeZeroOne : finThreeZeroOne.minGenNumber = 1 := by
  let F : Fin 3 → Fin 3 → Prop := fun x y ↦ x = 0 ∧ y = 1
  have hgen : finThreeZeroOne.IsGeneratingSet F := by
    refine ⟨by rintro x y ⟨rfl, rfl⟩; decide, le_antisymm ?_ ?_⟩
    · refine (transferClosure_le_iff fun x y ⟨hx, hy⟩ ↦ by subst hx; subst hy; decide).mpr ?_
      intro x y ⟨hx, hy⟩
      exact Or.inr ⟨hx, hy⟩
    · intro x y hxy
      rcases (finThreeZeroOne_rel x y).mp hxy with rfl | ⟨rfl, rfl⟩
      · exact (transferClosure F).rel_refl x
      · exact le_transferClosure (fun x y ⟨hx, hy⟩ ↦ by subst hx; subst hy; decide) ⟨rfl, rfl⟩
  have hset : {p : Fin 3 × Fin 3 | F p.1 p.2} = {(0, 1)} := by
    ext ⟨x, y⟩
    simp [F, Prod.ext_iff]
  have hle : finThreeZeroOne.minGenNumber ≤ 1 := by
    have hcard : {p : Fin 3 × Fin 3 | F p.1 p.2}.ncard = 1 := by rw [hset, Set.ncard_singleton]
    exact hcard ▸ minGenNumber_le_of_isGeneratingSet_of_finite hgen
  have hne : finThreeZeroOne.minGenNumber ≠ 0 := fun h ↦
    bot_lt_finThreeZeroOne.ne' (minGenNumber_eq_zero_iff.mp h)
  omega

/-- Concrete minimal generating number computation:
`minGenNumber (⊤ : TransferOrder (Fin 3)) = 2`. -/
theorem minGenNumber_top_finThree : (⊤ : TransferOrder (Fin 3)).minGenNumber = 2 := by
  let F₀ : Fin 3 → Fin 3 → Prop := fun x y ↦ x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 2
  have hF₀le : ∀ x y : Fin 3, F₀ x y → x ≤ y := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  have hgen : (⊤ : TransferOrder (Fin 3)).IsGeneratingSet F₀ := by
    refine ⟨hF₀le, le_antisymm le_top fun x y hxy ↦ ?_⟩
    rw [top_rel] at hxy
    have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    have hy : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (transferClosure F₀).rel_refl 0
    · exact le_transferClosure hF₀le (Or.inl ⟨rfl, rfl⟩)
    · exact (transferClosure F₀).rel_trans
        (le_transferClosure hF₀le (Or.inl ⟨rfl, rfl⟩))
        (le_transferClosure hF₀le (Or.inr ⟨rfl, rfl⟩))
    · exact absurd hxy (by decide)
    · exact (transferClosure F₀).rel_refl 1
    · exact le_transferClosure hF₀le (Or.inr ⟨rfl, rfl⟩)
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact (transferClosure F₀).rel_refl 2
  have hset : {p : Fin 3 × Fin 3 | F₀ p.1 p.2} = {(0, 1), (1, 2)} := by
    ext ⟨x, y⟩
    simp [F₀, Prod.ext_iff]
  have hle : (⊤ : TransferOrder (Fin 3)).minGenNumber ≤ 2 := by
    have hpair : ({(0, 1), (1, 2)} : Set (Fin 3 × Fin 3)).ncard = 2 :=
      Set.ncard_pair (by decide)
    simpa [hset, hpair] using minGenNumber_le_of_isGeneratingSet_of_finite hgen
  have hnot : ¬ (⊤ : TransferOrder (Fin 3)).minGenNumber ≤ 1 := by
    intro hle1
    obtain ⟨F, hF⟩ := exists_isMinGenSet (⊤ : TransferOrder (Fin 3))
    have hcard : {p : Fin 3 × Fin 3 | F p.1 p.2}.ncard ≤ 1 := hF.ncard_eq.symm ▸ hle1
    rcases (Set.ncard_le_one_iff_eq hF.2.1).mp hcard with hempty | ⟨⟨a, b⟩, hsingle⟩
    · have hFbot : F = fun _ _ ↦ False := by
        ext x y
        exact iff_false_intro (Set.eq_empty_iff_forall_notMem.mp hempty (x, y))
      have htop_bot : (⊤ : TransferOrder (Fin 3)) = ⊥ := by
        rw [← hF.1.2, hFbot, transferClosure_false]
      exact bot_ne_top_finThree htop_bot.symm
    · have hab_mem : (a, b) ∈ {p : Fin 3 × Fin 3 | F p.1 p.2} := by
        rw [hsingle]; exact Set.mem_singleton _
      have hab_lt : a < b := hF.lt_of_rel hab_mem
      have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      have hFsub : ∀ {R : TransferOrder (Fin 3)}, R.rel a b → (⊤ : TransferOrder (Fin 3)) ≤ R := by
        intro R hRab
        rw [← hF.1.2]
        refine (transferClosure_le_iff hF.1.1).mpr fun x y hxy ↦ ?_
        have hmem : (x, y) ∈ ({(a, b)} : Set (Fin 3 × Fin 3)) := by rw [← hsingle]; exact hxy
        rcases Set.mem_singleton_iff.mp hmem with hpair
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact hRab
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd hab_lt (by decide)
      · have hleR := hFsub (R := finThreeZeroOne) (Or.inr ⟨rfl, rfl⟩)
        have h12 : finThreeZeroOne.rel 1 2 := hleR (by decide : (1 : Fin 3) ≤ 2)
        simp at h12
      · have hleR := hFsub (R := finThreeZeroLe) (Or.inr rfl)
        have h12 : finThreeZeroLe.rel 1 2 := hleR (by decide : (1 : Fin 3) ≤ 2)
        simp at h12
      · exact absurd hab_lt (by decide)
      · exact absurd hab_lt (by decide)
      · have hleR := hFsub (R := finThreeOneTwo) (Or.inr ⟨rfl, rfl⟩)
        have h01 : finThreeOneTwo.rel 0 1 := hleR (by decide : (0 : Fin 3) ≤ 1)
        simp at h01
      · exact absurd hab_lt (by decide)
      · exact absurd hab_lt (by decide)
      · exact absurd hab_lt (by decide)
  omega

end TransferOrder

end FinThreeGenerationWitnesses

end Order

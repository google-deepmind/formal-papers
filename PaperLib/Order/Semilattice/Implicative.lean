module

public import PaperLib.Order.Heyting.Brouwerian
public import PaperLib.Order.Heyting.Subdirect
public import PaperLib.Order.Lattice.FilterIdeal

/-!
# Implicative Meet-Semilattices, Filters, and Implicative Ultrafilters

This module develops unbundled implicative (Brouwerian) meet-semilattices
(`Order.IsImplicativeSemilattice` and `Order.semilatticeImp`), where binary meets `· ⊓ a` admit
right adjoints `Order.semilatticeImp a ·` without requiring binary joins `⊔`. We establish the
full residuation calculus, Glivenko's double-negation implication laws
(`Order.semilatticeImp_pseudocompl_pseudocompl_right`,
`Order.pseudocompl_pseudocompl_semilatticeImp`), Booleanization when double pseudocomplementation
is involutive (`Order.IsImplicativeSemilattice.toBooleanAlgebraOfInvolutive`,
`Order.IsImplicativeSemilattice.DoubleNegClosed`), closure under products, order isomorphisms,
Heyting structures, and principal downsets `Set.Iic p`, generated order filters
(`Order.PFilter.span`) with finite-meet and list characterizations, the equivalence between maximal
filters and implicative ultrafilters (`Order.PFilter.isMaximal_iff_isImplicativeUltrafilter`),
Zorn's Ultrafilter Lemma (`Order.PFilter.exists_isImplicativeUltrafilter_ge`), and concrete
separation witnesses (`Order.AboveTwoChain` with no binary joins, and failure of ultrafilter
separation on `Fin 3`).

## Main declarations

- `Order.IsImplicativeSemilattice`, `Order.isImplicativeSemilattice_iff`, `Order.semilatticeImp`,
  `Order.semilatticeImp_def`, `Order.le_semilatticeImp_iff`, `Order.eq_semilatticeImp_iff`,
  `Order.semilatticeImp_unique`: residuation of binary meets without binary joins and core
  adjunction API.
- `Order.inf_semilatticeImp_le`, `Order.le_semilatticeImp_inf`,
  `Order.le_semilatticeImp_self_right`, `Order.semilatticeImp_mono_right`,
  `Order.semilatticeImp_anti_left`, `Order.semilatticeImp_inf_right`,
  `Order.semilatticeImp_semilatticeImp`, `Order.semilatticeImp_comm_left`,
  `Order.semilatticeImp_self`, `Order.semilatticeImp_top`, `Order.top_semilatticeImp`,
  `Order.top_le_semilatticeImp_iff`, `Order.semilatticeImp_eq_top_iff`, `Order.bot_semilatticeImp`:
  general and topped residuation calculus.
- `Order.IsImplicativeSemilattice.toIsPseudocomplemented`,
  `Order.semilatticeImp_bot_eq_pseudocompl`, `Order.pseudocompl_le_semilatticeImp`,
  `Order.semilatticeImp_pseudocompl`, `Order.semilatticeImp_pseudocompl_pseudocompl_right`,
  `Order.pseudocompl_pseudocompl_semilatticeImp`,
  `Order.IsImplicativeSemilattice.toBooleanAlgebraOfInvolutive`,
  `Order.IsImplicativeSemilattice.DoubleNegClosed`: induced pseudocomplementation, Glivenko
  implication identities, Booleanization from involutive pseudocomplementation, and the Boolean
  regular locus.
- `GeneralizedHeytingAlgebra.toIsImplicativeSemilattice`, `Order.semilatticeImp_eq_himp`,
  `IsHeytingLattice.toIsImplicativeSemilattice`, `Order.semilatticeImp_eq_heytingImp`,
  `OrderIso.isImplicativeSemilattice`, `OrderIso.isImplicativeSemilattice_iff`,
  `OrderIso.map_semilatticeImp`, `Prod.instIsImplicativeSemilattice`,
  `Pi.instIsImplicativeSemilattice`, `Set.Iic.instIsImplicativeSemilattice`: Heyting bridges,
  products, order-isomorphism invariance, and principal-downset inheritance.
- `Order.isPFilter_iff_top_and_inf`, `Order.PFilter.span`,
  `Order.PFilter.mem_span_iff_list`, `Order.PFilter.mem_span_iff_finset`,
  `Order.PFilter.mem_sup_principal_iff_semilatticeImp_mem`, `Order.PFilter.IsMaximal`,
  `Order.PFilter.isMaximal_iff_univ`, `Order.PFilter.IsImplicativeUltrafilter`,
  `Order.PFilter.isImplicativeUltrafilter_iff_xor`,
  `Order.PFilter.isMaximal_iff_isImplicativeUltrafilter`,
  `Order.PFilter.exists_isImplicativeUltrafilter_ge`,
  `Order.PFilter.exists_isImplicativeUltrafilter`: filters, generated filters, deduction,
  maximal-ultrafilter equivalence, and Zorn extension.
- `Order.AboveTwoChain`, `Order.AboveTwoChain.not_exists_isLUB_left_right`,
  `Order.AboveTwoChain.not_exists_semilatticeSup`,
  `Order.fin3_isImplicativeUltrafilter_iff`,
  `Order.fin3_existsUnique_isImplicativeUltrafilter`,
  `Order.fin3_not_exists_isImplicativeUltrafilter_separating_two_one`: domain-authentic separation
  witnesses.

## References

* Francesca Guffanti, *Rich doctrines and Henkin's Theorem*, arXiv:2310.08374 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

/-! ### Implicative meet-semilattices and residuation calculus -/

/-- A meet-semilattice `L` is *implicative* (or *Brouwerian*) if every pair `a, b : L` admits a
relative pseudocomplement `c : L` satisfying `x ≤ c ↔ x ⊓ a ≤ b` for all `x : L`, without assuming
the existence of binary joins `⊔`. -/
class IsImplicativeSemilattice (L : Type*) [SemilatticeInf L] : Prop where
  /-- Every pair of elements admits a relative pseudocomplement with respect to `⊓`. -/
  exists_imp : ∀ a b : L, ∃ c : L, ∀ x : L, x ≤ c ↔ x ⊓ a ≤ b

/-- Characterization of `Order.IsImplicativeSemilattice` via existence of relative
pseudocomplements. -/
theorem isImplicativeSemilattice_iff {L : Type*} [SemilatticeInf L] :
    IsImplicativeSemilattice L ↔ ∀ a b : L, ∃ c : L, ∀ x : L, x ≤ c ↔ x ⊓ a ≤ b :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Uniqueness of relative pseudocomplements in any meet-semilattice. -/
theorem semilatticeImp_unique {L : Type*} [SemilatticeInf L] {a b c₁ c₂ : L}
    (h₁ : ∀ x : L, x ≤ c₁ ↔ x ⊓ a ≤ b) (h₂ : ∀ x : L, x ≤ c₂ ↔ x ⊓ a ≤ b) : c₁ = c₂ :=
  eq_of_forall_le_iff fun x ↦ (h₁ x).trans (h₂ x).symm

section SemilatticeInf

variable {L : Type*} [SemilatticeInf L] [IsImplicativeSemilattice L]

/-- The relative pseudocomplement (implication) `a → b` in an implicative meet-semilattice `L`. -/
noncomputable def semilatticeImp (a b : L) : L :=
  (IsImplicativeSemilattice.exists_imp a b).choose

/-- Definitional unfolding of `semilatticeImp`. -/
theorem semilatticeImp_def (a b : L) :
    semilatticeImp a b = (IsImplicativeSemilattice.exists_imp a b).choose := rfl

/-- Fundamental residuation adjunction `x ≤ semilatticeImp a b ↔ x ⊓ a ≤ b`. -/
@[simp, grind =] theorem le_semilatticeImp_iff {x a b : L} :
    x ≤ semilatticeImp a b ↔ x ⊓ a ≤ b :=
  (IsImplicativeSemilattice.exists_imp a b).choose_spec x

/-- Equality characterization for `semilatticeImp a b`. -/
theorem eq_semilatticeImp_iff {a b c : L} :
    c = semilatticeImp a b ↔ ∀ x : L, x ≤ c ↔ x ⊓ a ≤ b :=
  ⟨fun h _ ↦ h ▸ le_semilatticeImp_iff,
    fun h ↦ semilatticeImp_unique h fun _ ↦ le_semilatticeImp_iff⟩

/-- Modus ponens on the left: `semilatticeImp a b ⊓ a ≤ b`. -/
@[simp] theorem inf_semilatticeImp_le {a b : L} : semilatticeImp a b ⊓ a ≤ b :=
  le_semilatticeImp_iff.mp le_rfl

/-- Modus ponens on the right: `a ⊓ semilatticeImp a b ≤ b`. -/
@[simp] theorem le_semilatticeImp_inf {a b : L} : a ⊓ semilatticeImp a b ≤ b := by
  rw [inf_comm]; exact inf_semilatticeImp_le

/-- Weakening law: `b ≤ semilatticeImp a b`. -/
theorem le_semilatticeImp_self_right {a b : L} : b ≤ semilatticeImp a b :=
  le_semilatticeImp_iff.mpr inf_le_left

/-- Premise symmetry `x ≤ semilatticeImp a b ↔ a ≤ semilatticeImp x b`. -/
theorem le_semilatticeImp_comm {x a b : L} :
    x ≤ semilatticeImp a b ↔ a ≤ semilatticeImp x b := by
  simp only [le_semilatticeImp_iff, inf_comm]

/-- `semilatticeImp` is monotone in its consequent. -/
theorem semilatticeImp_mono_right {a b₁ b₂ : L} (h : b₁ ≤ b₂) :
    semilatticeImp a b₁ ≤ semilatticeImp a b₂ :=
  le_semilatticeImp_iff.mpr (inf_semilatticeImp_le.trans h)

/-- `semilatticeImp` is antitone in its antecedent. -/
theorem semilatticeImp_anti_left {a₁ a₂ b : L} (h : a₁ ≤ a₂) :
    semilatticeImp a₂ b ≤ semilatticeImp a₁ b :=
  le_semilatticeImp_iff.mpr ((inf_le_inf_left _ h).trans inf_semilatticeImp_le)

/-- Right meet distributivity of `semilatticeImp`. -/
@[simp] theorem semilatticeImp_inf_right (a b c : L) :
    semilatticeImp a (b ⊓ c) = semilatticeImp a b ⊓ semilatticeImp a c :=
  eq_of_forall_le_iff fun _ ↦ by simp only [le_semilatticeImp_iff, le_inf_iff]

/-- Currying law `semilatticeImp a (semilatticeImp b c) = semilatticeImp (a ⊓ b) c`. -/
theorem semilatticeImp_semilatticeImp (a b c : L) :
    semilatticeImp a (semilatticeImp b c) = semilatticeImp (a ⊓ b) c :=
  eq_of_forall_le_iff fun _ ↦ by simp only [le_semilatticeImp_iff, inf_assoc]

/-- Left commutativity of iterated `semilatticeImp`. -/
theorem semilatticeImp_comm_left (a b c : L) :
    semilatticeImp a (semilatticeImp b c) = semilatticeImp b (semilatticeImp a c) := by
  rw [semilatticeImp_semilatticeImp, semilatticeImp_semilatticeImp, inf_comm]

section OrderTop

variable [OrderTop L]

/-- Self-implication equals `⊤`. -/
@[simp] theorem semilatticeImp_self (a : L) : semilatticeImp a a = ⊤ :=
  top_unique (le_semilatticeImp_iff.mpr inf_le_right)

/-- Implication into `⊤` equals `⊤`. -/
@[simp] theorem semilatticeImp_top (a : L) : semilatticeImp a ⊤ = ⊤ :=
  top_unique (le_semilatticeImp_iff.mpr le_top)

/-- Implication out of `⊤` is the identity. -/
@[simp] theorem top_semilatticeImp (a : L) : semilatticeImp ⊤ a = a :=
  eq_of_forall_le_iff fun _ ↦ by simp only [le_semilatticeImp_iff, inf_top_eq]

/-- Top-entailment characterization: `⊤ ≤ semilatticeImp a b ↔ a ≤ b`. -/
theorem top_le_semilatticeImp_iff {a b : L} : ⊤ ≤ semilatticeImp a b ↔ a ≤ b := by
  rw [le_semilatticeImp_iff, top_inf_eq]

/-- Internal order characterization: `semilatticeImp a b = ⊤ ↔ a ≤ b`. -/
@[simp] theorem semilatticeImp_eq_top_iff {a b : L} : semilatticeImp a b = ⊤ ↔ a ≤ b := by
  rw [← top_le_iff, top_le_semilatticeImp_iff]

end OrderTop

section BoundedOrder

variable [BoundedOrder L]

/-- Implication out of `⊥` equals `⊤`. -/
@[simp] theorem bot_semilatticeImp (a : L) : semilatticeImp ⊥ a = ⊤ :=
  top_unique (le_semilatticeImp_iff.mpr (inf_le_right.trans bot_le))

end BoundedOrder

/-! ### Induced pseudocomplementation and Glivenko's implication laws -/

section OrderBot

variable [OrderBot L]

/-- Every implicative meet-semilattice with bottom element `⊥` is pseudocomplemented via
`a ↦ semilatticeImp a ⊥`. -/
instance (priority := 100) IsImplicativeSemilattice.toIsPseudocomplemented :
    IsPseudocomplemented L where
  exists_pseudocompl a := ⟨semilatticeImp a ⊥, fun x ↦ by
    simpa only [le_bot_iff] using (le_semilatticeImp_iff (x := x) (a := a) (b := ⊥))⟩

/-- In an implicative meet-semilattice with `⊥`, `semilatticeImp a ⊥` equals `pseudocompl a`. -/
@[simp] theorem semilatticeImp_bot_eq_pseudocompl (a : L) :
    semilatticeImp a ⊥ = pseudocompl a :=
  eq_pseudocompl_iff.mpr fun _ ↦ le_semilatticeImp_iff.trans le_bot_iff

/-- Ex falso bound: `pseudocompl a ≤ semilatticeImp a b`. -/
theorem pseudocompl_le_semilatticeImp (a b : L) : pseudocompl a ≤ semilatticeImp a b := by
  rw [← semilatticeImp_bot_eq_pseudocompl]
  exact semilatticeImp_mono_right bot_le

/-- Implication into a pseudocomplement curries to the pseudocomplement of the meet:
`semilatticeImp a (pseudocompl b) = pseudocompl (a ⊓ b)`. -/
theorem semilatticeImp_pseudocompl (a b : L) :
    semilatticeImp a (pseudocompl b) = pseudocompl (a ⊓ b) := by
  rw [← semilatticeImp_bot_eq_pseudocompl b, semilatticeImp_semilatticeImp,
    semilatticeImp_bot_eq_pseudocompl]

/-- Absorbing a repeated meet premise against its own pseudocomplement:
`x ⊓ y ≤ pseudocompl x ↔ y ≤ pseudocompl x`. -/
theorem inf_le_pseudocompl_self_iff (x y : L) :
    x ⊓ y ≤ pseudocompl x ↔ y ≤ pseudocompl x := by
  rw [le_pseudocompl_iff, le_pseudocompl_iff, inf_right_comm, inf_idem, inf_comm]

/-- Glivenko's right double-negation shift for implication in an implicative meet-semilattice
with `⊥`: `semilatticeImp a (pseudocompl (pseudocompl b))` equals
`pseudocompl (pseudocompl (semilatticeImp a b))`. -/
theorem semilatticeImp_pseudocompl_pseudocompl_right (a b : L) :
    semilatticeImp a (pseudocompl (pseudocompl b)) =
      pseudocompl (pseudocompl (semilatticeImp a b)) := by
  apply le_antisymm
  · rw [le_pseudocompl_iff]
    set u := semilatticeImp a (pseudocompl (pseudocompl b)) ⊓ pseudocompl (semilatticeImp a b)
    have hua_nb : u ⊓ a ≤ pseudocompl b :=
      (inf_le_left.trans inf_le_right).trans (pseudocompl_anti le_semilatticeImp_self_right)
    have hua_nnb : u ⊓ a ≤ pseudocompl (pseudocompl b) :=
      (inf_le_inf_right a inf_le_left).trans inf_semilatticeImp_le
    have hua_b : u ⊓ a ≤ b :=
      ((le_inf hua_nnb hua_nb).trans_eq pseudocompl_inf_eq_bot).trans bot_le
    have hu_imp : u ≤ semilatticeImp a b := le_semilatticeImp_iff.mpr hua_b
    exact le_bot_iff.mp ((le_inf inf_le_right hu_imp).trans_eq pseudocompl_inf_eq_bot)
  · rw [le_semilatticeImp_iff, le_pseudocompl_iff]
    have hanb : a ⊓ pseudocompl b ≤ pseudocompl (semilatticeImp a b) := by
      rw [le_pseudocompl_iff]
      refine le_bot_iff.mp ?_
      calc (a ⊓ pseudocompl b) ⊓ semilatticeImp a b
          = (semilatticeImp a b ⊓ a) ⊓ pseudocompl b := by ac_rfl
        _ ≤ b ⊓ pseudocompl b := inf_le_inf_right _ inf_semilatticeImp_le
        _ = ⊥ := inf_pseudocompl_eq_bot
    refine le_bot_iff.mp ?_
    calc (pseudocompl (pseudocompl (semilatticeImp a b)) ⊓ a) ⊓ pseudocompl b
        = pseudocompl (pseudocompl (semilatticeImp a b)) ⊓ (a ⊓ pseudocompl b) := inf_assoc _ _ _
      _ ≤ pseudocompl (pseudocompl (semilatticeImp a b)) ⊓
            pseudocompl (semilatticeImp a b) := inf_le_inf_left _ hanb
      _ = ⊥ := pseudocompl_inf_eq_bot

/-- Glivenko's implication homomorphism law in an implicative meet-semilattice with `⊥`:
`pseudocompl (pseudocompl (semilatticeImp a b))` equals
`semilatticeImp (pseudocompl (pseudocompl a)) (pseudocompl (pseudocompl b))`. -/
theorem pseudocompl_pseudocompl_semilatticeImp (a b : L) :
    pseudocompl (pseudocompl (semilatticeImp a b)) =
      semilatticeImp (pseudocompl (pseudocompl a)) (pseudocompl (pseudocompl b)) := by
  rw [← semilatticeImp_pseudocompl_pseudocompl_right, semilatticeImp_pseudocompl,
    semilatticeImp_pseudocompl]
  calc pseudocompl (a ⊓ pseudocompl b)
      = pseudocompl (pseudocompl (pseudocompl (a ⊓ pseudocompl b))) :=
        (pseudocompl_pseudocompl_pseudocompl _).symm
    _ = pseudocompl (pseudocompl (pseudocompl a) ⊓
          pseudocompl (pseudocompl (pseudocompl b))) := by
        rw [pseudocompl_pseudocompl_inf]
    _ = pseudocompl (pseudocompl (pseudocompl a) ⊓ pseudocompl b) := by
        rw [pseudocompl_pseudocompl_pseudocompl]

end OrderBot

end SemilatticeInf

/-! ### Booleanization from involutive pseudocomplementation and the regular locus -/

namespace IsImplicativeSemilattice

section Booleanization

variable {L : Type*} [SemilatticeInf L] [BoundedOrder L] [IsImplicativeSemilattice L]

/-- If a bounded implicative meet-semilattice `L` has involutive double pseudocomplementation
(`∀ a : L, pseudocompl (pseudocompl a) = a`), then
`a ⊔ b := pseudocompl (pseudocompl a ⊓ pseudocompl b)` supplies binary joins and extends `L` to a
`BooleanAlgebra` whose `toSemilatticeInf`, `toBoundedOrder`, `compl`, and `himp` agree with the
ambient operations. -/
@[instance_reducible]
noncomputable def toBooleanAlgebraOfInvolutive
    (hreg : ∀ a : L, pseudocompl (pseudocompl a) = a) : BooleanAlgebra L :=
  let supOp : L → L → L := fun a b ↦ pseudocompl (pseudocompl a ⊓ pseudocompl b)
  have hle_left : ∀ a b : L, a ≤ supOp a b := fun a b ↦
    (hreg a).symm.trans_le (pseudocompl_anti inf_le_left)
  have hle_right : ∀ a b : L, b ≤ supOp a b := fun a b ↦
    (hreg b).symm.trans_le (pseudocompl_anti inf_le_right)
  have hsup_le : ∀ a b c : L, a ≤ c → b ≤ c → supOp a b ≤ c := fun a b c hac hbc ↦
    (pseudocompl_anti (le_inf (pseudocompl_anti hac) (pseudocompl_anti hbc))).trans_eq (hreg c)
  let instLat : Lattice L :=
    { ‹SemilatticeInf L› with
      sup := supOp
      le_sup_left := hle_left
      le_sup_right := hle_right
      sup_le := hsup_le }
  let instDist : DistribLattice L :=
    @DistribLattice.ofInfSupLe L instLat fun x y z ↦ by
      change x ⊓ supOp y z ≤ supOp (x ⊓ y) (x ⊓ z)
      let s : L := supOp (x ⊓ y) (x ⊓ z)
      have hy : y ≤ semilatticeImp x s :=
        le_semilatticeImp_iff.mpr ((inf_comm y x).le.trans (hle_left (x ⊓ y) (x ⊓ z)))
      have hz : z ≤ semilatticeImp x s :=
        le_semilatticeImp_iff.mpr ((inf_comm z x).le.trans (hle_right (x ⊓ y) (x ⊓ z)))
      have hyz : supOp y z ≤ semilatticeImp x s := hsup_le y z _ hy hz
      rw [inf_comm]
      exact le_semilatticeImp_iff.mp hyz
  { instDist, ‹BoundedOrder L› with
    compl := pseudocompl
    sdiff := fun a b ↦ a ⊓ pseudocompl b
    himp := semilatticeImp
    inf_compl_le_bot := fun _ ↦ inf_pseudocompl_eq_bot.le
    top_le_sup_compl := fun a ↦ by
      change ⊤ ≤ pseudocompl (pseudocompl a ⊓ pseudocompl (pseudocompl a))
      rw [inf_pseudocompl_eq_bot, pseudocompl_bot]
    sdiff_eq := fun _ _ ↦ rfl
    himp_eq := fun a b ↦ by
      change semilatticeImp a b = pseudocompl (pseudocompl b ⊓ pseudocompl (pseudocompl a))
      rw [hreg a, inf_comm, ← semilatticeImp_pseudocompl,
        semilatticeImp_pseudocompl_pseudocompl_right, hreg (semilatticeImp a b)] }

/-- In `toBooleanAlgebraOfInvolutive hreg`, binary join is
`pseudocompl (pseudocompl a ⊓ pseudocompl b)`. -/
theorem toBooleanAlgebraOfInvolutive_sup
    (hreg : ∀ a : L, pseudocompl (pseudocompl a) = a) (a b : L) :
    @Max.max L (toBooleanAlgebraOfInvolutive hreg).toMax a b =
      pseudocompl (pseudocompl a ⊓ pseudocompl b) := rfl

/-- In `toBooleanAlgebraOfInvolutive hreg`, complement is `pseudocompl`. -/
theorem toBooleanAlgebraOfInvolutive_compl
    (hreg : ∀ a : L, pseudocompl (pseudocompl a) = a) (a : L) :
    @Compl.compl L (toBooleanAlgebraOfInvolutive hreg).toCompl a = pseudocompl a := rfl

/-- In `toBooleanAlgebraOfInvolutive hreg`, Heyting implication is `semilatticeImp`. -/
theorem toBooleanAlgebraOfInvolutive_himp
    (hreg : ∀ a : L, pseudocompl (pseudocompl a) = a) (a b : L) :
    @HImp.himp L (toBooleanAlgebraOfInvolutive hreg).toHImp a b = semilatticeImp a b := rfl

end Booleanization

/-- The locus of `¬¬`-closed (regular) elements of a bounded implicative meet-semilattice `L`. -/
@[ext]
structure DoubleNegClosed (L : Type*) [SemilatticeInf L] [BoundedOrder L]
    [IsImplicativeSemilattice L] where
  /-- Underlying element in `L`. -/
  val : L
  /-- Double-pseudocomplement fixed-point property `¬¬a = a`. -/
  prop : pseudocompl (pseudocompl val) = val

namespace DoubleNegClosed

variable {L : Type*} [SemilatticeInf L] [BoundedOrder L] [IsImplicativeSemilattice L]

attribute [coe] val

/-- `CoeOut` instance from `DoubleNegClosed L` to `L`. -/
instance instCoeOut : CoeOut (DoubleNegClosed L) L := ⟨val⟩

/-- Every element of `DoubleNegClosed L` equals its double pseudocomplement in `L`. -/
@[simp, grind =] theorem pseudocompl_pseudocompl_coe (a : DoubleNegClosed L) :
    pseudocompl (pseudocompl (a : L)) = a := a.prop

/-- Ambient meet-semilattice structure on `DoubleNegClosed L`. -/
noncomputable instance instSemilatticeInf : SemilatticeInf (DoubleNegClosed L) where
  le a b := (a : L) ≤ b
  le_refl a := le_refl (a : L)
  le_trans _ _ _ := le_trans
  le_antisymm _ _ hab hba := DoubleNegClosed.ext (le_antisymm hab hba)
  inf a b := ⟨(a : L) ⊓ b, by rw [pseudocompl_pseudocompl_inf, a.prop, b.prop]⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

/-- Ambient bounded-order structure on `DoubleNegClosed L`. -/
noncomputable instance instBoundedOrder : BoundedOrder (DoubleNegClosed L) where
  top := ⟨⊤, by rw [pseudocompl_top, pseudocompl_bot]⟩
  le_top a := (le_top : (a : L) ≤ ⊤)
  bot := ⟨⊥, by rw [pseudocompl_bot, pseudocompl_top]⟩
  bot_le a := (bot_le : (⊥ : L) ≤ a)

@[simp, norm_cast] theorem coe_le_coe {a b : DoubleNegClosed L} :
    (a : L) ≤ b ↔ a ≤ b := Iff.rfl

@[simp, norm_cast] theorem coe_inf (a b : DoubleNegClosed L) :
    ((a ⊓ b : DoubleNegClosed L) : L) = (a : L) ⊓ b := rfl

@[simp, norm_cast] theorem coe_top : ((⊤ : DoubleNegClosed L) : L) = ⊤ := rfl

@[simp, norm_cast] theorem coe_bot : ((⊥ : DoubleNegClosed L) : L) = ⊥ := rfl

/-- `DoubleNegClosed L` inherits `IsImplicativeSemilattice` via ambient `semilatticeImp`. -/
instance instIsImplicativeSemilattice : IsImplicativeSemilattice (DoubleNegClosed L) where
  exists_imp a b := ⟨⟨semilatticeImp (a : L) b, by
      rw [← semilatticeImp_pseudocompl_pseudocompl_right, b.prop]⟩,
    fun x ↦ (le_semilatticeImp_iff (x := (x : L)) (a := (a : L)) (b := (b : L)))⟩

@[simp, norm_cast, grind =] theorem coe_semilatticeImp (a b : DoubleNegClosed L) :
    ((semilatticeImp a b : DoubleNegClosed L) : L) = semilatticeImp (a : L) b := by
  have h : (⟨semilatticeImp (a : L) b, by
      rw [← semilatticeImp_pseudocompl_pseudocompl_right, b.prop]⟩ :
        DoubleNegClosed L) = semilatticeImp a b :=
    eq_semilatticeImp_iff.mpr fun x ↦
      le_semilatticeImp_iff (x := (x : L)) (a := (a : L)) (b := (b : L))
  exact (congrArg val h).symm

@[simp, norm_cast, grind =] theorem coe_pseudocompl (a : DoubleNegClosed L) :
    ((pseudocompl a : DoubleNegClosed L) : L) = pseudocompl (a : L) := by
  rw [← semilatticeImp_bot_eq_pseudocompl, coe_semilatticeImp, coe_bot,
    semilatticeImp_bot_eq_pseudocompl]

/-- Double pseudocomplementation is involutive on `DoubleNegClosed L`. -/
theorem pseudocompl_pseudocompl (a : DoubleNegClosed L) :
    pseudocompl (pseudocompl a) = a := by
  ext; simp

/-- Canonical `BooleanAlgebra` instance on `DoubleNegClosed L`. -/
noncomputable instance instBooleanAlgebra : BooleanAlgebra (DoubleNegClosed L) :=
  toBooleanAlgebraOfInvolutive pseudocompl_pseudocompl

@[simp, norm_cast] theorem coe_compl (a : DoubleNegClosed L) :
    ((aᶜ : DoubleNegClosed L) : L) = pseudocompl (a : L) :=
  coe_pseudocompl a

@[simp, norm_cast] theorem coe_himp (a b : DoubleNegClosed L) :
    ((a ⇨ b : DoubleNegClosed L) : L) = semilatticeImp (a : L) b :=
  coe_semilatticeImp a b

end DoubleNegClosed

/-- Double-negation retraction `a ↦ pseudocompl (pseudocompl a)` into `DoubleNegClosed L`. -/
noncomputable def toDoubleNegClosed {L : Type*} [SemilatticeInf L] [BoundedOrder L]
    [IsImplicativeSemilattice L] (a : L) : DoubleNegClosed L :=
  ⟨pseudocompl (pseudocompl a), pseudocompl_pseudocompl_pseudocompl (pseudocompl a)⟩

/-- Unfolding equation for `IsImplicativeSemilattice.toDoubleNegClosed`. -/
theorem toDoubleNegClosed_def {L : Type*} [SemilatticeInf L] [BoundedOrder L]
    [IsImplicativeSemilattice L] (a : L) :
    (toDoubleNegClosed a : L) = pseudocompl (pseudocompl a) := rfl

@[simp, norm_cast, grind =] theorem coe_toDoubleNegClosed {L : Type*} [SemilatticeInf L]
    [BoundedOrder L] [IsImplicativeSemilattice L] (a : L) :
    (toDoubleNegClosed a : L) = pseudocompl (pseudocompl a) := rfl

@[simp] theorem toDoubleNegClosed_bot {L : Type*} [SemilatticeInf L] [BoundedOrder L]
    [IsImplicativeSemilattice L] :
    toDoubleNegClosed (⊥ : L) = ⊥ := by
  apply DoubleNegClosed.ext
  rw [coe_toDoubleNegClosed, DoubleNegClosed.coe_bot, pseudocompl_bot, pseudocompl_top]

@[simp] theorem toDoubleNegClosed_top {L : Type*} [SemilatticeInf L] [BoundedOrder L]
    [IsImplicativeSemilattice L] :
    toDoubleNegClosed (⊤ : L) = ⊤ := by
  apply DoubleNegClosed.ext
  rw [coe_toDoubleNegClosed, DoubleNegClosed.coe_top, pseudocompl_top, pseudocompl_bot]

@[simp] theorem toDoubleNegClosed_inf {L : Type*} [SemilatticeInf L] [BoundedOrder L]
    [IsImplicativeSemilattice L] (a b : L) :
    toDoubleNegClosed (a ⊓ b) = toDoubleNegClosed a ⊓ toDoubleNegClosed b :=
  DoubleNegClosed.ext (pseudocompl_pseudocompl_inf a b)

@[simp] theorem toDoubleNegClosed_semilatticeImp {L : Type*} [SemilatticeInf L] [BoundedOrder L]
    [IsImplicativeSemilattice L] (a b : L) :
    toDoubleNegClosed (semilatticeImp a b) =
      toDoubleNegClosed a ⇨ toDoubleNegClosed b := by
  apply DoubleNegClosed.ext
  rw [coe_toDoubleNegClosed, DoubleNegClosed.coe_himp, coe_toDoubleNegClosed,
    coe_toDoubleNegClosed, pseudocompl_pseudocompl_semilatticeImp]

end IsImplicativeSemilattice

end Order

/-! ### Bridges to Heyting structures, order isomorphisms, products, and principal downsets -/

/-- Every `GeneralizedHeytingAlgebra` is an implicative meet-semilattice. -/
instance (priority := 100) GeneralizedHeytingAlgebra.toIsImplicativeSemilattice {L : Type*}
    [GeneralizedHeytingAlgebra L] : Order.IsImplicativeSemilattice L where
  exists_imp a b := ⟨a ⇨ b, fun _ ↦ _root_.le_himp_iff⟩

/-- On a `GeneralizedHeytingAlgebra` (hence on any `HeytingAlgebra` or `BooleanAlgebra`),
`Order.semilatticeImp` coincides with Heyting implication `⇨`. -/
theorem Order.semilatticeImp_eq_himp {L : Type*} [GeneralizedHeytingAlgebra L] (a b : L) :
    Order.semilatticeImp a b = a ⇨ b :=
  (Order.eq_semilatticeImp_iff.mpr fun _ ↦ le_himp_iff).symm

/-- Every `IsHeytingLattice` is an implicative meet-semilattice. -/
instance (priority := 100) IsHeytingLattice.toIsImplicativeSemilattice {L : Type*}
    [Lattice L] [BoundedOrder L] [IsHeytingLattice L] : Order.IsImplicativeSemilattice L where
  exists_imp a b := ⟨heytingImp a b, fun _ ↦ le_heytingImp_iff⟩

/-- On an `IsHeytingLattice`, `Order.semilatticeImp` coincides with `heytingImp`. -/
theorem Order.semilatticeImp_eq_heytingImp {L : Type*} [Lattice L] [BoundedOrder L]
    [IsHeytingLattice L] (a b : L) :
    Order.semilatticeImp a b = heytingImp a b :=
  (Order.eq_semilatticeImp_iff.mpr fun _ ↦ le_heytingImp_iff).symm

namespace OrderIso

open Order

variable {L₁ L₂ : Type*} [SemilatticeInf L₁] [SemilatticeInf L₂]

/-- Transfer `Order.IsImplicativeSemilattice` forward along an order isomorphism `L₁ ≃o L₂`. -/
theorem isImplicativeSemilattice [IsImplicativeSemilattice L₁] (e : L₁ ≃o L₂) :
    IsImplicativeSemilattice L₂ where
  exists_imp a b := ⟨e (semilatticeImp (e.symm a) (e.symm b)), fun x ↦ by
    rw [← e.symm_apply_le, le_semilatticeImp_iff, ← e.symm.map_inf, e.symm.le_iff_le]⟩

/-- `Order.IsImplicativeSemilattice` is invariant under order isomorphism. -/
theorem isImplicativeSemilattice_iff (e : L₁ ≃o L₂) :
    IsImplicativeSemilattice L₁ ↔ IsImplicativeSemilattice L₂ :=
  ⟨fun _ ↦ e.isImplicativeSemilattice, fun _ ↦ e.symm.isImplicativeSemilattice⟩

/-- Every order isomorphism between implicative meet-semilattices preserves
`Order.semilatticeImp`. -/
@[simp, grind =] theorem map_semilatticeImp [IsImplicativeSemilattice L₁]
    [IsImplicativeSemilattice L₂] (e : L₁ ≃o L₂) (a b : L₁) :
    e (semilatticeImp a b) = semilatticeImp (e a) (e b) := by
  refine eq_semilatticeImp_iff.mpr fun y ↦ ?_
  rw [← e.symm_apply_le, le_semilatticeImp_iff, ← e.le_iff_le, e.map_inf, e.apply_symm_apply]

end OrderIso

namespace Prod

open Order

variable {L₁ L₂ : Type*} [SemilatticeInf L₁] [SemilatticeInf L₂]
  [IsImplicativeSemilattice L₁] [IsImplicativeSemilattice L₂]

/-- Binary product of implicative meet-semilattices. -/
instance instIsImplicativeSemilattice : IsImplicativeSemilattice (L₁ × L₂) where
  exists_imp a b := ⟨(semilatticeImp a.1 b.1, semilatticeImp a.2 b.2), fun x ↦ by
    simp only [Prod.le_def, fst_inf, snd_inf, le_semilatticeImp_iff]⟩

@[simp, grind =] theorem fst_semilatticeImp (a b : L₁ × L₂) :
    (semilatticeImp a b).1 = semilatticeImp a.1 b.1 := by
  have h : (semilatticeImp a.1 b.1, semilatticeImp a.2 b.2) = semilatticeImp a b :=
    eq_semilatticeImp_iff.mpr fun _ ↦ by
      simp only [Prod.le_def, fst_inf, snd_inf, le_semilatticeImp_iff]
  exact (congrArg Prod.fst h).symm

@[simp, grind =] theorem snd_semilatticeImp (a b : L₁ × L₂) :
    (semilatticeImp a b).2 = semilatticeImp a.2 b.2 := by
  have h : (semilatticeImp a.1 b.1, semilatticeImp a.2 b.2) = semilatticeImp a b :=
    eq_semilatticeImp_iff.mpr fun _ ↦ by
      simp only [Prod.le_def, fst_inf, snd_inf, le_semilatticeImp_iff]
  exact (congrArg Prod.snd h).symm

end Prod

namespace Pi

open Order

variable {ι : Type*} {L : ι → Type*} [∀ i, SemilatticeInf (L i)]
  [∀ i, IsImplicativeSemilattice (L i)]

/-- Indexed product of implicative meet-semilattices. -/
instance instIsImplicativeSemilattice : IsImplicativeSemilattice (∀ i, L i) where
  exists_imp f g := ⟨fun i ↦ semilatticeImp (f i) (g i), fun h ↦ by
    simp only [le_def, inf_apply, le_semilatticeImp_iff]⟩

@[simp, grind =] theorem semilatticeImp_apply (f g : ∀ i, L i) (i : ι) :
    semilatticeImp f g i = semilatticeImp (f i) (g i) := by
  have h : (fun j ↦ semilatticeImp (f j) (g j)) = semilatticeImp f g :=
    eq_semilatticeImp_iff.mpr fun _ ↦ by simp only [le_def, inf_apply, le_semilatticeImp_iff]
  exact (congrFun h i).symm

end Pi

namespace Set.Iic

open Order

variable {L : Type*} [SemilatticeInf L] [IsImplicativeSemilattice L]

/-- Every principal downset `Set.Iic p = {x : L // x ≤ p}` of an implicative meet-semilattice
inherits `Order.IsImplicativeSemilattice`, with relative pseudocomplement `(a → b) ⊓ p`. -/
instance instIsImplicativeSemilattice (p : L) : IsImplicativeSemilattice (Set.Iic p) where
  exists_imp a b := ⟨⟨semilatticeImp a.val b.val ⊓ p, inf_le_right⟩, fun x ↦ by
    have hxp : x.val ≤ p := x.property
    change x.val ≤ semilatticeImp a.val b.val ⊓ p ↔ x.val ⊓ a.val ≤ b.val
    rw [le_inf_iff, and_iff_left hxp, le_semilatticeImp_iff]⟩

/-- Explicit subtype formula for `Order.semilatticeImp` on a principal downset `Set.Iic p`. -/
theorem semilatticeImp_eq (p : L) (a b : Set.Iic p) :
    semilatticeImp a b = ⟨semilatticeImp a.val b.val ⊓ p, inf_le_right⟩ :=
  (eq_semilatticeImp_iff.mpr fun x ↦ by
    have hxp : x.val ≤ p := x.property
    change x.val ≤ semilatticeImp a.val b.val ⊓ p ↔ x.val ⊓ a.val ≤ b.val
    rw [le_inf_iff, and_iff_left hxp, le_semilatticeImp_iff]).symm

@[simp, norm_cast, grind =] theorem coe_semilatticeImp (p : L) (a b : Set.Iic p) :
    ((semilatticeImp a b : Set.Iic p) : L) = semilatticeImp a.val b.val ⊓ p :=
  congrArg Subtype.val (semilatticeImp_eq p a b)

end Set.Iic

/-! ### Filters, generated filters, maximal filters, and implicative ultrafilters -/

/-- On a meet-semilattice with top, a subset `F : Set L` is an order filter (`Order.IsPFilter F`)
if and only if `⊤ ∈ F`, `F` is upward closed, and `F` is closed under binary meets. -/
theorem Order.isPFilter_iff_top_and_inf {L : Type*} [SemilatticeInf L] [OrderTop L]
    {F : Set L} :
    Order.IsPFilter F ↔
      ⊤ ∈ F ∧ (∀ ⦃a b : L⦄, a ∈ F → a ≤ b → b ∈ F) ∧
        (∀ ⦃a b : L⦄, a ∈ F → b ∈ F → a ⊓ b ∈ F) := by
  refine ⟨fun hF ↦ ?_, fun ⟨htop, hup, hinf⟩ ↦
    Order.IsPFilter.of_def ⟨⊤, htop⟩
      (fun a ha b hb ↦ ⟨a ⊓ b, hinf ha hb, inf_le_left, inf_le_right⟩)
      fun hab ha ↦ hup ha hab⟩
  let P : Order.PFilter L := hF.toPFilter
  exact ⟨P.top_mem, fun _ _ ha hab ↦ P.mem_of_le hab ha, fun _ _ ha hb ↦ P.inf_mem ha hb⟩

namespace Order.PFilter

section Span

variable {L : Type*} [SemilatticeInf L] [OrderTop L]

/-- The order filter generated by an arbitrary subset `E : Set L` of a meet-semilattice with top,
defined as the infimum of all order filters containing `E`. -/
def span (E : Set L) : Order.PFilter L :=
  sInf {F : Order.PFilter L | E ⊆ (F : Set L)}

/-- Definitional unfolding of `Order.PFilter.span`. -/
theorem span_def (E : Set L) :
    span E = sInf {F : Order.PFilter L | E ⊆ (F : Set L)} := rfl

/-- `Order.PFilter.span E` is the least order filter containing `E`. -/
@[simp] theorem span_le_iff {E : Set L} {F : Order.PFilter L} :
    span E ≤ F ↔ E ⊆ (F : Set L) :=
  ⟨fun h _ hx ↦ h (mem_sInf.mpr fun _ hG ↦ hG hx), fun h ↦ sInf_le h⟩

/-- Every element of `E` belongs to `Order.PFilter.span E`. -/
theorem subset_span (E : Set L) : E ⊆ (span E : Set L) :=
  span_le_iff.mp le_rfl

/-- Monotonicity of `Order.PFilter.span` under set inclusion. -/
theorem span_mono {E₁ E₂ : Set L} (h : E₁ ⊆ E₂) : span E₁ ≤ span E₂ :=
  span_le_iff.mpr (h.trans (subset_span E₂))

@[simp] theorem span_empty : span (∅ : Set L) = ⊥ :=
  le_antisymm (span_le_iff.mpr (Set.empty_subset _)) bot_le

@[simp] theorem span_singleton (a : L) : span ({a} : Set L) = principal a :=
  le_antisymm (span_le_iff.mpr (Set.singleton_subset_iff.mpr (mem_principal.mpr le_rfl)))
    (principal_le_iff.mpr (subset_span _ rfl))

@[simp] theorem span_coe (F : Order.PFilter L) : span (F : Set L) = F :=
  le_antisymm (span_le_iff.mpr Set.Subset.rfl) (subset_span _)

/-- Filter generation distributes over binary set unions. -/
theorem span_union (E₁ E₂ : Set L) : span (E₁ ∪ E₂) = span E₁ ⊔ span E₂ :=
  le_antisymm
    (span_le_iff.mpr (Set.union_subset
      ((subset_span E₁).trans (le_sup_left : span E₁ ≤ span E₁ ⊔ span E₂))
      ((subset_span E₂).trans (le_sup_right : span E₂ ≤ span E₁ ⊔ span E₂))))
    (sup_le (span_mono Set.subset_union_left) (span_mono Set.subset_union_right))

private lemma foldr_inf_append (l₁ l₂ : List L) :
    (l₁ ++ l₂).foldr (· ⊓ ·) ⊤ = l₁.foldr (· ⊓ ·) ⊤ ⊓ l₂.foldr (· ⊓ ·) ⊤ := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    simp only [List.cons_append, List.foldr_cons, ih, inf_assoc]

private lemma foldr_inf_mem {F : Order.PFilter L} {l : List L} (hl : ∀ a ∈ l, a ∈ F) :
    l.foldr (· ⊓ ·) ⊤ ∈ F := by
  induction l with
  | nil => exact F.top_mem
  | cons a l ih =>
    exact F.inf_mem (hl a List.mem_cons_self) (ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb))

/-- Finite-list meet characterization of the generated filter `Order.PFilter.span E`:
`x ∈ span E` iff `l.foldr (· ⊓ ·) ⊤ ≤ x` for some list `l` of elements of `E`. -/
theorem mem_span_iff_list {E : Set L} {x : L} :
    x ∈ span E ↔ ∃ l : List L, (∀ a ∈ l, a ∈ E) ∧ l.foldr (· ⊓ ·) ⊤ ≤ x := by
  let S : Set L := {y : L | ∃ l : List L, (∀ a ∈ l, a ∈ E) ∧ l.foldr (· ⊓ ·) ⊤ ≤ y}
  have hS : Order.IsPFilter S := Order.isPFilter_iff_top_and_inf.mpr
    ⟨⟨[], by simp, le_rfl⟩,
      fun _ _ ⟨l, hl, hle⟩ hab ↦ ⟨l, hl, hle.trans hab⟩,
      fun _ _ ⟨l₁, hl₁, h₁⟩ ⟨l₂, hl₂, h₂⟩ ↦
        ⟨l₁ ++ l₂, fun a ha ↦ (List.mem_append.mp ha).elim (hl₁ a) (hl₂ a),
          (foldr_inf_append l₁ l₂).le.trans (inf_le_inf h₁ h₂)⟩⟩
  have heq : span E = hS.toPFilter := le_antisymm
    (span_le_iff.mpr fun e he ↦ ⟨[e], by simpa using he, by simp⟩)
    (fun y ⟨l, hl, hle⟩ ↦
      (span E).mem_of_le hle (foldr_inf_mem fun a ha ↦ subset_span E (hl a ha)))
  exact SetLike.ext_iff.mp heq x

private lemma exists_finset_inf'_le_foldr {E : Set L} :
    ∀ (l : List L), l ≠ [] → (∀ a ∈ l, a ∈ E) →
      ∃ s : Finset L, (↑s : Set L) ⊆ E ∧ ∃ hs : s.Nonempty, s.inf' hs id ≤ l.foldr (· ⊓ ·) ⊤
  | [], hl, _ => (hl rfl).elim
  | [a], _, hlE =>
    ⟨{a}, by simpa using hlE a List.mem_cons_self,
      Finset.singleton_nonempty a, by simp⟩
  | a :: b :: t, _, hlE => by
    classical
    obtain ⟨s, hsE, hs, hle⟩ :=
      exists_finset_inf'_le_foldr (b :: t) (List.cons_ne_nil b t)
        (fun z hz ↦ hlE z (List.mem_cons_of_mem a hz))
    refine ⟨insert a s, ?_, Finset.insert_nonempty a s, ?_⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset (hlE a List.mem_cons_self) hsE
    · rw [Finset.inf'_insert hs, List.foldr_cons]
      exact inf_le_inf_left a hle

private lemma exists_list_foldr_le_inf' {E : Set L} {s : Finset L} (hs : s.Nonempty) :
    (↑s : Set L) ⊆ E → ∃ l : List L, (∀ a ∈ l, a ∈ E) ∧ l.foldr (· ⊓ ·) ⊤ ≤ s.inf' hs id := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton c =>
    intro hsE
    exact ⟨[c], fun z hz ↦ (List.mem_singleton.mp hz) ▸ hsE (Finset.mem_singleton_self c),
      by simp⟩
  | cons c t hct ht ih =>
    intro hsE
    have htE : (↑t : Set L) ⊆ E := fun z hz ↦ hsE (Finset.mem_cons.mpr (.inr hz))
    obtain ⟨l, hlE, hle⟩ := ih htE
    refine ⟨c :: l, fun z hz ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hzl
      · exact hsE (Finset.mem_cons.mpr (.inl rfl))
      · exact hlE z hzl
    · rw [List.foldr_cons, Finset.inf'_cons ht]
      exact inf_le_inf_left c hle

/-- Explicit finite-meet characterization of `Order.PFilter.span E`: `x ∈ span E` iff either
`x = ⊤` or `x` lies above the meet of a nonempty finite subset `s` of `E`. -/
theorem mem_span_iff_finset {E : Set L} {x : L} :
    x ∈ span E ↔
      x = ⊤ ∨ ∃ s : Finset L, (↑s : Set L) ⊆ E ∧ ∃ hs : s.Nonempty, s.inf' hs id ≤ x := by
  rw [mem_span_iff_list]
  constructor
  · rintro ⟨l, hlE, hle⟩
    rcases l with _ | ⟨a, t⟩
    · exact Or.inl (top_unique hle)
    · obtain ⟨s, hsE, hs, hsinf⟩ :=
        exists_finset_inf'_le_foldr (a :: t) (List.cons_ne_nil a t) hlE
      exact Or.inr ⟨s, hsE, hs, hsinf.trans hle⟩
  · rintro (rfl | ⟨s, hsE, hs, hle⟩)
    · exact ⟨[], by simp, le_rfl⟩
    · obtain ⟨l, hlE, hlinf⟩ := exists_list_foldr_le_inf' hs hsE
      exact ⟨l, hlE, hlinf.trans hle⟩

end Span

section Deduction

variable {L : Type*} [SemilatticeInf L] [OrderTop L] [IsImplicativeSemilattice L]

/-- Algebraic deduction theorem on an implicative meet-semilattice with top: `x` belongs to
`F ⊔ principal c` if and only if `Order.semilatticeImp c x ∈ F`. -/
theorem mem_sup_principal_iff_semilatticeImp_mem {F : Order.PFilter L} {c x : L} :
    x ∈ F ⊔ principal c ↔ semilatticeImp c x ∈ F := by
  let S : Set L := {y : L | semilatticeImp c y ∈ F}
  have hS : Order.IsPFilter S := Order.isPFilter_iff_top_and_inf.mpr
    ⟨by change semilatticeImp c ⊤ ∈ F; rw [semilatticeImp_top]; exact F.top_mem,
      fun _ _ ha hab ↦ F.mem_of_le (semilatticeImp_mono_right hab) ha,
      fun a b ha hb ↦ by
        change semilatticeImp c (a ⊓ b) ∈ F
        rw [semilatticeImp_inf_right]; exact F.inf_mem ha hb⟩
  have heq : F ⊔ principal c = hS.toPFilter := le_antisymm
    (sup_le (fun _ hy ↦ F.mem_of_le le_semilatticeImp_self_right hy)
      (principal_le_iff.mpr (show semilatticeImp c c ∈ F by
        rw [semilatticeImp_self]; exact F.top_mem)))
    fun y (hy : semilatticeImp c y ∈ F) ↦
      (F ⊔ principal c).mem_of_le inf_semilatticeImp_le
        ((F ⊔ principal c).inf_mem ((le_sup_left : F ≤ F ⊔ principal c) hy)
          ((le_sup_right : principal c ≤ F ⊔ principal c) (mem_principal.mpr le_rfl)))
  exact SetLike.ext_iff.mp heq x

/-- Algebraic deduction theorem for `span ((F : Set L) ∪ {c})`. -/
theorem mem_span_union_singleton_iff {F : Order.PFilter L} {c x : L} :
    x ∈ span ((F : Set L) ∪ {c}) ↔ semilatticeImp c x ∈ F := by
  rw [span_union, span_coe, span_singleton, mem_sup_principal_iff_semilatticeImp_mem]

end Deduction

section MaximalAndUltrafilter

/-- An order filter `F` on a preorder with bottom is *maximal* if it is a coatom in
`Order.PFilter L` (`F ≠ ⊤` and any strictly larger filter equals `⊤`). -/
def IsMaximal {L : Type*} [Preorder L] [OrderBot L] (F : Order.PFilter L) : Prop :=
  IsCoatom F

/-- Definitional unfolding of `Order.PFilter.IsMaximal`. -/
theorem isMaximal_def {L : Type*} [Preorder L] [OrderBot L] (F : Order.PFilter L) :
    F.IsMaximal = IsCoatom F := rfl

/-- Carrier-inclusion characterization of `Order.PFilter.IsMaximal`. -/
theorem isMaximal_iff_univ {L : Type*} [Preorder L] [OrderBot L] {F : Order.PFilter L} :
    F.IsMaximal ↔
      (F : Set L) ≠ Set.univ ∧
        ∀ G : Order.PFilter L, (F : Set L) ⊂ G → (G : Set L) = Set.univ := by
  rw [IsMaximal, IsCoatom, ← isProper_iff_ne_top, isProper_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun G ↦ ?_
  rw [SetLike.coe_ssubset_coe]
  exact imp_congr_right fun _ ↦
    ⟨fun h ↦ h ▸ rfl, fun h ↦ SetLike.coe_injective h⟩

/-- Every maximal filter is proper. -/
theorem IsMaximal.isProper {L : Type*} [Preorder L] [OrderBot L] {F : Order.PFilter L}
    (hF : F.IsMaximal) : F.IsProper :=
  isProper_iff_ne_top.mpr hF.1

variable {L : Type*} [SemilatticeInf L] [BoundedOrder L] [IsImplicativeSemilattice L]

/-- An order filter `F` on a bounded implicative meet-semilattice `L` is an *implicative
ultrafilter* if `F` is proper and for every `a : L`, either `a ∈ F` or `pseudocompl a ∈ F`. -/
def IsImplicativeUltrafilter (F : Order.PFilter L) : Prop :=
  F.IsProper ∧ ∀ a : L, a ∈ F ∨ pseudocompl a ∈ F

/-- Definitional unfolding of `Order.PFilter.IsImplicativeUltrafilter`. -/
theorem isImplicativeUltrafilter_def (F : Order.PFilter L) :
    F.IsImplicativeUltrafilter = (F.IsProper ∧ ∀ a : L, a ∈ F ∨ pseudocompl a ∈ F) := rfl

/-- Every implicative ultrafilter is a proper filter. -/
theorem IsImplicativeUltrafilter.isProper {F : Order.PFilter L}
    (hF : F.IsImplicativeUltrafilter) : F.IsProper := hF.1

/-- An implicative ultrafilter contains `a` or `pseudocompl a` for every `a : L`. -/
theorem IsImplicativeUltrafilter.mem_or_pseudocompl_mem {F : Order.PFilter L}
    (hF : F.IsImplicativeUltrafilter) (a : L) : a ∈ F ∨ pseudocompl a ∈ F := hF.2 a

/-- Exclusive-or characterization of implicative ultrafilters: `F` is an implicative ultrafilter
if and only if for every `a : L`, `Xor (a ∈ F) (pseudocompl a ∈ F)` holds. -/
@[simp] theorem isImplicativeUltrafilter_iff_xor {F : Order.PFilter L} :
    F.IsImplicativeUltrafilter ↔ ∀ a : L, Xor (a ∈ F) (pseudocompl a ∈ F) := by
  refine ⟨fun ⟨hprop, hor⟩ a ↦ ?_, fun hxor ↦ ?_⟩
  · have hboth : ¬ (a ∈ F ∧ pseudocompl a ∈ F) := fun ⟨ha, hna⟩ ↦
      isProper_iff_bot_notMem.mp hprop (inf_pseudocompl_eq_bot (a := a) ▸ F.inf_mem ha hna)
    rcases hor a with ha | hna
    · exact Or.inl ⟨ha, fun hna ↦ hboth ⟨ha, hna⟩⟩
    · exact Or.inr ⟨hna, fun ha ↦ hboth ⟨ha, hna⟩⟩
  · refine ⟨isProper_iff_bot_notMem.mpr ?_, fun a ↦ (hxor a).elim (Or.inl ∘ And.left)
      (Or.inr ∘ And.left)⟩
    rcases hxor ⊤ with ⟨_, hntop⟩ | ⟨hntop, htop⟩
    · rwa [pseudocompl_top] at hntop
    · exact (htop F.top_mem).elim

private lemma exists_inf_le_foldr_of_union_singleton {M : Type*} [SemilatticeInf M]
    [OrderTop M] (F : Order.PFilter M) (x : M) :
    ∀ (l : List M), (∀ a ∈ l, a ∈ (F : Set M) ∪ {x}) →
      ∃ y ∈ F, x ⊓ y ≤ l.foldr (· ⊓ ·) ⊤
  | [], _ => ⟨⊤, F.top_mem, inf_le_right⟩
  | a :: t, hl => by
    obtain ⟨y, hyF, hle⟩ :=
      exists_inf_le_foldr_of_union_singleton F x t fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
    rcases hl a List.mem_cons_self with haF | rfl
    · refine ⟨a ⊓ y, F.inf_mem haF hyF, ?_⟩
      calc x ⊓ (a ⊓ y) = a ⊓ (x ⊓ y) := by ac_rfl
        _ ≤ a ⊓ t.foldr (· ⊓ ·) ⊤ := inf_le_inf_left a hle
    · refine ⟨y, hyF, ?_⟩
      calc a ⊓ y = a ⊓ (a ⊓ y) := by rw [← inf_assoc, inf_idem]
        _ ≤ a ⊓ t.foldr (· ⊓ ·) ⊤ := inf_le_inf_left a hle

/-- On a bounded implicative meet-semilattice, an order filter is maximal if and only if it is an
implicative ultrafilter. -/
theorem isMaximal_iff_isImplicativeUltrafilter {F : Order.PFilter L} :
    F.IsMaximal ↔ F.IsImplicativeUltrafilter := by
  rw [isMaximal_iff_univ]
  constructor
  · rintro ⟨hne, hmax⟩
    refine ⟨isProper_iff.mpr hne, fun x ↦ ?_⟩
    by_cases hx : x ∈ F
    · exact Or.inl hx
    · right
      let G : Order.PFilter L := span ((F : Set L) ∪ {x})
      have hss : (F : Set L) ⊂ G :=
        Set.ssubset_iff_subset_ne.mpr
          ⟨Set.subset_union_left.trans (subset_span _),
            fun heq ↦ hx (SetLike.mem_coe.mp (heq ▸ subset_span _ (Or.inr rfl)))⟩
      have hnxG : pseudocompl x ∈ G := by
        rw [← SetLike.mem_coe, hmax G hss]; trivial
      obtain ⟨l, hl, hle⟩ := mem_span_iff_list.mp hnxG
      obtain ⟨y, hyF, hxy⟩ := exists_inf_le_foldr_of_union_singleton F x l hl
      exact F.mem_of_le ((inf_le_pseudocompl_self_iff x y).mp (hxy.trans hle)) hyF
  · rintro ⟨hprop, hor⟩
    refine ⟨isProper_iff.mp hprop, fun G hFG ↦ ?_⟩
    obtain ⟨y, hyG, hyF⟩ := Set.exists_of_ssubset hFG
    have hnyF : pseudocompl y ∈ F := (hor y).resolve_left hyF
    have hbotG : (⊥ : L) ∈ G :=
      inf_pseudocompl_eq_bot (a := y) ▸ G.inf_mem hyG (hFG.1 hnyF)
    exact congrArg SetLike.coe (bot_mem_iff_eq_top.mp hbotG)

/-- Ultrafilter Lemma for bounded implicative meet-semilattices: every proper filter `F` extends
to an implicative ultrafilter `U ≥ F`. -/
theorem exists_isImplicativeUltrafilter_ge {F : Order.PFilter L} (hF : F.IsProper) :
    ∃ U : Order.PFilter L, F ≤ U ∧ U.IsImplicativeUltrafilter := by
  obtain ⟨U, hFU, hUmax⟩ := exists_le_maximal_notMem (isProper_iff_bot_notMem.mp hF)
  refine ⟨U, hFU, isMaximal_iff_isImplicativeUltrafilter.mp ⟨?_, fun G hUG ↦ ?_⟩⟩
  · exact isProper_iff_ne_top.mp (isProper_iff_bot_notMem.mpr hUmax.prop)
  · by_contra hGne
    have hGbot : (⊥ : L) ∉ G := isProper_iff_bot_notMem.mp (isProper_iff_ne_top.mpr hGne)
    exact hUG.not_ge (hUmax.le_of_ge hGbot hUG.le)

/-- Every nontrivial bounded implicative meet-semilattice admits an implicative ultrafilter. -/
theorem exists_isImplicativeUltrafilter [Nontrivial L] :
    ∃ U : Order.PFilter L, U.IsImplicativeUltrafilter := by
  have hbot : (⊥ : Order.PFilter L).IsProper :=
    isProper_iff_bot_notMem.mpr (by rw [mem_bot]; exact bot_ne_top)
  obtain ⟨U, -, hU⟩ := exists_isImplicativeUltrafilter_ge hbot
  exact ⟨U, hU⟩

end MaximalAndUltrafilter

end Order.PFilter

/-! ### Domain-authentic separation witnesses -/

namespace Order

/-- Poset consisting of bottom `bot`, two incomparable elements `left` and `right` with
`left ⊓ right = bot`, and a strictly descending chain `topChain 0 > topChain 1 > ...` above both
`left` and `right`. It forms a nontrivial bounded implicative meet-semilattice with no binary
joins, separating `IsImplicativeSemilattice` from `HeytingAlgebra`. -/
inductive AboveTwoChain : Type
  /-- Least element `⊥`. -/
  | bot : AboveTwoChain
  /-- Left atom above `bot`. -/
  | left : AboveTwoChain
  /-- Right atom above `bot`, incomparable with `left`. -/
  | right : AboveTwoChain
  /-- Element `n` of the infinite descending chain `topChain 0 > topChain 1 > ...` above `left`
  and `right`. -/
  | topChain (n : ℕ) : AboveTwoChain
  deriving DecidableEq

namespace AboveTwoChain

/-- Explicit binary meet operation on `Order.AboveTwoChain`. -/
def infOp : AboveTwoChain → AboveTwoChain → AboveTwoChain
  | .bot, _ => .bot
  | _, .bot => .bot
  | .left, .left => .left
  | .left, .right => .bot
  | .left, .topChain _ => .left
  | .right, .left => .bot
  | .right, .right => .right
  | .right, .topChain _ => .right
  | .topChain _, .left => .left
  | .topChain _, .right => .right
  | .topChain m, .topChain n => .topChain (max m n)

/-- Explicit partial-order predicate on `Order.AboveTwoChain`. -/
def leRel : AboveTwoChain → AboveTwoChain → Prop
  | .bot, _ => True
  | .left, .left => True
  | .left, .topChain _ => True
  | .right, .right => True
  | .right, .topChain _ => True
  | .topChain m, .topChain n => n ≤ m
  | _, _ => False

/-- Meet-semilattice structure on `Order.AboveTwoChain`. -/
instance instSemilatticeInf : SemilatticeInf AboveTwoChain where
  le := leRel
  le_refl x := by cases x <;> simp [leRel]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;>
      first | trivial | (dsimp only [leRel] at hxy hyz ⊢; omega)
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;>
      first | rfl | contradiction | (dsimp only [leRel] at hxy hyx; congr 1; omega)
  inf := infOp
  inf_le_left x y := by cases x <;> cases y <;> simp [infOp, leRel]
  inf_le_right x y := by cases x <;> cases y <;> simp [infOp, leRel]
  le_inf x y z hxy hxz := by
    cases x <;> cases y <;> cases z <;>
      first | trivial |
        (dsimp only [infOp, leRel] at hxy hxz ⊢; exact Nat.max_le.mpr ⟨hxy, hxz⟩)

/-- Bounded-order structure on `Order.AboveTwoChain`, with `⊥ = bot` and `⊤ = topChain 0`. -/
instance instBoundedOrder : BoundedOrder AboveTwoChain where
  top := .topChain 0
  le_top x := by
    change leRel x (.topChain 0)
    cases x <;> first | trivial | exact Nat.zero_le _
  bot := .bot
  bot_le x := by
    change leRel .bot x
    trivial

/-- `Order.AboveTwoChain` is nontrivial (`bot ≠ topChain 0`). -/
instance instNontrivial : Nontrivial AboveTwoChain :=
  ⟨⟨.bot, .topChain 0, by decide⟩⟩

/-- Explicit relative pseudocomplement operation on `Order.AboveTwoChain`. -/
def impOp : AboveTwoChain → AboveTwoChain → AboveTwoChain
  | .bot, _ => .topChain 0
  | .left, .bot => .right
  | .left, .left => .topChain 0
  | .left, .right => .right
  | .left, .topChain _ => .topChain 0
  | .right, .bot => .left
  | .right, .left => .left
  | .right, .right => .topChain 0
  | .right, .topChain _ => .topChain 0
  | .topChain _, .bot => .bot
  | .topChain _, .left => .left
  | .topChain _, .right => .right
  | .topChain m, .topChain n => if n ≤ m then .topChain 0 else .topChain n

/-- `Order.AboveTwoChain` is a bounded implicative meet-semilattice. -/
instance instIsImplicativeSemilattice : IsImplicativeSemilattice AboveTwoChain where
  exists_imp a b := ⟨impOp a b, fun x ↦ by
    change leRel x (impOp a b) ↔ leRel (infOp x a) b
    cases a with
    | bot =>
      cases b <;> cases x <;> dsimp only [impOp, infOp, leRel] <;> simp
    | left =>
      cases b <;> cases x <;> dsimp only [impOp, infOp, leRel] <;> simp
    | right =>
      cases b <;> cases x <;> dsimp only [impOp, infOp, leRel] <;> simp
    | topChain m =>
      cases b with
      | bot => cases x <;> dsimp only [impOp, infOp, leRel] <;> simp
      | left => cases x <;> dsimp only [impOp, infOp, leRel] <;> simp
      | right => cases x <;> dsimp only [impOp, infOp, leRel] <;> simp
      | topChain n =>
        cases x with
        | bot => rfl
        | left => dsimp only [impOp, infOp, leRel]; split_ifs <;> simp
        | right => dsimp only [impOp, infOp, leRel]; split_ifs <;> simp
        | topChain k =>
          dsimp only [impOp, infOp, leRel]
          split_ifs with hnm <;> dsimp only [leRel] <;> omega⟩

/-- The incomparable pair `{left, right}` admits no least upper bound in `Order.AboveTwoChain`. -/
theorem not_exists_isLUB_left_right :
    ¬ ∃ s : AboveTwoChain, IsLUB {AboveTwoChain.left, AboveTwoChain.right} s := by
  rintro ⟨s, hs⟩
  have hl : AboveTwoChain.left ≤ s := hs.1 (Or.inl rfl)
  have hr : AboveTwoChain.right ≤ s := hs.1 (Or.inr rfl)
  cases s with
  | bot => exact hl
  | left => exact hr
  | right => exact hl
  | topChain n =>
    have hub : AboveTwoChain.topChain (n + 1) ∈
        upperBounds {AboveTwoChain.left, AboveTwoChain.right} := by
      rintro x (rfl | rfl) <;> trivial
    have hle : AboveTwoChain.topChain n ≤ AboveTwoChain.topChain (n + 1) := hs.2 hub
    change n + 1 ≤ n at hle
    omega

/-- `Order.AboveTwoChain` admits no `SemilatticeSup` (hence no `Lattice` or `HeytingAlgebra`)
structure inducing its partial order. -/
theorem not_exists_semilatticeSup :
    ¬ ∃ S : SemilatticeSup AboveTwoChain,
        S.toPartialOrder = instSemilatticeInf.toPartialOrder := by
  rintro ⟨S, hpo⟩
  have hle : ∀ x y : AboveTwoChain, @LE.le AboveTwoChain S.toLE x y ↔ x ≤ y := fun x y ↦ by
    have h := congrArg (·.toLE) hpo
    rw [h]
  apply not_exists_isLUB_left_right
  refine ⟨@Max.max AboveTwoChain S.toMax .left .right, ?_, fun u hu ↦ ?_⟩
  · rintro x (rfl | rfl)
    · exact (hle _ _).mp (@le_sup_left AboveTwoChain S .left .right)
    · exact (hle _ _).mp (@le_sup_right AboveTwoChain S .left .right)
  · exact (hle _ _).mp
      (@sup_le AboveTwoChain S .left .right u
        ((hle _ _).mpr (hu (Or.inl rfl))) ((hle _ _).mpr (hu (Or.inr rfl))))

end AboveTwoChain

/-- On `Fin 3`, the principal filter `principal 1 = {1, 2}` is an implicative ultrafilter. -/
theorem fin3_isImplicativeUltrafilter_principal_one :
    (Order.PFilter.principal (1 : Fin 3)).IsImplicativeUltrafilter := by
  refine ⟨Order.PFilter.isProper_iff_bot_notMem.mpr
    (by rw [Order.PFilter.mem_principal]; decide), fun a ↦ ?_⟩
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]; have := a.isLt; omega
  rcases ha with rfl | rfl | rfl
  · right
    have h0 : pseudocompl (0 : Fin 3) = 2 := pseudocompl_bot
    rw [h0, Order.PFilter.mem_principal]; decide
  · left; rw [Order.PFilter.mem_principal]
  · left; rw [Order.PFilter.mem_principal]; decide

/-- On `Fin 3` (`0 < 1 < 2`), `{1, 2} = principal 1` is the unique implicative ultrafilter. -/
theorem fin3_isImplicativeUltrafilter_iff {U : Order.PFilter (Fin 3)} :
    U.IsImplicativeUltrafilter ↔ U = Order.PFilter.principal 1 := by
  refine ⟨fun hU ↦ SetLike.ext fun x ↦ ?_,
    fun h ↦ h ▸ fin3_isImplicativeUltrafilter_principal_one⟩
  have h0 : (0 : Fin 3) ∉ U := Order.PFilter.isProper_iff_bot_notMem.mp hU.isProper
  have h1 : (1 : Fin 3) ∈ U := by
    rcases hU.mem_or_pseudocompl_mem 1 with h1 | hn1
    · exact h1
    · rw [fin3_pseudocompl_one] at hn1; exact (h0 hn1).elim
  have hx : x = 0 ∨ x = 1 ∨ x = 2 := by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]; have := x.isLt; omega
  rcases hx with rfl | rfl | rfl
  · rw [Order.PFilter.mem_principal]
    exact ⟨fun h ↦ (h0 h).elim, fun h ↦ absurd h (by decide)⟩
  · rw [Order.PFilter.mem_principal]
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ h1⟩
  · rw [Order.PFilter.mem_principal]
    exact ⟨fun _ ↦ by decide, fun _ ↦ U.top_mem⟩

/-- `principal 1 = {1, 2}` is the unique `IsImplicativeUltrafilter` on `Fin 3`. -/
theorem fin3_existsUnique_isImplicativeUltrafilter :
    ∃! U : Order.PFilter (Fin 3), U.IsImplicativeUltrafilter :=
  ⟨Order.PFilter.principal 1, fin3_isImplicativeUltrafilter_principal_one,
    fun _ hU ↦ fin3_isImplicativeUltrafilter_iff.mp hU⟩

/-- In `Fin 3`, `(2 : Fin 3) ¬≤ 1`. -/
theorem fin3_two_not_le_one : ¬ ((2 : Fin 3) ≤ 1) := by decide

/-- Failure of ultrafilter separation on bounded implicative meet-semilattices: on `Fin 3`,
`(2 : Fin 3) ¬≤ 1`, yet no implicative ultrafilter contains `2` and omits `1`. -/
theorem fin3_not_exists_isImplicativeUltrafilter_separating_two_one :
    ¬ ∃ U : Order.PFilter (Fin 3),
        U.IsImplicativeUltrafilter ∧ (2 : Fin 3) ∈ U ∧ (1 : Fin 3) ∉ U := by
  rintro ⟨U, hU, -, h1not⟩
  rw [fin3_isImplicativeUltrafilter_iff] at hU
  exact h1not (hU ▸ Order.PFilter.mem_principal.mpr le_rfl)

end Order

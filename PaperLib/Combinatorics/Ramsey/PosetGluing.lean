module

public import PaperLib.Combinatorics.Ramsey.PosetRamsey
public import PaperLib.Order.Lattice.GluedOrdinalSum
public import PaperLib.Order.PartialOrder.SeriesParallel.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

/-!
# Off-Diagonal Poset Ramsey Numbers, Prefix Chains, and Poset Gluing

Theory of two-color off-diagonal Boolean-lattice poset Ramsey numbers
$R_{\mathrm{pos}}(P, Q)$ (`Order.posetRamsey₂ P Q`), amalgamated order embeddings on glued ordinal
sums $L \oplus M$ (`OrdinalSum.glueOrderEmbedding`), Winter's off-diagonal poset-gluing bounds, the
disjoint principal-ideal product isomorphism, the Grósz–Methuku–Tompkins / Axenovich–Winter
red-cube versus blue-prefix-chain dichotomy, and exact chain / fiberwise antichain bounds.

## Main declarations
- `Order.IsPosetRamsey₂On`, `Order.IsPosetRamsey₂`, `Order.posetRamsey₂`,
  `Order.exists_isPosetRamsey₂`: off-diagonal poset Ramsey API, bridges, and cube lower bound.
- `OrdinalSum.instFinite`, `OrdinalSum.lt_iff_cases`, `OrdinalSum.glueOrderEmbedding`,
  `Order.posetRamsey₂_ordinalSum_le`: ordinal-sum amalgamation and poset-gluing bounds.
- `Order.finsetIicProdOrderIso`, `Order.prefixFinset`,
  `Order.exists_red_finset_or_blue_prefixChain`: product decomposition and prefix dichotomy.
- `Order.posetRamsey₂_fin_succ_finset_fin`, `Order.posetRamsey₂_fin_finset_fin`,
  `Order.posetRamsey₂_antichainPoset_le_add_of_antichain`,
  `Order.posetRamsey₂_antichainPoset_two_finset_fin`: exact chain formula and antichain bounds.

## References

* Christian Winter, *Poset Ramsey number $R(P,Q_n)$. I. Complete multipartite posets*,
  arXiv:2204.03010 (2022) (source licensed under CC BY 4.0).
-/
@[expose] public section
universe u v
open PaperLib.Order (AntichainPoset)

/-! ### 1. Two-Color Off-Diagonal Poset Ramsey Numbers -/
namespace Order
section OffDiagonalDefs

/-- Every two-coloring `χ : H → Bool` yields a `false`-copy of `P` or a `true`-copy of `Q`. -/
def IsPosetRamsey₂On (H P Q : Type*) [LE H] [LE P] [LE Q] : Prop :=
  ∀ χ : H → Bool, HasMonoPosetCopy P χ false ∨ HasMonoPosetCopy Q χ true

lemma isPosetRamsey₂On_def (H P Q : Type*) [LE H] [LE P] [LE Q] :
    IsPosetRamsey₂On H P Q =
      (∀ χ : H → Bool, HasMonoPosetCopy P χ false ∨ HasMonoPosetCopy Q χ true) := rfl

@[simp, grind =] lemma isPosetRamsey₂On_iff {H P Q : Type*} [LE H] [LE P] [LE Q] :
    IsPosetRamsey₂On H P Q ↔
      ∀ χ : H → Bool, HasMonoPosetCopy P χ false ∨ HasMonoPosetCopy Q χ true := Iff.rfl

/-- `Finset (Fin N)` is two-color off-diagonal poset-Ramsey for `(P, Q)`. -/
def IsPosetRamsey₂ (N : ℕ) (P Q : Type*) [LE P] [LE Q] : Prop :=
  IsPosetRamsey₂On (Finset (Fin N)) P Q

lemma isPosetRamsey₂_def (N : ℕ) (P Q : Type*) [LE P] [LE Q] :
    IsPosetRamsey₂ N P Q = IsPosetRamsey₂On (Finset (Fin N)) P Q := rfl

@[grind =] lemma isPosetRamsey₂_iff {N : ℕ} {P Q : Type*} [LE P] [LE Q] :
    IsPosetRamsey₂ N P Q ↔
      ∀ χ : Finset (Fin N) → Bool, HasMonoPosetCopy P χ false ∨ HasMonoPosetCopy Q χ true := Iff.rfl

/-- Least `N : ℕ` such that `Finset (Fin N)` is off-diagonal poset-Ramsey for `(P, Q)`. -/
noncomputable def posetRamsey₂ (P Q : Type*) [LE P] [LE Q] : ℕ :=
  sInf {N : ℕ | IsPosetRamsey₂ N P Q}

lemma posetRamsey₂_def (P Q : Type*) [LE P] [LE Q] :
    posetRamsey₂ P Q = sInf {N : ℕ | IsPosetRamsey₂ N P Q} := rfl

end OffDiagonalDefs

section OffDiagonalFunctoriality

/-- Covariance of `IsPosetRamsey₂On` under order embeddings of the host poset. -/
theorem IsPosetRamsey₂On.of_orderEmbedding_host {H₁ H₂ P Q : Type*} [LE H₁] [LE H₂] [LE P] [LE Q]
    (g : H₁ ↪o H₂) (h : IsPosetRamsey₂On H₁ P Q) : IsPosetRamsey₂On H₂ P Q := fun χ ↦
  (h (χ ∘ g)).imp (fun hp ↦ hp.of_orderEmbedding_right g) (fun hq ↦ hq.of_orderEmbedding_right g)

/-- Invariance of `IsPosetRamsey₂On` under order isomorphism of the host poset. -/
theorem _root_.OrderIso.isPosetRamsey₂On_iff {H₁ H₂ P Q : Type*} [LE H₁] [LE H₂] [LE P] [LE Q]
    (e : H₁ ≃o H₂) : IsPosetRamsey₂On H₁ P Q ↔ IsPosetRamsey₂On H₂ P Q :=
  ⟨fun h ↦ h.of_orderEmbedding_host e.toOrderEmbedding,
   fun h ↦ h.of_orderEmbedding_host e.symm.toOrderEmbedding⟩

/-- Contravariance of `IsPosetRamsey₂On` in the first target poset along an order embedding. -/
theorem IsPosetRamsey₂On.of_orderEmbedding_left {H P₁ P₂ Q : Type*} [LE H] [LE P₁] [LE P₂] [LE Q]
    (f : P₁ ↪o P₂) (h : IsPosetRamsey₂On H P₂ Q) : IsPosetRamsey₂On H P₁ Q := fun χ ↦
  (h χ).imp_left fun hp ↦ hp.of_orderEmbedding_left f

/-- Contravariance of `IsPosetRamsey₂On` in the second target poset along an order embedding. -/
theorem IsPosetRamsey₂On.of_orderEmbedding_right {H P Q₁ Q₂ : Type*} [LE H] [LE P] [LE Q₁] [LE Q₂]
    (f : Q₁ ↪o Q₂) (h : IsPosetRamsey₂On H P Q₂) : IsPosetRamsey₂On H P Q₁ := fun χ ↦
  (h χ).imp_right fun hq ↦ hq.of_orderEmbedding_left f

/-- Symmetry of `IsPosetRamsey₂On` obtained by negating Boolean colors. -/
theorem IsPosetRamsey₂On.symm {H P Q : Type*} [LE H] [LE P] [LE Q]
    (h : IsPosetRamsey₂On H P Q) : IsPosetRamsey₂On H Q P := fun χ ↦ by
  rcases h (fun x ↦ !χ x) with hp | hq
  · obtain ⟨f, hf⟩ := hasMonoPosetCopy_iff.mp hp
    refine Or.inr (hasMonoPosetCopy_iff.mpr ⟨f, fun x ↦ ?_⟩)
    have hx := hf x; cases hb : χ (f x) <;> simp [hb] at hx ⊢
  · obtain ⟨f, hf⟩ := hasMonoPosetCopy_iff.mp hq
    refine Or.inl (hasMonoPosetCopy_iff.mpr ⟨f, fun x ↦ ?_⟩)
    have hx := hf x; cases hb : χ (f x) <;> simp [hb] at hx ⊢

/-- Symmetry equivalence for `Order.IsPosetRamsey₂On`. -/
theorem isPosetRamsey₂On_comm {H P Q : Type*} [LE H] [LE P] [LE Q] :
    IsPosetRamsey₂On H P Q ↔ IsPosetRamsey₂On H Q P :=
  ⟨IsPosetRamsey₂On.symm, IsPosetRamsey₂On.symm⟩

/-- Invariance of `Order.IsPosetRamsey₂On` under target order isomorphisms. -/
theorem isPosetRamsey₂On_congr {H P₁ P₂ Q₁ Q₂ : Type*} [LE H] [LE P₁] [LE P₂] [LE Q₁] [LE Q₂]
    (eP : P₁ ≃o P₂) (eQ : Q₁ ≃o Q₂) : IsPosetRamsey₂On H P₁ Q₁ ↔ IsPosetRamsey₂On H P₂ Q₂ :=
  ⟨fun h ↦ (h.of_orderEmbedding_left eP.symm.toOrderEmbedding).of_orderEmbedding_right
      eQ.symm.toOrderEmbedding,
   fun h ↦ (h.of_orderEmbedding_left eP.toOrderEmbedding).of_orderEmbedding_right
      eQ.toOrderEmbedding⟩

/-- Symmetry of `Order.IsPosetRamsey₂`. -/
theorem IsPosetRamsey₂.symm {N : ℕ} {P Q : Type*} [LE P] [LE Q] (h : IsPosetRamsey₂ N P Q) :
    IsPosetRamsey₂ N Q P := IsPosetRamsey₂On.symm h

/-- Symmetry equivalence for `Order.IsPosetRamsey₂`. -/
theorem isPosetRamsey₂_comm {N : ℕ} {P Q : Type*} [LE P] [LE Q] :
    IsPosetRamsey₂ N P Q ↔ IsPosetRamsey₂ N Q P := isPosetRamsey₂On_comm

/-- Invariance of `Order.IsPosetRamsey₂` under target order isomorphisms. -/
theorem isPosetRamsey₂_congr {N : ℕ} {P₁ P₂ Q₁ Q₂ : Type*} [LE P₁] [LE P₂] [LE Q₁] [LE Q₂]
    (eP : P₁ ≃o P₂) (eQ : Q₁ ≃o Q₂) : IsPosetRamsey₂ N P₁ Q₁ ↔ IsPosetRamsey₂ N P₂ Q₂ :=
  isPosetRamsey₂On_congr eP eQ

/-- Symmetry of `Order.posetRamsey₂`: `posetRamsey₂ P Q = posetRamsey₂ Q P`. -/
theorem posetRamsey₂_comm (P Q : Type*) [LE P] [LE Q] : posetRamsey₂ P Q = posetRamsey₂ Q P := by
  rw [posetRamsey₂_def, posetRamsey₂_def]; congr 1; ext N; exact isPosetRamsey₂_comm

/-- Order-isomorphism invariance of `Order.posetRamsey₂` in both target arguments. -/
theorem posetRamsey₂_congr {P₁ P₂ Q₁ Q₂ : Type*} [LE P₁] [LE P₂] [LE Q₁] [LE Q₂]
    (eP : P₁ ≃o P₂) (eQ : Q₁ ≃o Q₂) : posetRamsey₂ P₁ Q₁ = posetRamsey₂ P₂ Q₂ := by
  rw [posetRamsey₂_def, posetRamsey₂_def]; congr 1; ext N; exact isPosetRamsey₂_congr eP eQ

/-- Any `Finset α` with `Fintype.card α = N` matches `IsPosetRamsey₂ N P Q`. -/
theorem isPosetRamsey₂_iff_finset_card {α : Type*} [Fintype α] {N : ℕ} (h : Fintype.card α = N)
    {P Q : Type*} [LE P] [LE Q] : IsPosetRamsey₂On (Finset α) P Q ↔ IsPosetRamsey₂ N P Q :=
  (finsetOrderIsoOfEquiv (Fintype.equivFinOfCardEq h)).isPosetRamsey₂On_iff

/-- Upward monotonicity of `Order.IsPosetRamsey₂` in the Boolean lattice dimension `N`. -/
theorem IsPosetRamsey₂.mono {M N : ℕ} {P Q : Type*} [LE P] [LE Q] (hMN : M ≤ N)
    (h : IsPosetRamsey₂ M P Q) : IsPosetRamsey₂ N P Q :=
  h.of_orderEmbedding_host (finsetFinCastLE hMN)

end OffDiagonalFunctoriality

section MulticolorBridges

/-- Bridge between `IsPosetRamsey₂` and multicolor `IsPosetRamsey` over `Bool`. -/
theorem isPosetRamsey₂_iff_isPosetRamsey_bool {N : ℕ} {P Q : Type u} [instP : LE P] [instQ : LE Q] :
    IsPosetRamsey₂ N P Q ↔
      @IsPosetRamsey N Bool (fun b ↦ Bool.rec P Q b) (fun b ↦ Bool.rec instP instQ b) := by
  rw [isPosetRamsey₂_iff, @isPosetRamsey_iff N Bool (fun b ↦ Bool.rec P Q b)
    (fun b ↦ Bool.rec instP instQ b)]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ h.elim (fun hp ↦ ⟨false, hp⟩) (fun hq ↦ ⟨true, hq⟩),
    fun | ⟨false, hb⟩ => Or.inl hb | ⟨true, hb⟩ => Or.inr hb⟩

/-- Bridge equating `posetRamsey₂ P Q` with multicolor `posetRamsey` over `Bool`. -/
theorem posetRamsey₂_eq_posetRamsey_bool (P Q : Type u) [instP : LE P] [instQ : LE Q] :
    posetRamsey₂ P Q =
      @posetRamsey Bool (fun b ↦ Bool.rec P Q b) (fun b ↦ Bool.rec instP instQ b) := by
  rw [posetRamsey₂_def, @posetRamsey_def Bool (fun b ↦ Bool.rec P Q b)
    (fun b ↦ Bool.rec instP instQ b)]
  congr 1; ext N; exact isPosetRamsey₂_iff_isPosetRamsey_bool

private def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun | false => 0 | true => 1
  invFun | ⟨0, _⟩ => false | ⟨1, _⟩ => true
  left_inv b := by cases b <;> rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- The diagonal specialization `posetRamsey₂ P P` equals `posetRamseyDiag 2 P`. -/
theorem posetRamsey₂_self_eq_posetRamseyDiag_two (P : Type*) [LE P] :
    posetRamsey₂ P P = posetRamseyDiag 2 P := by
  rw [posetRamseyDiag_def, ← posetRamsey_comp_equiv (P := fun _ : Fin 2 ↦ P) boolEquivFinTwo,
    posetRamsey₂_def, posetRamsey_def]
  congr 1; ext N; change IsPosetRamsey₂ N P P ↔ IsPosetRamsey N (fun _ : Bool ↦ P)
  rw [isPosetRamsey₂_iff, isPosetRamsey_iff]
  exact forall_congr' fun _ ↦ Bool.exists_bool.symm

end MulticolorBridges

section FinitenessAndThresholds

private structure PosetULift.{w, u'} (α : Type u') : Type (max u' w) where of :: val : α

private instance instLEPosetULift.{w, u'} {α : Type u'} [LE α] : LE (PosetULift.{w, u'} α) :=
  ⟨fun x y ↦ x.val ≤ y.val⟩

private instance instPartialOrderPosetULift.{w, u'} {α : Type u'} [PartialOrder α] :
    PartialOrder (PosetULift.{w, u'} α) where
  le x y := x.val ≤ y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  le_antisymm := fun ⟨_⟩ ⟨_⟩ h₁ h₂ ↦ congrArg PosetULift.of (le_antisymm h₁ h₂)

private instance instFinitePosetULift.{w, u'} {α : Type u'} [Finite α] :
    Finite (PosetULift.{w, u'} α) :=
  Finite.of_equiv α ⟨PosetULift.of, PosetULift.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

private def posetULiftOrderIso.{w, u'} (α : Type u') [LE α] : α ≃o PosetULift.{w, u'} α :=
  { toFun := PosetULift.of, invFun := PosetULift.val,
    left_inv := fun _ ↦ rfl, right_inv := fun ⟨_⟩ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- Universe-polymorphic finiteness of `IsPosetRamsey₂` for finite partial orders `P` and `Q`. -/
theorem exists_isPosetRamsey₂ {P : Type u} {Q : Type v} [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] : ∃ N : ℕ, IsPosetRamsey₂ N P Q := by
  let P' : Type (max u v) := PosetULift.{v, u} P
  let Q' : Type (max u v) := PosetULift.{u, v} Q
  have eQ' : Q ≃o Q' := (posetULiftOrderIso.{u, v} Q).trans
    { toFun := fun x ↦ ⟨x.val⟩, invFun := fun x ↦ ⟨x.val⟩,
      left_inv := fun ⟨_⟩ ↦ rfl, right_inv := fun ⟨_⟩ ↦ rfl, map_rel_iff' := Iff.rfl }
  let fam : Bool → Type (max u v) := fun b ↦ Bool.rec P' Q' b
  let instPO : ∀ b : Bool, PartialOrder (fam b) := fun b ↦ Bool.rec inferInstance inferInstance b
  have instFin : ∀ b : Bool, Finite (fam b) := fun b ↦ Bool.rec inferInstance inferInstance b
  obtain ⟨N, hN⟩ := @exists_isPosetRamsey Bool inferInstance fam instPO instFin
  have hle_eq : (fun b : Bool ↦ (instPO b).toLE) =
      (fun b : Bool ↦ Bool.rec (inferInstance : LE P') (inferInstance : LE Q') b) := by
    funext b; cases b <;> rfl
  exact ⟨N, (isPosetRamsey₂_congr (posetULiftOrderIso.{v, u} P) eQ').mpr
    (isPosetRamsey₂_iff_isPosetRamsey_bool.mpr (hle_eq ▸ hN))⟩

/-- Attainment: `Finset (Fin (posetRamsey₂ P Q))` is off-diagonal poset-Ramsey for `(P, Q)`. -/
theorem isPosetRamsey₂_posetRamsey₂ {P Q : Type*} [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] : IsPosetRamsey₂ (posetRamsey₂ P Q) P Q :=
  Nat.sInf_mem (s := {N : ℕ | IsPosetRamsey₂ N P Q}) exists_isPosetRamsey₂

/-- Upper-bound threshold characterization of `Order.posetRamsey₂`. -/
theorem posetRamsey₂_le_iff {P Q : Type*} [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q]
    {N : ℕ} : posetRamsey₂ P Q ≤ N ↔ IsPosetRamsey₂ N P Q :=
  ⟨fun h ↦ isPosetRamsey₂_posetRamsey₂.mono h, fun h ↦ Nat.sInf_le h⟩

/-- Lower-bound threshold characterization of `Order.posetRamsey₂`. -/
theorem le_posetRamsey₂_iff {P Q : Type*} [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q]
    {N : ℕ} : N ≤ posetRamsey₂ P Q ↔ ∀ M < N, ¬ IsPosetRamsey₂ M P Q :=
  ⟨fun h _ hMN hRam ↦ (Nat.not_lt_of_ge h) (lt_of_le_of_lt (posetRamsey₂_le_iff.mpr hRam) hMN),
   fun h ↦ by_contra fun hlt ↦ h (posetRamsey₂ P Q) (Nat.lt_of_not_ge hlt)
     isPosetRamsey₂_posetRamsey₂⟩

/-- Any dimension `N` failing `IsPosetRamsey₂ N P Q` lies strictly below `posetRamsey₂ P Q`. -/
theorem lt_posetRamsey₂_of_not_isPosetRamsey₂ {P Q : Type*} [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] {N : ℕ} (h : ¬ IsPosetRamsey₂ N P Q) : N < posetRamsey₂ P Q :=
  lt_of_not_ge fun hle ↦ h (posetRamsey₂_le_iff.mp hle)

/-- Monotonicity of `Order.posetRamsey₂` under order embeddings of both target posets. -/
theorem posetRamsey₂_le_of_orderEmbedding {P₁ P₂ Q₁ Q₂ : Type*}
    [LE P₁] [PartialOrder P₂] [Finite P₂] [LE Q₁] [PartialOrder Q₂] [Finite Q₂]
    (fP : P₁ ↪o P₂) (fQ : Q₁ ↪o Q₂) : posetRamsey₂ P₁ Q₁ ≤ posetRamsey₂ P₂ Q₂ :=
  Nat.sInf_le ((isPosetRamsey₂_posetRamsey₂.of_orderEmbedding_left fP).of_orderEmbedding_right fQ)

/-- When the first target `P` is empty, `posetRamsey₂ P Q = 0`. -/
@[simp] theorem posetRamsey₂_of_isEmpty_left {P Q : Type*} [LE P] [LE Q] [IsEmpty P] :
    posetRamsey₂ P Q = 0 := by
  refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
  change IsPosetRamsey₂ 0 P Q; rw [isPosetRamsey₂_iff]
  exact fun _ ↦ Or.inl (hasMonoPosetCopy_iff.mpr
    ⟨⟨⟨isEmptyElim, fun x ↦ isEmptyElim x⟩, fun {x} ↦ isEmptyElim x⟩, fun x ↦ isEmptyElim x⟩)

/-- When the second target `Q` is empty, `posetRamsey₂ P Q = 0`. -/
@[simp] theorem posetRamsey₂_of_isEmpty_right {P Q : Type*} [LE P] [LE Q] [IsEmpty Q] :
    posetRamsey₂ P Q = 0 := by rw [posetRamsey₂_comm, posetRamsey₂_of_isEmpty_left]

/-- Universal Boolean-cube lower bound: for finite nonempty `P`, `n ≤ posetRamsey₂ P (B_n)`. -/
theorem le_posetRamsey₂_finset_fin {P : Type*} [PartialOrder P] [Finite P] [Nonempty P] (n : ℕ) :
    n ≤ posetRamsey₂ P (Finset (Fin n)) := by
  rw [le_posetRamsey₂_iff]; intro M hMn hRam
  rcases isPosetRamsey₂_iff.mp hRam (fun _ ↦ true) with hp | hq
  · obtain ⟨_, hf⟩ := hasMonoPosetCopy_iff.mp hp
    obtain ⟨x₀⟩ := ‹Nonempty P›; exact Bool.noConfusion (hf x₀)
  · obtain ⟨g, -⟩ := hasMonoPosetCopy_iff.mp hq
    have hcard := Fintype.card_le_of_injective g g.injective
    simp only [Fintype.card_finset, Fintype.card_fin] at hcard
    have hpow : 2 ^ M < 2 ^ n := Nat.pow_lt_pow_right (by decide) hMn; omega

end FinitenessAndThresholds
end Order

/-! ### 2. Glued Ordinal Sums, Amalgamated Order Embeddings, and Poset-Gluing Bounds -/
namespace OrdinalSum
section GluedOrderEmbedding
variable {L M : Type*} [PartialOrder L] [OrderTop L] [PartialOrder M] [OrderBot M]

/-- `OrdinalSum L M` is finite whenever both summands `L` and `M` are finite. -/
instance instFinite [Finite L] [Finite M] : Finite (OrdinalSum L M) := by
  classical
  have : Fintype L := Fintype.ofFinite L; have : Fintype M := Fintype.ofFinite M
  exact Finite.of_equiv _ (equivSum L M)

/-- Strict comparison of two lower-summand elements in `OrdinalSum L M`. -/
@[simp, grind =] lemma inl_lt_inl {a₁ a₂ : L} : (inl a₁ : OrdinalSum L M) < inl a₂ ↔ a₁ < a₂ :=
  inlOrderEmbedding.lt_iff_lt

/-- Strict comparison of two upper-summand elements in `OrdinalSum L M`. -/
@[simp, grind =] lemma inr_lt_inr {b₁ b₂ : M} : (inr b₁ : OrdinalSum L M) < inr b₂ ↔ b₁ < b₂ :=
  inrOrderEmbedding.lt_iff_lt

/-- Strict comparison `inl a < inr b` in `OrdinalSum L M` holds iff `a ≠ ⊤` or `b ≠ ⊥`. -/
@[simp, grind =] lemma inl_lt_inr_iff {a : L} {b : M} :
    (inl a : OrdinalSum L M) < inr b ↔ a ≠ ⊤ ∨ b ≠ ⊥ := by
  rw [lt_iff_le_and_ne, and_iff_right (inl_le_inr a b), ne_eq, inl_eq_inr_iff, not_and_or]

/-- No upper-summand element lies strictly below a lower-summand element in `OrdinalSum L M`. -/
@[simp] lemma not_inr_lt_inl (b : M) (a : L) : ¬ (inr b : OrdinalSum L M) < inl a := by
  rw [lt_iff_le_and_ne, inr_le_inl_iff, ne_eq, inr_eq_inl_iff]; rintro ⟨h, hne⟩; exact hne h

/-- Explicit five-case characterization of strict inequality `x < y` on `OrdinalSum L M`. -/
theorem lt_iff_cases {x y : OrdinalSum L M} :
    x < y ↔
      (∃ a₁ a₂ : L, a₁ ≠ ⊤ ∧ a₂ ≠ ⊤ ∧ x = inl a₁ ∧ y = inl a₂ ∧ a₁ < a₂) ∨
      (∃ b₁ b₂ : M, b₁ ≠ ⊥ ∧ b₂ ≠ ⊥ ∧ x = inr b₁ ∧ y = inr b₂ ∧ b₁ < b₂) ∨
      (∃ (a : L) (b : M), a ≠ ⊤ ∧ b ≠ ⊥ ∧ x = inl a ∧ y = inr b) ∨
      (∃ a : L, a ≠ ⊤ ∧ x = inl a ∧ y = inl ⊤) ∨
      (∃ b : M, b ≠ ⊥ ∧ x = inr ⊥ ∧ y = inr b) := by
  constructor
  · intro hxy
    rcases eq_inl_ne_top_or_eq_inr x with ⟨a₁, ha₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
      rcases eq_inl_ne_top_or_eq_inr y with ⟨a₂, ha₂, rfl⟩ | ⟨b₂, rfl⟩
    · exact Or.inl ⟨a₁, a₂, ha₁, ha₂, rfl, rfl, inl_lt_inl.mp hxy⟩
    · by_cases hb₂ : b₂ = ⊥
      · subst hb₂; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a₁, ha₁, rfl, inl_top_eq_inr_bot.symm⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨a₁, b₂, ha₁, hb₂, rfl, rfl⟩))
    · exact (not_inr_lt_inl b₁ a₂ hxy).elim
    · have hb₁₂ : b₁ < b₂ := inr_lt_inr.mp hxy
      have hb₂ : b₂ ≠ ⊥ := fun h ↦ not_lt_bot (h ▸ hb₁₂)
      by_cases hb₁ : b₁ = ⊥
      · subst hb₁; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b₂, hb₂, rfl, rfl⟩)))
      · exact Or.inr (Or.inl ⟨b₁, b₂, hb₁, hb₂, rfl, rfl, hb₁₂⟩)
  · rintro (⟨_, _, -, -, rfl, rfl, hlt⟩ | ⟨_, _, -, -, rfl, rfl, hlt⟩ |
      ⟨a, _, ha, -, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩ | ⟨b, hb, rfl, rfl⟩)
    · exact inl_lt_inl.mpr hlt
    · exact inr_lt_inr.mpr hlt
    · exact inl_lt_inr_iff.mpr (Or.inl ha)
    · exact inl_lt_inl.mpr (lt_of_le_of_ne le_top ha)
    · exact inr_lt_inr.mpr (lt_of_le_of_ne bot_le hb.symm)

/-- Universal amalgamation of `f₁ : L ↪o Q` and `f₂ : M ↪o Q` with `f₁ ⊤ = f₂ ⊥`. -/
def glueOrderEmbedding {Q : Type*} [PartialOrder Q] (f₁ : L ↪o Q) (f₂ : M ↪o Q)
    (h : f₁ ⊤ = f₂ ⊥) : OrdinalSum L M ↪o Q :=
  OrderEmbedding.ofMapLEIff
    (Quotient.lift (Sum.elim f₁ f₂) fun x y hxy ↦ by
      change glueSetoid L M x y at hxy
      rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;>
        simp only [glueSetoid_rel, glueRel_inl_inl, glueRel_inr_inr, glueRel_inl_inr,
          glueRel_inr_inl, Sum.elim_inl, Sum.elim_inr] at hxy ⊢
      · exact congrArg f₁ hxy
      · rcases hxy with ⟨rfl, rfl⟩; exact h
      · rcases hxy with ⟨rfl, rfl⟩; exact h.symm
      · exact congrArg f₂ hxy)
    fun x y ↦ by
      rcases eq_inl_or_eq_inr x with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
        rcases eq_inl_or_eq_inr y with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
      · exact f₁.map_rel_iff.trans inl_le_inl.symm
      · exact iff_of_true ((f₁.monotone le_top).trans (h.le.trans (f₂.monotone bot_le)))
          (inl_le_inr a₁ b₂)
      · rw [inr_le_inl_iff]
        refine ⟨fun hle ↦ ?_, fun ⟨hb, ha⟩ ↦ by subst hb; subst ha; exact h.symm.le⟩
        have hb : f₂ b₁ ≤ f₂ ⊥ := hle.trans ((f₁.monotone le_top).trans h.le)
        have ha : f₁ ⊤ ≤ f₁ a₂ := h.le.trans ((f₂.monotone bot_le).trans hle)
        exact ⟨le_bot_iff.mp (f₂.map_rel_iff.mp hb), top_le_iff.mp (f₁.map_rel_iff.mp ha)⟩
      · exact f₂.map_rel_iff.trans inr_le_inr.symm

lemma glueOrderEmbedding_def {Q : Type*} [PartialOrder Q] (f₁ : L ↪o Q) (f₂ : M ↪o Q)
    (h : f₁ ⊤ = f₂ ⊥) : (∀ a : L, glueOrderEmbedding f₁ f₂ h (inl a) = f₁ a) ∧
      ∀ b : M, glueOrderEmbedding f₁ f₂ h (inr b) = f₂ b := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma glueOrderEmbedding_inl {Q : Type*} [PartialOrder Q] (f₁ : L ↪o Q)
    (f₂ : M ↪o Q) (h : f₁ ⊤ = f₂ ⊥) (a : L) : glueOrderEmbedding f₁ f₂ h (inl a) = f₁ a := rfl

@[simp, grind =] lemma glueOrderEmbedding_inr {Q : Type*} [PartialOrder Q] (f₁ : L ↪o Q)
    (f₂ : M ↪o Q) (h : f₁ ⊤ = f₂ ⊥) (b : M) : glueOrderEmbedding f₁ f₂ h (inr b) = f₂ b := rfl

/-- Uniqueness of the amalgamated order embedding `OrdinalSum L M ↪o Q` extending `f₁` and `f₂`. -/
theorem glueOrderEmbedding_unique {Q : Type*} [PartialOrder Q] {f₁ : L ↪o Q} {f₂ : M ↪o Q}
    (h : f₁ ⊤ = f₂ ⊥) {g : OrdinalSum L M ↪o Q} (h₁ : ∀ a : L, g (inl a) = f₁ a)
    (h₂ : ∀ b : M, g (inr b) = f₂ b) : g = glueOrderEmbedding f₁ f₂ h := by
  ext z; rcases eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> simp [h₁, h₂]
end GluedOrderEmbedding
end OrdinalSum

namespace Order
section FiniteExtremalBounds

/-- A finite partial order `P` has a unique maximal element iff `Nonempty (OrderTop P)`. -/
theorem existsUnique_maximal_iff_nonempty_orderTop {P : Type*} [PartialOrder P] [Finite P] :
    (∃! z : P, Maximal (fun _ : P ↦ True) z) ↔ Nonempty (OrderTop P) := by
  constructor
  · rintro ⟨z₀, -, huniq⟩; refine ⟨{ top := z₀, le_top := fun x ↦ ?_ }⟩
    obtain ⟨m, hxm, hm⟩ := exists_maximal_ge_of_wellFoundedGT (fun _ : P ↦ True) x trivial
    exact huniq m hm ▸ hxm
  · rintro ⟨inst⟩; exact ⟨inst.top, ⟨trivial, fun y _ _ ↦ inst.le_top y⟩, fun z hz ↦
      le_antisymm (inst.le_top z) (hz.2 trivial (inst.le_top z))⟩

/-- A finite partial order `P` has a unique minimal element iff `Nonempty (OrderBot P)`. -/
theorem existsUnique_minimal_iff_nonempty_orderBot {P : Type*} [PartialOrder P] [Finite P] :
    (∃! z : P, Minimal (fun _ : P ↦ True) z) ↔ Nonempty (OrderBot P) := by
  constructor
  · rintro ⟨z₀, -, huniq⟩; refine ⟨{ bot := z₀, bot_le := fun x ↦ ?_ }⟩
    obtain ⟨m, hmx, hm⟩ := exists_minimal_le_of_wellFoundedLT (fun _ : P ↦ True) x trivial
    exact huniq m hm ▸ hmx
  · rintro ⟨inst⟩; exact ⟨inst.bot, ⟨trivial, fun y _ _ ↦ inst.bot_le y⟩, fun z hz ↦
      le_antisymm (hz.2 trivial (inst.bot_le z)) (inst.bot_le z)⟩

end FiniteExtremalBounds

section PosetGluingBounds

/-- Winter's off-diagonal poset-gluing inequality for finite `P₁` with `⊤` and `P₂` with `⊥`. -/
theorem posetRamsey₂_ordinalSum_le {P₁ P₂ : Type*} [PartialOrder P₁] [Finite P₁] [OrderTop P₁]
    [PartialOrder P₂] [Finite P₂] [OrderBot P₂] (n : ℕ) :
    posetRamsey₂ (OrdinalSum P₁ P₂) (Finset (Fin n)) ≤
      posetRamsey₂ P₁ (Finset (Fin (posetRamsey₂ P₂ (Finset (Fin n))))) := by
  classical
  set m := posetRamsey₂ P₂ (Finset (Fin n))
  set N := posetRamsey₂ P₁ (Finset (Fin m))
  rw [posetRamsey₂_le_iff, isPosetRamsey₂_iff]; intro χ
  by_cases hblue : HasMonoPosetCopy (OrdinalSum P₁ P₂) χ false
  · exact Or.inl hblue
  · right
    let hasBlueTop (A : Finset (Fin N)) : Prop :=
      ∃ f₁ : P₁ ↪o Finset (Fin N), (∀ x, χ (f₁ x) = false) ∧ f₁ ⊤ = A
    let ψ (A : Finset (Fin N)) : Bool := if χ A = false ∧ ¬ hasBlueTop A then false else true
    have hψ_no_blue : ¬ HasMonoPosetCopy P₁ ψ false := fun hcopy ↦ by
      obtain ⟨f₁, hf₁⟩ := hasMonoPosetCopy_iff.mp hcopy
      have hcond (x : P₁) : χ (f₁ x) = false ∧ ¬ hasBlueTop (f₁ x) := by
        have hx := hf₁ x; dsimp only [ψ] at hx; split_ifs at hx with h; exact h
      exact (hcond ⊤).2 ⟨f₁, fun x ↦ (hcond x).1, rfl⟩
    obtain ⟨g, hg⟩ := hasMonoPosetCopy_iff.mp
      ((isPosetRamsey₂_iff.mp (isPosetRamsey₂_posetRamsey₂ (P := P₁) (Q := Finset (Fin m))) ψ
        ).resolve_left hψ_no_blue)
    rcases isPosetRamsey₂_iff.mp (isPosetRamsey₂_posetRamsey₂ (P := P₂) (Q := Finset (Fin n)))
        (χ ∘ g) with hp₂ | hred
    · obtain ⟨f₂', hf₂'⟩ := hasMonoPosetCopy_iff.mp hp₂
      let f₂ : P₂ ↪o Finset (Fin N) := f₂'.trans g
      have hbot_ψ : ψ (f₂ ⊥) = true := hg (f₂' ⊥)
      have htop : hasBlueTop (f₂ ⊥) := by
        by_contra hnot; dsimp only [ψ] at hbot_ψ; split_ifs at hbot_ψ with h; exact h ⟨hf₂' ⊥, hnot⟩
      obtain ⟨f₁, hf₁_blue, hglue⟩ := htop
      refine (hblue (hasMonoPosetCopy_iff.mpr
        ⟨OrdinalSum.glueOrderEmbedding f₁ f₂ hglue, fun z ↦ ?_⟩)).elim
      rcases OrdinalSum.eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [OrdinalSum.glueOrderEmbedding_inl]; exact hf₁_blue a
      · rw [OrdinalSum.glueOrderEmbedding_inr]; exact hf₂' b
    · exact hred.of_orderEmbedding_right g

/-- Submultiplicative poset-gluing bound for `posetRamsey₂ (OrdinalSum P₁ P₂) (Finset (Fin n))`. -/
theorem posetRamsey₂_ordinalSum_le_mul {P₁ P₂ : Type*} [PartialOrder P₁] [Finite P₁] [OrderTop P₁]
    [PartialOrder P₂] [Finite P₂] [OrderBot P₂] {f₁ f₂ : ℕ → ℝ}
    (hf₁ : ∀ n ≥ 1, (posetRamsey₂ P₁ (Finset (Fin n)) : ℝ) ≤ f₁ n * n)
    (hf₂ : ∀ n ≥ 1, (posetRamsey₂ P₂ (Finset (Fin n)) : ℝ) ≤ f₂ n * n)
    (hanti : AntitoneOn f₁ (Set.Ici 1)) {n : ℕ} (hn : 1 ≤ n) :
    (posetRamsey₂ (OrdinalSum P₁ P₂) (Finset (Fin n)) : ℝ) ≤ f₁ n * f₂ n * n := by
  set m := posetRamsey₂ P₂ (Finset (Fin n))
  have hne₂ : Nonempty P₂ := ⟨⊥⟩
  have hnm : n ≤ m := le_posetRamsey₂_finset_fin n
  have hm1 : 1 ≤ m := hn.trans hnm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hf₁_nn : 0 ≤ f₁ n := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (hf₁ n hn)) hn_pos
  calc
    (posetRamsey₂ (OrdinalSum P₁ P₂) (Finset (Fin n)) : ℝ)
        ≤ (posetRamsey₂ P₁ (Finset (Fin m)) : ℝ) := Nat.cast_le.mpr (posetRamsey₂_ordinalSum_le n)
    _ ≤ f₁ m * m := hf₁ m hm1
    _ ≤ f₁ n * m := mul_le_mul_of_nonneg_right (hanti hn hm1 hnm) (Nat.cast_nonneg m)
    _ ≤ f₁ n * (f₂ n * n) := mul_le_mul_of_nonneg_left (hf₂ n hn) hf₁_nn
    _ = f₁ n * f₂ n * n := (mul_assoc (f₁ n) (f₂ n) (n : ℝ)).symm

end PosetGluingBounds

/-! ### 3. Prefix Chains, Red-Cube vs Blue-Chain Dichotomy, and Chain / Antichain Bounds -/

section PrefixChainDichotomy

/-- Product decomposition `Set.Iic (X ∪ Y) ≃o Set.Iic X × Set.Iic Y` for disjoint `X, Y`. -/
def finsetIicProdOrderIso {α : Type*} [DecidableEq α] {X Y : Finset α} (hXY : Disjoint X Y) :
    Set.Iic (X ∪ Y) ≃o Set.Iic X × Set.Iic Y where
  toFun Z := (⟨Z.val ∩ X, Set.mem_Iic.mpr Finset.inter_subset_right⟩,
    ⟨Z.val ∩ Y, Set.mem_Iic.mpr Finset.inter_subset_right⟩)
  invFun p := ⟨p.1.val ∪ p.2.val, Set.mem_Iic.mpr (Finset.union_subset
    ((Set.mem_Iic.mp p.1.property).trans Finset.subset_union_left)
    ((Set.mem_Iic.mp p.2.property).trans Finset.subset_union_right))⟩
  left_inv Z := by
    apply Subtype.ext; dsimp only
    rw [← Finset.inter_union_distrib_left]; exact Finset.inter_eq_left.mpr
        (Set.mem_Iic.mp Z.property)
  right_inv := fun ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ ↦ by
    have hA' : A ⊆ X := Set.mem_Iic.mp hA; have hB' : B ⊆ Y := Set.mem_Iic.mp hB
    have hBX : B ∩ X = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hXY.symm.mono_left hB')
    have hAY : A ∩ Y = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hXY.mono_left hA')
    ext1 <;> apply Subtype.ext <;> dsimp only
    · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA', hBX, Finset.union_empty]
    · rw [Finset.union_inter_distrib_right, hAY, Finset.inter_eq_left.mpr hB', Finset.empty_union]
  map_rel_iff' {Z₁ Z₂} := by
    change (Z₁.val ∩ X ⊆ Z₂.val ∩ X ∧ Z₁.val ∩ Y ⊆ Z₂.val ∩ Y) ↔ Z₁.val ⊆ Z₂.val
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ ⟨Finset.inter_subset_inter_right h,
      Finset.inter_subset_inter_right h⟩⟩
    have hZ (Z : Set.Iic (X ∪ Y)) : (Z.val ∩ X) ∪ (Z.val ∩ Y) = Z.val := by
      rw [← Finset.inter_union_distrib_left]; exact Finset.inter_eq_left.mpr
          (Set.mem_Iic.mp Z.property)
    rw [← hZ Z₁, ← hZ Z₂]; exact Finset.union_subset_union h₁ h₂

lemma finsetIicProdOrderIso_def {α : Type*} [DecidableEq α] {X Y : Finset α} (hXY : Disjoint X Y)
    (Z : Set.Iic (X ∪ Y)) : finsetIicProdOrderIso hXY Z =
      (⟨Z.val ∩ X, Set.mem_Iic.mpr Finset.inter_subset_right⟩,
       ⟨Z.val ∩ Y, Set.mem_Iic.mpr Finset.inter_subset_right⟩) := rfl

@[simp, grind =] lemma finsetIicProdOrderIso_apply {α : Type*} [DecidableEq α] {X Y : Finset α}
    (hXY : Disjoint X Y) (Z : Set.Iic (X ∪ Y)) : finsetIicProdOrderIso hXY Z =
      (⟨Z.val ∩ X, Set.mem_Iic.mpr Finset.inter_subset_right⟩,
       ⟨Z.val ∩ Y, Set.mem_Iic.mpr Finset.inter_subset_right⟩) := rfl

@[simp, grind =] lemma finsetIicProdOrderIso_symm_apply {α : Type*} [DecidableEq α]
    {X Y : Finset α} (hXY : Disjoint X Y) (p : Set.Iic X × Set.Iic Y) :
    (finsetIicProdOrderIso hXY).symm p =
      ⟨p.1.val ∪ p.2.val, Set.mem_Iic.mpr (Finset.union_subset
        ((Set.mem_Iic.mp p.1.property).trans Finset.subset_union_left)
        ((Set.mem_Iic.mp p.2.property).trans Finset.subset_union_right))⟩ := rfl

/-- The `i`-th prefix subset `{(π j).1 | j < i} ⊆ Y` of `π : Fin k ≃ {y : α // y ∈ Y}`. -/
def prefixFinset {α : Type*} [DecidableEq α] {Y : Finset α} {k : ℕ}
    (π : Fin k ≃ {y : α // y ∈ Y}) (i : Fin (k + 1)) : Finset α :=
  (Finset.univ.filter (fun j : Fin k ↦ j.val < i.val)).image (fun j ↦ (π j).val)

lemma prefixFinset_def {α : Type*} [DecidableEq α] {Y : Finset α} {k : ℕ}
    (π : Fin k ≃ {y : α // y ∈ Y}) (i : Fin (k + 1)) :
    prefixFinset π i =
      (Finset.univ.filter (fun j : Fin k ↦ j.val < i.val)).image (fun j ↦ (π j).val) := rfl

@[simp, grind =] lemma prefixFinset_zero {α : Type*} [DecidableEq α] {Y : Finset α} {k : ℕ}
    (π : Fin k ≃ {y : α // y ∈ Y}) : prefixFinset π 0 = ∅ := by simp [prefixFinset_def]

@[simp, grind =] lemma prefixFinset_last {α : Type*} [DecidableEq α] {Y : Finset α} {k : ℕ}
    (π : Fin k ≃ {y : α // y ∈ Y}) : prefixFinset π (Fin.last k) = Y := by
  ext y; simp only [prefixFinset_def, Fin.val_last, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, _, hj⟩ ↦ hj ▸ (π j).property, fun hy ↦ ?_⟩
  obtain ⟨j, hj⟩ := π.surjective ⟨y, hy⟩; exact ⟨j, j.isLt, congrArg Subtype.val hj⟩

/-- Every prefix subset `prefixFinset π i` is contained in `Y`. -/
theorem prefixFinset_subset {α : Type*} [DecidableEq α] {Y : Finset α} {k : ℕ}
    (π : Fin k ≃ {y : α // y ∈ Y}) (i : Fin (k + 1)) : prefixFinset π i ⊆ Y := fun _ hy ↦ by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy; exact (π j).property

@[simp, grind =] theorem card_prefixFinset {α : Type*} [DecidableEq α] {Y : Finset α} {k : ℕ}
    (π : Fin k ≃ {y : α // y ∈ Y}) (i : Fin (k + 1)) : (prefixFinset π i).card = i.val := by
  have hinj : Function.Injective (fun j : Fin k ↦ (π j).val) :=
    fun _ _ h ↦ π.injective (Subtype.ext h)
  rw [prefixFinset_def, Finset.card_image_of_injective _ hinj]
  have hmap : Finset.univ.filter (fun j : Fin k ↦ j.val < i.val) =
      (Finset.univ : Finset (Fin i.val)).map (Fin.castLEEmb (Nat.le_of_lt_succ i.isLt)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
  rw [hmap, Finset.card_map, Finset.card_fin]

/-- The prefix map `i ↦ prefixFinset π i` is strictly monotone on `Fin (k + 1)`. -/
theorem prefixFinset_strictMono {α : Type*} [DecidableEq α] {Y : Finset α} {k : ℕ}
    (π : Fin k ≃ {y : α // y ∈ Y}) : StrictMono (prefixFinset π) := fun i₁ i₂ hlt ↦ by
  have hsub : prefixFinset π i₁ ⊆ prefixFinset π i₂ := fun y hy ↦ by
    simp only [prefixFinset_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy ⊢
    obtain ⟨j, hj, rfl⟩ := hy; exact ⟨j, lt_trans hj hlt, rfl⟩
  refine ssubset_of_subset_of_ne hsub fun heq ↦ (ne_of_lt hlt) (Fin.ext ?_)
  simpa only [card_prefixFinset] using congrArg Finset.card heq

/-- Consecutive prefix subsets differ by the singleton `{(π j).1}`. -/
theorem prefixFinset_succ_sdiff {α : Type*} [DecidableEq α] {Y : Finset α} {k : ℕ}
    (π : Fin k ≃ {y : α // y ∈ Y}) (j : Fin k) :
    prefixFinset π j.succ \ prefixFinset π j.castSucc = {(π j).val} := by
  have hinj : Function.Injective (fun m : Fin k ↦ (π m).val) :=
    fun _ _ h ↦ π.injective (Subtype.ext h)
  ext y; simp only [prefixFinset_def, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc, Finset.mem_singleton]
  refine ⟨fun ⟨⟨m, hm, hm_eq⟩, hnot⟩ ↦ ?_, fun hy ↦ hy ▸ ⟨⟨j, Nat.lt_succ_self j.val, rfl⟩,
    fun ⟨m, hm, hmy⟩ ↦ (Nat.ne_of_lt hm) (congrArg Fin.val (hinj hmy))⟩⟩
  subst hm_eq; congr 2; apply Fin.ext; by_contra hne
  exact hnot ⟨m, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hm) hne, rfl⟩

/-- Distinct linear orderings `π₁, π₂ : Fin k ≃ {y : α // y ∈ Y}` yield distinct prefix chains. -/
theorem prefixFinset_injective {α : Type*} [DecidableEq α] {Y : Finset α} {k : ℕ}
    {π₁ π₂ : Fin k ≃ {y : α // y ∈ Y}}
    (h : ∀ i : Fin (k + 1), prefixFinset π₁ i = prefixFinset π₂ i) : π₁ = π₂ := by
  ext j : 1; apply Subtype.ext; apply Finset.singleton_injective
  rw [← prefixFinset_succ_sdiff π₁ j, ← prefixFinset_succ_sdiff π₂ j, h j.succ, h j.castSucc]

private noncomputable def finsetFinOrderIsoIic {α : Type*} [DecidableEq α] {X : Finset α} {n : ℕ}
    (hX : X.card = n) : Finset (Fin n) ≃o Set.Iic X :=
  let iicIsoIcc : Set.Iic X ≃o Set.Icc (∅ : Finset α) X :=
    { toFun := fun Z ↦ ⟨Z.val, Finset.empty_subset _, Set.mem_Iic.mp Z.property⟩
      invFun := fun Z ↦ ⟨Z.val, Set.mem_Iic.mpr Z.property.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  (finsetOrderIsoOfEquiv (Fin.castOrderIso (by simp [hX])).toEquiv).trans
    (iicIsoIcc.trans (booleanIccOrderIsoFin (Finset.empty_subset X))).symm

/-- Grósz–Methuku–Tompkins / Axenovich–Winter red-cube versus blue-prefix-chain dichotomy. -/
theorem exists_red_finset_or_blue_prefixChain {α : Type*} [DecidableEq α]
    {X Y : Finset α} {n k : ℕ} (hXY : Disjoint X Y) (hX : X.card = n)
    (π : Fin k ≃ {y : α // y ∈ Y}) (χ : Set.Iic (X ∪ Y) → Bool) :
    HasMonoPosetCopy (Finset (Fin n)) χ true ∨
      ∃ Xs : Fin (k + 1) → Set.Iic X, Monotone Xs ∧ ∀ i : Fin (k + 1),
        χ ((finsetIicProdOrderIso hXY).symm
          (Xs i, ⟨prefixFinset π i, Set.mem_Iic.mpr (prefixFinset_subset π i)⟩)) = false := by
  classical
  let col (A : Set.Iic X) (i : Fin (k + 1)) : Bool := χ ((finsetIicProdOrderIso hXY).symm
    (A, ⟨prefixFinset π i, Set.mem_Iic.mpr (prefixFinset_subset π i)⟩))
  by_cases hchain : ∃ Xs : Fin (k + 1) → Set.Iic X, Monotone Xs ∧ ∀ i, col (Xs i) i = false
  · exact Or.inr hchain
  · left
    let reach (m : ℕ) (A : Set.Iic X) : Prop :=
      ∃ hm : m ≤ k + 1, ∃ Xs : Fin m → Set.Iic X, Monotone Xs ∧ (∀ j, Xs j ≤ A) ∧
        ∀ j : Fin m, col (Xs j) ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = false
    have hreach_zero (A : Set.Iic X) : reach 0 A :=
      ⟨Nat.zero_le _, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    have hreach_not_succ (A : Set.Iic X) : ¬ reach (k + 1) A := fun hA ↦ by
      obtain ⟨_, Xs, hmono, _, hcol⟩ := hA; exact hchain ⟨Xs, hmono, fun i ↦ hcol i⟩
    let S (A : Set.Iic X) : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ reach i.val A
    have hS_ne (A : Set.Iic X) : (S A).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hreach_zero A⟩⟩
    let rk (A : Set.Iic X) : Fin (k + 1) := (S A).max' (hS_ne A)
    have hrk_reach (A : Set.Iic X) : reach (rk A).val A :=
      (Finset.mem_filter.mp ((S A).max'_mem (hS_ne A))).2
    have hrk_mono : Monotone rk := fun A₁ A₂ hA ↦ Finset.le_max' (S A₂) (rk A₁)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        obtain ⟨hm, Xs, hmono, hle, hcol⟩ := hrk_reach A₁
        exact ⟨hm, Xs, hmono, fun j ↦ (hle j).trans hA, hcol⟩⟩)
    have hrk_red (A : Set.Iic X) : col A (rk A) = true := by
      rcases hcolA : col A (rk A) with _ | _
      · obtain ⟨_, Xs, hmono, hle, hcol⟩ := hrk_reach A
        let Xs' (j : Fin ((rk A).val + 1)) : Set.Iic X :=
          if hj : j.val < (rk A).val then Xs ⟨j.val, hj⟩ else A
        have hm' : (rk A).val + 1 ≤ k + 1 := Nat.succ_le_of_lt (rk A).isLt
        have hreach_next : reach ((rk A).val + 1) A := ⟨hm', Xs',
          (fun j₁ j₂ hj₁₂ ↦ by
            dsimp only [Xs']; split_ifs with h₁ h₂ h₂
            · exact hmono hj₁₂
            · exact hle ⟨j₁.val, h₁⟩
            · exact absurd (Nat.lt_of_le_of_lt hj₁₂ h₂) h₁
            · exact le_rfl),
          (fun j ↦ by
            dsimp only [Xs']; split_ifs with hj
            · exact hle ⟨j.val, hj⟩
            · exact le_rfl),
          (fun j ↦ by
            dsimp only [Xs']; split_ifs with hj
            · exact hcol ⟨j.val, hj⟩
            · have heq : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hm'⟩ : Fin (k + 1)) = rk A := by
                apply Fin.ext; simp only; have := j.isLt; omega
              rw [heq]; exact hcolA)⟩
        by_cases hlt : (rk A).val + 1 < k + 1
        · have hle_rk := Finset.le_max' (S A) ⟨(rk A).val + 1, hlt⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_next⟩)
          have hval : (rk A).val + 1 ≤ (rk A).val := Fin.le_def.mp hle_rk; omega
        · have hk_eq : (rk A).val + 1 = k + 1 := by omega
          exact (hreach_not_succ A (hk_eq ▸ hreach_next)).elim
      · rfl
    let embProd : Set.Iic X ↪o Set.Iic X × Set.Iic Y := OrderEmbedding.ofMapLEIff
      (fun A ↦ (A, ⟨prefixFinset π (rk A), Set.mem_Iic.mpr (prefixFinset_subset π (rk A))⟩))
      fun A₁ A₂ ↦ by
        rw [Prod.mk_le_mk]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (prefixFinset_strictMono π).monotone (hrk_mono h)⟩⟩
    exact hasMonoPosetCopy_iff.mpr
      ⟨(((finsetFinOrderIsoIic hX).toOrderEmbedding.trans embProd).trans
        (finsetIicProdOrderIso hXY).symm.toOrderEmbedding),
       fun S ↦ hrk_red (finsetFinOrderIsoIic hX S)⟩

/-- Unpacked `Finset α`-level corollary of `Order.exists_red_finset_or_blue_prefixChain`. -/
theorem exists_red_finset_or_blue_prefixChain_finset {α : Type*} [DecidableEq α]
    {X Y : Finset α} {n k : ℕ} (hXY : Disjoint X Y) (hX : X.card = n)
    (π : Fin k ≃ {y : α // y ∈ Y}) (χ : Finset α → Bool) :
    HasMonoPosetCopy (Finset (Fin n)) χ true ∨
      ∃ Xs : Fin (k + 1) → Finset α, Monotone Xs ∧ (∀ i : Fin (k + 1), Xs i ⊆ X) ∧
        ∀ i : Fin (k + 1), χ (Xs i ∪ prefixFinset π i) = false := by
  let subEmb : Set.Iic (X ∪ Y) ↪o Finset α := OrderEmbedding.subtype _
  rcases exists_red_finset_or_blue_prefixChain hXY hX π (χ ∘ subEmb) with hred | ⟨Xs, hmono, hcol⟩
  · exact Or.inl (hred.of_orderEmbedding_right subEmb)
  · exact Or.inr ⟨fun i ↦ (Xs i).val, fun _ _ h ↦ hmono h,
      fun i ↦ Set.mem_Iic.mp (Xs i).property, fun i ↦ hcol i⟩

end PrefixChainDichotomy

section ChainAndAntichainBounds

private lemma card_add_le_of_orderEmbedding_fin {k M : ℕ} (f : Fin (k + 1) ↪o Finset (Fin M))
    (i : Fin (k + 1)) : (f 0).card + i.val ≤ (f i).card := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => simp
  | succ r ih =>
    have hr : r < k + 1 := Nat.lt_of_succ_lt hm
    have hprev : (f 0).card + r ≤ (f ⟨r, hr⟩).card := ih hr
    have hlt : f ⟨r, hr⟩ < f ⟨r + 1, hm⟩ := f.lt_iff_lt.mpr (Nat.lt_succ_self r)
    have hcard := Finset.card_lt_card hlt
    change (f 0).card + (r + 1) ≤ (f ⟨r + 1, hm⟩).card; omega

private def standardChainEmbedding (n : ℕ) : Fin (n + 1) ↪o Finset (Fin n) :=
  OrderEmbedding.ofMapLEIff
    (fun i : Fin (n + 1) ↦ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val)) fun _ _ ↦ by
      have hstrict : StrictMono (fun i : Fin (n + 1) ↦
          Finset.univ.filter (fun j : Fin n ↦ j.val < i.val)) := fun a b hlt ↦ by
        have hsub : Finset.univ.filter (fun j : Fin n ↦ j.val < a.val) ⊆
            Finset.univ.filter (fun j : Fin n ↦ j.val < b.val) := fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact lt_trans hj hlt
        refine ssubset_of_subset_of_ne hsub fun heq ↦ ?_
        dsimp only at heq
        have ha : (⟨a.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ b.isLt)⟩ : Fin n) ∈
            Finset.univ.filter (fun j : Fin n ↦ j.val < b.val) := by simp [Fin.lt_def.mp hlt]
        rw [← heq] at ha; simp at ha
      exact hstrict.le_iff_le

private lemma standardChainEmbedding_zero (n : ℕ) : standardChainEmbedding n 0 = ∅ := by
  ext j; change j ∈ Finset.univ.filter _ ↔ _; simp

private lemma standardChainEmbedding_last (n : ℕ) :
    standardChainEmbedding n (Fin.last n) = Finset.univ := by
  ext j; change j ∈ Finset.univ.filter _ ↔ _; simp

private lemma card_bot_add_le_card_top_of_finset_embedding {n M : ℕ}
    (g : Finset (Fin n) ↪o Finset (Fin M)) : (g ∅).card + n ≤ (g Finset.univ).card := by
  have h := card_add_le_of_orderEmbedding_fin ((standardChainEmbedding n).trans g) (Fin.last n)
  simpa [standardChainEmbedding_zero, standardChainEmbedding_last] using h

private lemma finDisjointCastAddNatAdd (n m : ℕ) :
    Disjoint (Finset.univ.map (Fin.castAddEmb m) : Finset (Fin (n + m)))
      (Finset.univ.map (Fin.natAddEmb n)) := by
  rw [Finset.disjoint_left]; intro z hzX hzY
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hzX; obtain ⟨j, -, heq⟩ := Finset.mem_map.mp hzY
  have hv := congrArg Fin.val heq
  simp only [Fin.natAddEmb_apply, Fin.castAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hv
  have := i.isLt; omega

/-- Exact off-diagonal poset Ramsey number `posetRamsey₂ (Fin (k + 1)) (Finset (Fin n)) = n + k`. -/
theorem posetRamsey₂_fin_succ_finset_fin (k n : ℕ) :
    posetRamsey₂ (Fin (k + 1)) (Finset (Fin n)) = n + k := by
  apply le_antisymm
  · rw [posetRamsey₂_le_iff, isPosetRamsey₂_iff]; intro χ
    let X : Finset (Fin (n + k)) := Finset.univ.map (Fin.castAddEmb k)
    let Y : Finset (Fin (n + k)) := Finset.univ.map (Fin.natAddEmb n)
    have hXY : Disjoint X Y := finDisjointCastAddNatAdd n k
    let π : Fin k ≃ {y : Fin (n + k) // y ∈ Y} :=
      { toFun := fun j ↦ ⟨Fin.natAdd n j, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
        invFun := fun y ↦ ⟨y.val.val - n, by
          obtain ⟨j, -, hj⟩ := Finset.mem_map.mp y.property
          have hv := congrArg Fin.val hj; simp only [Fin.natAddEmb_apply, Fin.val_natAdd] at hv
          omega⟩
        left_inv := fun j ↦ by apply Fin.ext; simp
        right_inv := fun y ↦ by
          apply Subtype.ext; apply Fin.ext; obtain ⟨j, -, hj⟩ := Finset.mem_map.mp y.property
          have hv := congrArg Fin.val hj
          simp only [Fin.natAddEmb_apply, Fin.val_natAdd] at hv ⊢; omega }
    rcases exists_red_finset_or_blue_prefixChain_finset hXY (by simp [X] : X.card = n) π χ with
      hred | ⟨Xs, hmono, hsub, hcol⟩
    · exact Or.inr hred
    · left
      have hstrict : StrictMono (fun i : Fin (k + 1) ↦ Xs i ∪ prefixFinset π i) :=
        fun i₁ i₂ hlt ↦ by
        refine ssubset_of_subset_of_ne
          (Finset.union_subset_union (hmono hlt.le) ((prefixFinset_strictMono π) hlt).le)
          fun heq ↦ ?_
        dsimp only at heq
        have hinter (i : Fin (k + 1)) : (Xs i ∪ prefixFinset π i) ∩ Y = prefixFinset π i := by
          rw [Finset.union_inter_distrib_right,
            Finset.disjoint_iff_inter_eq_empty.mp (hXY.mono_left (hsub i)),
            Finset.inter_eq_left.mpr (prefixFinset_subset π i), Finset.empty_union]
        exact ((prefixFinset_strictMono π) hlt).ne (by rw [← hinter i₁, ← hinter i₂, heq])
      exact hasMonoPosetCopy_iff.mpr
        ⟨OrderEmbedding.ofMapLEIff _ fun _ _ ↦ hstrict.le_iff_le, hcol⟩
  · rw [le_posetRamsey₂_iff]; intro M hM hRam
    rcases isPosetRamsey₂_iff.mp hRam (fun S ↦ decide (k ≤ S.card)) with hblue | hred
    · obtain ⟨f, hf⟩ := hasMonoPosetCopy_iff.mp hblue
      have hcard := card_add_le_of_orderEmbedding_fin f (Fin.last k)
      exact decide_eq_false_iff_not.mp (hf (Fin.last k))
        (by simpa using le_trans (Nat.le_add_left k _) hcard)
    · obtain ⟨g, hg⟩ := hasMonoPosetCopy_iff.mp hred
      have hbot : k ≤ (g ∅).card := of_decide_eq_true (hg ∅)
      have hchain := card_bot_add_le_card_top_of_finset_embedding g
      have htop : (g Finset.univ).card ≤ M := by simpa using Finset.card_le_univ (g Finset.univ)
      omega

/-- Exact off-diagonal poset Ramsey number `posetRamsey₂ (Fin ℓ) (Finset (Fin n)) = n + ℓ - 1`
for `1 ≤ ℓ`. -/
theorem posetRamsey₂_fin_finset_fin {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    posetRamsey₂ (Fin ℓ) (Finset (Fin n)) = n + ℓ - 1 := by
  rw [posetRamsey₂_congr (Fin.castOrderIso (Nat.sub_add_cancel hℓ).symm) (OrderIso.refl _),
    posetRamsey₂_fin_succ_finset_fin]; omega

/-- Exact evaluation `posetRamsey₂ (Finset (Fin 1)) (Finset (Fin n)) = n + 1` via `B₁ ≃o Fin 2`. -/
theorem posetRamsey₂_finset_fin_one_finset_fin (n : ℕ) :
    posetRamsey₂ (Finset (Fin 1)) (Finset (Fin n)) = n + 1 := by
  let e : Finset (Fin 1) ≃o Fin 2 :=
    { toFun := fun S ↦ ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩
      invFun := fun | ⟨0, _⟩ => ∅ | ⟨1, _⟩ => Finset.univ
      left_inv := fun S ↦ by
        have hle : S.card ≤ 1 := by simpa using Finset.card_le_univ S
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · have hS : S = ∅ := Finset.card_eq_zero.mp h0; subst hS; rfl
        · have hS : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h1); subst hS; rfl
      right_inv := fun | ⟨0, _⟩ => by apply Fin.ext; simp | ⟨1, _⟩ => by apply Fin.ext; simp
      map_rel_iff' := fun {S₁ S₂} ↦ by
        change S₁.card ≤ S₂.card ↔ S₁ ⊆ S₂
        refine ⟨fun hle x hx ↦ ?_, Finset.card_le_card⟩
        obtain rfl : x = 0 := Subsingleton.elim x 0
        obtain ⟨y, hy⟩ := Finset.one_le_card.mp ((Finset.one_le_card.mpr ⟨0, hx⟩).trans hle)
        exact Subsingleton.elim y 0 ▸ hy }
  rw [posetRamsey₂_congr e (OrderIso.refl _), posetRamsey₂_fin_succ_finset_fin]

private def finsetProdOrderEmbedding (n m : ℕ) :
    Finset (Fin n) × Finset (Fin m) ↪o Finset (Fin (n + m)) :=
  OrderEmbedding.ofMapLEIff
    (fun p ↦ p.1.map (Fin.castAddEmb m) ∪ p.2.map (Fin.natAddEmb n))
    fun ⟨S₁, T₁⟩ ⟨S₂, T₂⟩ ↦ by
      rw [Prod.mk_le_mk]
      change S₁.map (Fin.castAddEmb m) ∪ T₁.map (Fin.natAddEmb n) ⊆
          S₂.map (Fin.castAddEmb m) ∪ T₂.map (Fin.natAddEmb n) ↔ S₁ ⊆ S₂ ∧ T₁ ⊆ T₂
      refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦
        Finset.union_subset_union (Finset.map_subset_map.mpr h₁) (Finset.map_subset_map.mpr h₂)⟩
      · rcases Finset.mem_union.mp (h (Finset.mem_union_left _
            (Finset.mem_map.mpr ⟨i, hi, rfl⟩))) with h₁ | h₂
        · obtain ⟨i', hi', heq⟩ := Finset.mem_map.mp h₁
          exact (Fin.castAddEmb m).injective heq ▸ hi'
        · obtain ⟨j', -, heq⟩ := Finset.mem_map.mp h₂
          have hv := congrArg Fin.val heq
          simp only [Fin.natAddEmb_apply, Fin.castAddEmb_apply, Fin.val_natAdd,
            Fin.val_castAdd] at hv; have := i.isLt; omega
      · rcases Finset.mem_union.mp (h (Finset.mem_union_right _
            (Finset.mem_map.mpr ⟨j, hj, rfl⟩))) with h₁ | h₂
        · obtain ⟨i', -, heq⟩ := Finset.mem_map.mp h₁
          have hv := congrArg Fin.val heq
          simp only [Fin.natAddEmb_apply, Fin.castAddEmb_apply, Fin.val_natAdd,
            Fin.val_castAdd] at hv; have := i'.isLt; omega
        · obtain ⟨j', hj', heq⟩ := Finset.mem_map.mp h₂
          exact (Fin.natAddEmb n).injective heq ▸ hj'

/-- Fiberwise antichain-versus-cube bound when `Finset (Fin m)` contains a `t`-antichain. -/
theorem posetRamsey₂_antichainPoset_le_add_of_antichain {t m n : ℕ}
    (h : ∃ A : Finset (Finset (Fin m)),
      A.card = t ∧ IsAntichain (· ≤ ·) (A : Set (Finset (Fin m)))) :
    posetRamsey₂ (AntichainPoset (Fin t)) (Finset (Fin n)) ≤ n + m := by
  classical
  obtain ⟨A, hcard, hanti⟩ := h
  rw [posetRamsey₂_le_iff, isPosetRamsey₂_iff]; intro χ
  let Φ := finsetProdOrderEmbedding n m
  by_cases hred : ∃ T ∈ A, ∀ S : Finset (Fin n), χ (Φ (S, T)) = true
  · obtain ⟨T, -, hT⟩ := hred
    refine Or.inr (hasMonoPosetCopy_iff.mpr ⟨(OrderEmbedding.ofMapLEIff (fun S ↦ (S, T))
      fun _ _ ↦ by rw [Prod.mk_le_mk]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_rfl⟩⟩).trans Φ, hT⟩)
  · left; push Not at hred
    let e : Fin t ≃ A := (A.equivFinOfCardEq hcard).symm
    choose S hS using fun i : Fin t ↦
      (hred (e i).val (e i).property).imp fun _ h ↦ Bool.eq_false_iff.mpr h
    refine hasMonoPosetCopy_iff.mpr ⟨(OrderEmbedding.ofMapLEIff
      (fun x : AntichainPoset (Fin t) ↦
        (S (AntichainPoset.equiv (Fin t) x), (e (AntichainPoset.equiv (Fin t) x)).val))
      fun x y ↦ by
        rw [Prod.mk_le_mk, AntichainPoset.le_iff]
        exact ⟨fun hle ↦ (AntichainPoset.equiv (Fin t)).injective
          (e.injective (Subtype.ext (hanti.eq (e _).property (e _).property hle.2))),
          fun heq ↦ heq ▸ ⟨le_rfl, le_rfl⟩⟩).trans Φ,
      fun x ↦ hS (AntichainPoset.equiv (Fin t) x)⟩

/-- Middle-layer antichain bound: if `t ≤ m.choose (m / 2)`, then
`posetRamsey₂ (AntichainPoset (Fin t)) (Finset (Fin n)) ≤ n + m`. -/
theorem posetRamsey₂_antichainPoset_le_add_of_le_choose_half {t m n : ℕ}
    (ht : t ≤ m.choose (m / 2)) :
    posetRamsey₂ (AntichainPoset (Fin t)) (Finset (Fin n)) ≤ n + m := by
  let L : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard (m / 2)
  have hL_anti : IsAntichain (· ≤ ·) (L : Set (Finset (Fin m))) := fun U hU V hV hne hle ↦ by
    have hcU : U.card = m / 2 := (Finset.mem_powersetCard.mp hU).2
    have hcV : V.card = m / 2 := (Finset.mem_powersetCard.mp hV).2
    exact hne (Finset.eq_of_subset_of_card_le hle (by omega))
  obtain ⟨A, hAL, hA_card⟩ := Finset.exists_subset_card_eq (s := L) (by simpa [L] using ht)
  exact posetRamsey₂_antichainPoset_le_add_of_antichain
    ⟨A, hA_card, hL_anti.subset (Finset.coe_subset.mpr hAL)⟩

/-- Complementary-pair antichain bound: if `t ≤ 2 ^ m`, then
`posetRamsey₂ (AntichainPoset (Fin t)) (Finset (Fin n)) ≤ n + 2 * m`. -/
theorem posetRamsey₂_antichainPoset_le_add_two_mul_of_le_two_pow {t m n : ℕ} (ht : t ≤ 2 ^ m) :
    posetRamsey₂ (AntichainPoset (Fin t)) (Finset (Fin n)) ≤ n + 2 * m := by
  let g (S : Finset (Fin m)) : Finset (Fin (m + m)) :=
    S.map (Fin.castAddEmb m) ∪ Sᶜ.map (Fin.natAddEmb m)
  have hg_disj (S : Finset (Fin m)) : Disjoint (S.map (Fin.castAddEmb m))
      (Sᶜ.map (Fin.natAddEmb m)) :=
    (finDisjointCastAddNatAdd m m).mono (Finset.map_subset_map.mpr (Finset.subset_univ _))
      (Finset.map_subset_map.mpr (Finset.subset_univ _))
  have hg_card (S : Finset (Fin m)) : (g S).card = m := by
    rw [Finset.card_union_of_disjoint (hg_disj S), Finset.card_map, Finset.card_map,
      Finset.card_add_card_compl, Fintype.card_fin]
  have hg_inj : Function.Injective g := fun S₁ S₂ heq ↦ by
    ext i
    have hmem (S : Finset (Fin m)) : Fin.castAdd m i ∈ g S ↔ i ∈ S := by
      simp only [g, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      refine ⟨fun h ↦ h.elim (fun ⟨j, hj, hij⟩ ↦ (Fin.castAddEmb m).injective hij ▸ hj)
        fun ⟨j, _, hj⟩ ↦ ?_, fun hi ↦ Or.inl ⟨i, hi, rfl⟩⟩
      have hv := congrArg Fin.val hj
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; have := i.isLt; omega
    rw [← hmem S₁, ← hmem S₂, heq]
  let L : Finset (Finset (Fin (m + m))) := Finset.univ.image g
  have hL_card : L.card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have hL_anti : IsAntichain (· ≤ ·) (L : Set (Finset (Fin (m + m)))) := fun U hU V hV hne hle ↦ by
    obtain ⟨S₁, -, rfl⟩ := Finset.mem_image.mp hU; obtain ⟨S₂, -, rfl⟩ := Finset.mem_image.mp hV
    exact hne (Finset.eq_of_subset_of_card_le hle (by rw [hg_card, hg_card]))
  obtain ⟨A, hAL, hA_card⟩ := Finset.exists_subset_card_eq (hL_card ▸ ht)
  rw [two_mul]
  exact posetRamsey₂_antichainPoset_le_add_of_antichain
    ⟨A, hA_card, hL_anti.subset (Finset.coe_subset.mpr hAL)⟩

/-- Logarithmic antichain bound: `posetRamsey₂ (AntichainPoset (Fin t)) B_n ≤ n + 2 * clog 2 t`. -/
theorem posetRamsey₂_antichainPoset_le_add_two_mul_clog (t n : ℕ) :
    posetRamsey₂ (AntichainPoset (Fin t)) (Finset (Fin n)) ≤ n + 2 * Nat.clog 2 t :=
  posetRamsey₂_antichainPoset_le_add_two_mul_of_le_two_pow (Nat.le_pow_clog (by decide) t)

/-- Exact evaluation `posetRamsey₂ (AntichainPoset (Fin 1)) (Finset (Fin n)) = n`. -/
theorem posetRamsey₂_antichainPoset_one_finset_fin (n : ℕ) :
    posetRamsey₂ (AntichainPoset (Fin 1)) (Finset (Fin n)) = n := by
  refine le_antisymm ?_ (le_posetRamsey₂_finset_fin n)
  simpa using posetRamsey₂_antichainPoset_le_add_of_le_choose_half
    (t := 1) (m := 0) (n := n) (by decide)

/-- Exact evaluation `posetRamsey₂ (AntichainPoset (Fin 2)) (Finset (Fin n)) = n + 2`. -/
theorem posetRamsey₂_antichainPoset_two_finset_fin (n : ℕ) :
    posetRamsey₂ (AntichainPoset (Fin 2)) (Finset (Fin n)) = n + 2 := by
  refine le_antisymm (posetRamsey₂_antichainPoset_le_add_of_le_choose_half (m := 2) (by decide)) ?_
  apply lt_posetRamsey₂_of_not_isPosetRamsey₂; rw [isPosetRamsey₂_iff]; push Not
  let C : Set (Finset (Fin (n + 1))) := Set.range (standardChainEmbedding (n + 1))
  classical
  refine ⟨fun S ↦ decide (S ∉ C), fun hblue ↦ ?_, fun hred ↦ ?_⟩
  · obtain ⟨f, hf⟩ := hasMonoPosetCopy_iff.mp hblue
    have hmem (x : AntichainPoset (Fin 2)) : f x ∈ C := by
      have hx := hf x; rwa [decide_eq_false_iff_not, Classical.not_not] at hx
    let x₀ := (AntichainPoset.equiv (Fin 2)).symm 0
    let x₁ := (AntichainPoset.equiv (Fin 2)).symm 1
    obtain ⟨i₀, hi₀⟩ := hmem x₀; obtain ⟨i₁, hi₁⟩ := hmem x₁
    have hcmp : x₀ ≤ x₁ ∨ x₁ ≤ x₀ := (le_total i₀ i₁).imp
      (fun h ↦ f.map_rel_iff.mp (by rw [← hi₀, ← hi₁]; exact (standardChainEmbedding _).monotone h))
      (fun h ↦ f.map_rel_iff.mp (by rw [← hi₀, ← hi₁]; exact (standardChainEmbedding _).monotone h))
    rcases hcmp with hle | hle
    · have h01 : (0 : Fin 2) = 1 := by
        simpa [x₀, x₁] using congrArg (AntichainPoset.equiv (Fin 2)) (AntichainPoset.le_iff.mp hle)
      exact absurd h01 (by decide)
    · have h10 : (1 : Fin 2) = 0 := by
        simpa [x₀, x₁] using congrArg (AntichainPoset.equiv (Fin 2)) (AntichainPoset.le_iff.mp hle)
      exact absurd h10 (by decide)
  · obtain ⟨g, hg⟩ := hasMonoPosetCopy_iff.mp hred
    have hbot_ne : g ∅ ≠ ∅ := fun heq ↦ of_decide_eq_true (hg ∅)
      ⟨0, (standardChainEmbedding_zero (n + 1)).trans heq.symm⟩
    have htop_ne : g Finset.univ ≠ Finset.univ := fun heq ↦ of_decide_eq_true (hg Finset.univ)
      ⟨Fin.last (n + 1), (standardChainEmbedding_last (n + 1)).trans heq.symm⟩
    have hbot_pos : 1 ≤ (g ∅).card :=
      Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hbot_ne)
    have htop_le : (g Finset.univ).card ≤ n := by
      have hle : (g Finset.univ).card ≤ n + 1 := by simpa using Finset.card_le_univ (g Finset.univ)
      by_contra hgt; exact htop_ne (Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega))
    have hchain := card_bot_add_le_card_top_of_finset_embedding g; omega

end ChainAndAntichainBounds

end Order

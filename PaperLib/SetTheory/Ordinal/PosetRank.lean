module

public import Mathlib.SetTheory.Ordinal.Rank
public import TauCeti.SetTheory.Ordinal.RankBounds

import TauCeti.SetTheory.Ordinal.Family

/-!
# Ordinal Ranks of Well-Founded Preorders and Ordinal Initial Segments

This module formalizes the ordinal rank function on a well-founded preorder (and partial order),
the ordinal rank of the order itself, its monotonicity, initial-segment surjectivity, and
functorial comparison properties, explicit rank computations for well-ordered types, ordinals, and
finite preorders, countability of ordinal initial segments below $\omega^n$, $\omega^2$, and
$\omega^\omega$, and universe-lift and $\omega_1$-boundedness bridges to
`TauCeti.Ordinal.lift_iSup`, `TauCeti.BoundedRankOn`, and `TauCeti.UnboundedRankOn`.

## Main declarations

- `Order.posetRank`: the ordinal rank
  $\mathrm{rank}(A, \le) = \bigsqcup_{a \in A} (\mathrm{rank}_{(A, \le)}(a) + 1)$ of a well-founded
  preorder, defined on top of Mathlib's `WellFounded.rank`.
- `Order.rank_lt_posetRank`, `Order.exists_lt_rank_eq`, `Order.mem_range_rank_iff`,
  `Order.range_rank`, `Order.rankIio`, `Order.instCountableIioPosetRank`: monotonicity, upper
  bound, and surjectivity of `WellFounded.rank (· < ·)` onto the ordinal initial segment
  `Set.Iio (Order.posetRank A)`, and countability of the initial segment for countable well-founded
  preorders.
- `Order.rank_le_of_strictMono`, `Order.posetRank_le_of_strictMono`, `Order.rank_initialSeg`,
  `Order.posetRank_le_of_initialSeg`, `OrderIso.rank_apply`, `Order.posetRank_eq_of_orderIso`,
  `Order.posetRank_eq_add_one_of_isTop`, `Order.posetRank_eq_rank_top_add_one`: rank inequalities
  and invariances under strictly monotone maps, initial segments, order isomorphisms, and top
  elements.
- `Order.posetRank_eq_type`, `Order.rank_Iio_ordinal`, `Order.posetRank_Iio_ordinal`,
  `Order.rank_toType_ordinal`, `Order.posetRank_toType_ordinal`, `Order.rank_fin`,
  `Order.posetRank_fin`, `Order.rank_nat`, `Order.posetRank_nat`,
  `Order.posetRank_lt_omega0_of_finite`: explicit ordinal ranks of well-ordered types, ordinals,
  finite linear orders, $\mathbb{N}$, and finite well-founded preorders.
- `Ordinal.countable_Iio_omega0_opow_nat`, `Ordinal.instCountableIioOmega0Sq`,
  `Ordinal.instCountableIioOmega0Opow`: countability of the ordinal initial segments
  $[0, \omega^n)$, $[0, \omega^2)$, and $[0, \omega^\omega)$.
- `Ordinal.lift_sSup`, `Order.lift_posetRank`, `Order.lift_posetRank_add_one`,
  `Order.rank_orderIso_lift`, `Order.posetRank_orderIso_lift`, `Order.rank_ulift`,
  `Order.posetRank_ulift`, `Order.boundedRankOn_rank_univ_iff`,
  `Order.unboundedRankOn_rank_univ_iff`, `Order.posetRank_lt_omega_one_of_countable`,
  `Order.boundedRankOn_rank_univ_of_countable`: commutation of `Ordinal.lift` with bounded `sSup`,
  element ranks, and `Order.posetRank` across universe-lifted copies (`ULift`) via
  `TauCeti.Ordinal.lift_iSup`, and characterizations of `TauCeti.BoundedRankOn` and
  `TauCeti.UnboundedRankOn` on `Set.univ` against $\omega_1$.
-/

@[expose] public section

section OrdinalRankOfWellFoundedOrder

/- `WellFounded.rank` on a type `A : Type u` takes values in `Ordinal.{u}`; placing `A` and `B` in
the same universe `u` allows direct ordinal comparison of their ranks without `Ordinal.lift`. -/
universe u

namespace Order

/-- Let $(A, \le)$ be a well-founded preorder. The ordinal rank $\mathrm{rank}(A, \le)$ of the
order $(A, \le)$ is $\bigsqcup_{a \in A} (\mathrm{rank}_{(A, \le)}(a) + 1)$. -/
noncomputable def posetRank (A : Type u) [Preorder A] [WellFoundedLT A] : Ordinal.{u} :=
  ⨆ a : A, Order.succ (WellFounded.rank (α := A) (· < ·) a)

/-- Definitional unfolding of `Order.posetRank` as the indexed supremum of successor element
ranks. -/
theorem posetRank_def (A : Type u) [Preorder A] [WellFoundedLT A] :
    posetRank A = ⨆ a : A, Order.succ (WellFounded.rank (α := A) (· < ·) a) :=
  rfl

variable {A B : Type u} [Preorder A] [WellFoundedLT A] [Preorder B] [WellFoundedLT B]

/-- Let $(A, \le)$ be a well-founded preorder and $a \in A$. Then
$\mathrm{rank}_{(A, \le)}(a) = \bigsqcup_{b < a} (\mathrm{rank}_{(A, \le)}(b) + 1)$. -/
theorem rank_eq_iSup_add_one (a : A) :
    WellFounded.rank (α := A) (· < ·) a =
      ⨆ b : {b : A // b < a}, (WellFounded.rank (α := A) (· < ·) b.val + 1) := by
  rw [WellFounded.rank_eq]
  simp_rw [Order.succ_eq_add_one]

/-- Let $(A, \le)$ be a well-founded preorder and $a \in A$. Then
$\mathrm{rank}_{(A, \le)}(a) = \sup\{\mathrm{rank}_{(A, \le)}(b) + 1 \mid b < a\}$. -/
theorem rank_eq_sSup_image (a : A) :
    WellFounded.rank (α := A) (· < ·) a =
      sSup ((fun b : A ↦ WellFounded.rank (α := A) (· < ·) b + 1) '' {b : A | b < a}) := by
  rw [rank_eq_iSup_add_one, ← sSup_range]
  congr 1
  ext o
  simp

variable (A) in
/-- Let $(A, \le)$ be a well-founded preorder. Then
$\mathrm{rank}(A, \le) = \bigsqcup_{a \in A} (\mathrm{rank}_{(A, \le)}(a) + 1)$. -/
theorem posetRank_eq_iSup :
    posetRank A = ⨆ a : A, (WellFounded.rank (α := A) (· < ·) a + 1) := by
  simp_rw [posetRank, Order.succ_eq_add_one]

variable (A) in
/-- Let $(A, \le)$ be a well-founded preorder. Then
$\mathrm{rank}(A, \le) = \sup\{\mathrm{rank}_{(A, \le)}(a) + 1 \mid a \in A\}$. -/
theorem posetRank_eq_sSup_range :
    posetRank A = sSup (Set.range (fun a : A ↦ WellFounded.rank (α := A) (· < ·) a + 1)) := by
  rw [posetRank_eq_iSup, sSup_range]

variable (A) in
/-- Let $(A, \le)$ be a well-founded preorder. Then $\mathrm{rank}(A, \le)$ equals the supremum of
the image of `Set.univ` under $a \mapsto \mathrm{rank}_{(A, \le)}(a) + 1$. -/
theorem posetRank_eq_sSup_image_univ :
    posetRank A = sSup ((fun a : A ↦ WellFounded.rank (α := A) (· < ·) a + 1) '' Set.univ) := by
  rw [posetRank_eq_sSup_range, Set.image_univ]

/-- Let $(A, \le)$ be a well-founded preorder and $a \in A$. Then
$\mathrm{rank}_{(A, \le)}(a) + 1 \le \mathrm{rank}(A, \le)$. -/
theorem rank_add_one_le_posetRank (a : A) :
    WellFounded.rank (α := A) (· < ·) a + 1 ≤ posetRank A := by
  rw [posetRank_eq_iSup]
  exact Ordinal.le_iSup (fun x : A ↦ WellFounded.rank (α := A) (· < ·) x + 1) a

/-- Let $(A, \le)$ be a well-founded preorder and $a \in A$. Then
$\mathrm{succ}(\mathrm{rank}_{(A, \le)}(a)) \le \mathrm{rank}(A, \le)$. -/
theorem succ_rank_le_posetRank (a : A) :
    Order.succ (WellFounded.rank (α := A) (· < ·) a) ≤ posetRank A := by
  rw [Order.succ_eq_add_one]
  exact rank_add_one_le_posetRank a

/-- Let $(A, \le)$ be a well-founded preorder and $a \in A$. Then
$\mathrm{rank}_{(A, \le)}(a) < \mathrm{rank}(A, \le)$. -/
theorem rank_lt_posetRank (a : A) :
    WellFounded.rank (α := A) (· < ·) a < posetRank A :=
  (Order.lt_succ (WellFounded.rank (α := A) (· < ·) a)).trans_le (succ_rank_le_posetRank a)

/-- Let $(A, \le)$ be a well-founded preorder, $a \in A$, and $o$ be an ordinal. Then
$o < \mathrm{rank}_{(A, \le)}(a)$ if and only if there exists $b < a$ with
$o \le \mathrm{rank}_{(A, \le)}(b)$. -/
theorem lt_rank_iff {a : A} {o : Ordinal.{u}} :
    o < WellFounded.rank (α := A) (· < ·) a ↔
      ∃ b < a, o ≤ WellFounded.rank (α := A) (· < ·) b := by
  rw [WellFounded.rank_eq, Ordinal.lt_iSup_iff]
  simp

/-- Let $(A, \le)$ be a well-founded preorder, $a \in A$, and $o$ be an ordinal. Then
$o \le \mathrm{rank}_{(A, \le)}(a)$ if and only if for every $c < o$ there exists $b < a$ with
$c \le \mathrm{rank}_{(A, \le)}(b)$. -/
theorem le_rank_iff {a : A} {o : Ordinal.{u}} :
    o ≤ WellFounded.rank (α := A) (· < ·) a ↔
      ∀ c < o, ∃ b < a, c ≤ WellFounded.rank (α := A) (· < ·) b := by
  constructor
  · intro h c hc
    exact lt_rank_iff.mp (hc.trans_le h)
  · intro h
    by_contra! hlt
    obtain ⟨b, hba, hle⟩ := h (WellFounded.rank (α := A) (· < ·) a) hlt
    exact (WellFounded.rank_lt_of_rel hba).not_ge hle

/-- Let $(A, \le)$ be a well-founded preorder and $o$ be an ordinal. Then
$\mathrm{rank}(A, \le) \le o$ if and only if $\mathrm{rank}_{(A, \le)}(a) < o$ for every
$a \in A$. -/
theorem posetRank_le_iff {o : Ordinal.{u}} :
    posetRank A ≤ o ↔ ∀ a : A, WellFounded.rank (α := A) (· < ·) a < o := by
  rw [posetRank, Ordinal.iSup_le_iff]
  simp

/-- Let $(A, \le)$ be a well-founded preorder and $o$ be an ordinal. Then
$o < \mathrm{rank}(A, \le)$ if and only if there exists $a \in A$ with
$o \le \mathrm{rank}_{(A, \le)}(a)$. -/
theorem lt_posetRank_iff {o : Ordinal.{u}} :
    o < posetRank A ↔ ∃ a : A, o ≤ WellFounded.rank (α := A) (· < ·) a := by
  rw [posetRank, Ordinal.lt_iSup_iff]
  simp

/-- Let $(A, \le)$ be a well-founded preorder and $a \in A$. Then
$\mathrm{rank}_{(A, \le)}(a) = 0$ if and only if there is no $b \in A$ with $b < a$. -/
@[simp, grind =]
theorem rank_eq_zero_iff {a : A} :
    WellFounded.rank (α := A) (· < ·) a = 0 ↔ ∀ b : A, ¬ b < a := by
  rw [← nonpos_iff_eq_zero, ← not_lt, lt_rank_iff]
  simp

/-- Let $(A, \le)$ be a well-founded preorder and $a \in A$. If $a$ is minimal ($a \le b$ whenever
$b \le a$), then $\mathrm{rank}_{(A, \le)}(a) = 0$. -/
theorem rank_eq_zero_of_isMin {a : A} (ha : IsMin a) :
    WellFounded.rank (α := A) (· < ·) a = 0 :=
  rank_eq_zero_iff.mpr fun _ ↦ ha.not_lt

/-- Let $(P, \le)$ be a well-founded partial order and $a \in P$. Then
$\mathrm{rank}_{(P, \le)}(a) = 0$ if and only if $a$ is minimal in $P$. -/
theorem rank_eq_zero_iff_isMin {P : Type u} [PartialOrder P] [WellFoundedLT P] {a : P} :
    WellFounded.rank (α := P) (· < ·) a = 0 ↔ IsMin a := by
  rw [rank_eq_zero_iff, isMin_iff_forall_not_lt]

/-- Let $(A, \le)$ be a well-founded preorder. Then $\mathrm{rank}(A, \le) = 0$ if and only if $A$
is empty. -/
@[simp, grind =]
theorem posetRank_eq_zero_iff : posetRank A = 0 ↔ IsEmpty A := by
  rw [← nonpos_iff_eq_zero, posetRank_le_iff]
  simp [isEmpty_iff]

/-- Let $(A, \le)$ be an empty well-founded preorder. Then $\mathrm{rank}(A, \le) = 0$. -/
@[simp, grind =]
theorem posetRank_of_isEmpty [IsEmpty A] : posetRank A = 0 :=
  posetRank_eq_zero_iff.mpr ‹_›

/-- Let $(A, \le)$ be a well-founded preorder. Then $0 < \mathrm{rank}(A, \le)$ if and only if $A$
is nonempty. -/
theorem posetRank_pos_iff : 0 < posetRank A ↔ Nonempty A := by
  rw [pos_iff_ne_zero, Ne, posetRank_eq_zero_iff, not_isEmpty_iff]

/-- Let $(A, \le)$ be a nonempty well-founded preorder. Then $0 < \mathrm{rank}(A, \le)$. -/
theorem posetRank_pos [Nonempty A] : 0 < posetRank A :=
  posetRank_pos_iff.mpr ‹_›

/-- Let $(A, \le)$ be a well-founded preorder, $a \in A$, and $\beta < \mathrm{rank}_{(A, \le)}(a)$.
Then there exists $b < a$ with $\mathrm{rank}_{(A, \le)}(b) = \beta$. -/
theorem exists_lt_rank_eq {a : A} {β : Ordinal.{u}}
    (hβ : β < WellFounded.rank (α := A) (· < ·) a) :
    ∃ b < a, WellFounded.rank (α := A) (· < ·) b = β := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨c, hca, hβc⟩ := lt_rank_iff.mp hβ
    obtain rfl | hlt := hβc.eq_or_lt
    · exact ⟨c, hca, rfl⟩
    · obtain ⟨b, hbc, rfl⟩ := ih c hca hlt
      exact ⟨b, hbc.trans hca, rfl⟩

/-- Let $(A, \le)$ be a well-founded preorder, $a \in A$, and
$\beta \le \mathrm{rank}_{(A, \le)}(a)$. Then there exists $b \le a$ with
$\mathrm{rank}_{(A, \le)}(b) = \beta$. -/
theorem exists_le_rank_eq {a : A} {β : Ordinal.{u}}
    (hβ : β ≤ WellFounded.rank (α := A) (· < ·) a) :
    ∃ b ≤ a, WellFounded.rank (α := A) (· < ·) b = β := by
  obtain rfl | hlt := hβ.eq_or_lt
  · exact ⟨a, le_rfl, rfl⟩
  · obtain ⟨b, hba, rfl⟩ := exists_lt_rank_eq hlt
    exact ⟨b, hba.le, rfl⟩

/-- Let $(A, \le)$ be a well-founded preorder and $\beta$ be an ordinal. Then $\beta$ lies in the
range of $\mathrm{rank}_{(A, \le)}$ if and only if $\beta < \mathrm{rank}(A, \le)$. -/
theorem mem_range_rank_iff {β : Ordinal.{u}} :
    β ∈ Set.range (WellFounded.rank (α := A) (· < ·)) ↔ β < posetRank A := by
  constructor
  · rintro ⟨a, rfl⟩
    exact rank_lt_posetRank a
  · intro hβ
    obtain ⟨a, ha⟩ := lt_posetRank_iff.mp hβ
    obtain ⟨b, -, rfl⟩ := exists_le_rank_eq ha
    exact ⟨b, rfl⟩

/-- Let $(A, \le)$ be a well-founded preorder. The range of $\mathrm{rank}_{(A, \le)}$ is the
initial segment $[0, \mathrm{rank}(A, \le)) = \mathrm{Set.Iio}(\mathrm{rank}(A, \le))$. -/
@[simp, grind =]
theorem range_rank :
    Set.range (WellFounded.rank (α := A) (· < ·)) = Set.Iio (posetRank A) := by
  ext β
  exact mem_range_rank_iff

/-- The element ordinal rank
$\mathrm{rank}_{(A, \le)} : A \to \mathrm{Set.Iio}(\mathrm{rank}(A, \le))$ valued in the initial
segment $[0, \mathrm{rank}(A, \le))$. -/
noncomputable def rankIio (a : A) : Set.Iio (posetRank A) :=
  ⟨WellFounded.rank (α := A) (· < ·) a, rank_lt_posetRank a⟩

/-- Definitional unfolding of `Order.rankIio` as a subtype element of
`Set.Iio (Order.posetRank A)`. -/
theorem rankIio_def (a : A) :
    rankIio a = ⟨WellFounded.rank (α := A) (· < ·) a, rank_lt_posetRank a⟩ :=
  rfl

/-- The underlying ordinal of `Order.rankIio a` is `WellFounded.rank (· < ·) a`. -/
@[simp, grind =]
theorem coe_rankIio (a : A) :
    (rankIio a : Ordinal.{u}) = WellFounded.rank (α := A) (· < ·) a :=
  rfl

/-- The restricted ordinal rank map
$\mathrm{rank}_{(A, \le)} : A \to \mathrm{Set.Iio}(\mathrm{rank}(A, \le))$ is strictly monotone. -/
theorem strictMono_rankIio : StrictMono (rankIio (A := A)) :=
  fun _ _ h ↦ WellFounded.rank_lt_of_rel h

/-- In a well-founded partial order $(P, \le)$, the restricted ordinal rank map `Order.rankIio` is
monotone. -/
theorem mono_rankIio {P : Type u} [PartialOrder P] [WellFoundedLT P] :
    Monotone (rankIio (A := P)) :=
  strictMono_rankIio.monotone

/-- The restricted ordinal rank map
$\mathrm{rank}_{(A, \le)} : A \to \mathrm{Set.Iio}(\mathrm{rank}(A, \le))$ is surjective. -/
theorem surjective_rankIio : Function.Surjective (rankIio (A := A)) := by
  rintro ⟨β, hβ⟩
  obtain ⟨a, ha⟩ := mem_range_rank_iff.mpr hβ
  exact ⟨a, Subtype.ext ha⟩

/- `Countable` is a `Prop`-valued class; registering it on the specific type
`Set.Iio (posetRank A)` under `[Countable A]` cannot cause diamonds. -/
/-- For any countable well-founded preorder $A$, the ordinal initial segment
$\mathrm{Set.Iio}(\mathrm{rank}(A, \le))$ is countable. -/
instance instCountableIioPosetRank [Countable A] : Countable (Set.Iio (posetRank A)) :=
  surjective_rankIio.countable

/-- Let $f : A \to B$ be a strictly monotone map between well-founded preorders. Then
$\mathrm{rank}_{(A, \le)}(a) \le \mathrm{rank}_{(B, \le)}(f(a))$ for every $a \in A$. -/
theorem rank_le_of_strictMono {f : A → B} (hf : StrictMono f) (a : A) :
    WellFounded.rank (α := A) (· < ·) a ≤ WellFounded.rank (α := B) (· < ·) (f a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [WellFounded.rank_eq, Ordinal.iSup_le_iff]
    rintro ⟨b, hba⟩
    rw [Order.succ_le_iff]
    exact (ih b hba).trans_lt (WellFounded.rank_lt_of_rel (hf hba))

/-- Let $f : A \to B$ be a strictly monotone map between well-founded preorders. Then
$\mathrm{rank}(A, \le) \le \mathrm{rank}(B, \le)$. -/
theorem posetRank_le_of_strictMono {f : A → B} (hf : StrictMono f) :
    posetRank A ≤ posetRank B := by
  rw [posetRank_le_iff]
  intro a
  exact (rank_le_of_strictMono hf a).trans_lt (rank_lt_posetRank (f a))

/-- Let $f : A \preceq_i B$ be an initial segment for $<$ between well-founded preorders. Then
$\mathrm{rank}_{(B, \le)}(f(a)) = \mathrm{rank}_{(A, \le)}(a)$ for all $a \in A$. -/
@[simp, grind =]
theorem rank_initialSeg (f : @InitialSeg A B (· < ·) (· < ·)) (a : A) :
    WellFounded.rank (α := B) (· < ·) (f a) = WellFounded.rank (α := A) (· < ·) a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    refine le_antisymm ?_ (rank_le_of_strictMono (fun x y h ↦ f.map_rel_iff.mpr h) a)
    rw [WellFounded.rank_eq (· < ·) (f a), Ordinal.iSup_le_iff]
    rintro ⟨b, hb⟩
    obtain ⟨c, hfc⟩ := f.mem_range_of_rel' a b hb
    have hfc' : f c = b := hfc
    have hca : c < a := f.map_rel_iff.mp (hfc' ▸ hb)
    dsimp only
    rw [← hfc', ih c hca, Order.succ_le_iff]
    exact WellFounded.rank_lt_of_rel hca

/-- Let $f : A \preceq_i B$ be an initial segment for $<$ between well-founded preorders. Then
$\mathrm{rank}(A, \le) \le \mathrm{rank}(B, \le)$. -/
theorem posetRank_le_of_initialSeg (f : @InitialSeg A B (· < ·) (· < ·)) :
    posetRank A ≤ posetRank B :=
  posetRank_le_of_strictMono (fun _ _ h ↦ f.map_rel_iff.mpr h)

/-- Let $e : A \simeq_o B$ be an order isomorphism between well-founded preorders. Then
$\mathrm{rank}_{(B, \le)}(e(a)) = \mathrm{rank}_{(A, \le)}(a)$ for every $a \in A$. -/
@[simp, grind =]
theorem _root_.OrderIso.rank_apply (e : A ≃o B) (a : A) :
    WellFounded.rank (α := B) (· < ·) (e a) = WellFounded.rank (α := A) (· < ·) a := by
  refine le_antisymm ?_ (rank_le_of_strictMono e.strictMono a)
  simpa using rank_le_of_strictMono e.symm.strictMono (e a)

/-- Let $e : A \simeq_o B$ be an order isomorphism between well-founded preorders. Then
$\mathrm{rank}(A, \le) = \mathrm{rank}(B, \le)$. -/
theorem posetRank_eq_of_orderIso (e : A ≃o B) :
    posetRank A = posetRank B :=
  le_antisymm (posetRank_le_of_strictMono e.strictMono)
    (posetRank_le_of_strictMono e.symm.strictMono)

/-- Let $(P, \le)$ be a well-founded partial order and $t \in P$ be a top element (`IsTop t`). Then
$\mathrm{rank}(P, \le) = \mathrm{rank}_{(P, \le)}(t) + 1$. -/
theorem posetRank_eq_add_one_of_isTop {P : Type u} [PartialOrder P] [WellFoundedLT P]
    {t : P} (ht : IsTop t) :
    posetRank P = WellFounded.rank (α := P) (· < ·) t + 1 := by
  refine le_antisymm ?_ (rank_add_one_le_posetRank t)
  rw [posetRank_le_iff]
  intro a
  rw [← Order.succ_eq_add_one, Order.lt_succ_iff]
  exact WellFoundedLT.rank_strictMono.monotone (ht a)

/-- Let $(P, \le)$ be a well-founded partial order with a top element $\top$. Then
$\mathrm{rank}(P, \le) = \mathrm{rank}_{(P, \le)}(\top) + 1$. -/
theorem posetRank_eq_rank_top_add_one {P : Type u} [PartialOrder P] [OrderTop P]
    [WellFoundedLT P] :
    posetRank P = WellFounded.rank (α := P) (· < ·) (⊤ : P) + 1 :=
  posetRank_eq_add_one_of_isTop isTop_top

end Order

end OrdinalRankOfWellFoundedOrder

section OrdinalAndFiniteOrderRanks

/- Explicit universe `u` is used so that `Set.Iio (α : Ordinal.{u}) : Type (u + 1)` has its
well-founded ordinal rank expressed via `Ordinal.lift.{u + 1, u}`. -/
universe u

namespace Order

/-- Let $(A, \le)$ be a well-ordered type. Then $\mathrm{rank}(A, \le)$ coincides with the ordinal
order-type $\mathrm{Ordinal.type}(<)$ of $A$. -/
theorem posetRank_eq_type (A : Type u) [LinearOrder A] [IsWellOrder A (· < ·)] :
    posetRank A = Ordinal.type (· < · : A → A → Prop) := by
  refine le_antisymm ?_ ?_
  · rw [posetRank_le_iff]
    intro a
    rw [WellFounded.rank_eq_typein]
    exact Ordinal.typein_lt_type (· < ·) a
  · by_contra! hlt
    obtain ⟨a, ha⟩ := Ordinal.typein_surj (· < ·) hlt
    exact (rank_lt_posetRank a).ne (by rw [WellFounded.rank_eq_typein, ha])

/-- Let $\alpha$ be an ordinal and $x \in \alpha.\mathrm{ToType}$. Then
$\mathrm{rank}_{\alpha.\mathrm{ToType}}(x) = \mathrm{Ordinal.typein}(<)(x)$. -/
theorem rank_toType_ordinal (α : Ordinal.{u}) (x : α.ToType) :
    WellFounded.rank (· < ·) x = Ordinal.typein (· < · : α.ToType → α.ToType → Prop) x :=
  congr_fun (WellFounded.rank_eq_typein (· < ·)) x

/-- The ordinal rank of an ordinal $\alpha$, viewed as the well-ordered type
$\alpha.\mathrm{ToType}$, is $\alpha$ itself. -/
@[simp]
theorem posetRank_toType_ordinal (α : Ordinal.{u}) :
    posetRank α.ToType = α := by
  rw [posetRank_eq_type, Ordinal.type_toType]

/-- Let $\alpha$ be an ordinal in universe $u$. For every element
$\beta \in \mathrm{Set.Iio}\;\alpha$, its element rank in $\mathrm{Set.Iio}\;\alpha$ is
$\mathrm{Ordinal.lift}(\beta)$. -/
@[simp, grind =]
theorem rank_Iio_ordinal (α : Ordinal.{u}) (β : Set.Iio α) :
    WellFounded.rank (· < ·) β = Ordinal.lift.{u + 1, u} β.val := by
  obtain ⟨β, hβ⟩ := β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    refine le_antisymm ?_ ?_
    · rw [WellFounded.rank_eq, Ordinal.iSup_le_iff]
      rintro ⟨⟨γ, hγα⟩, hγβ⟩
      have hγβ' : γ < β := hγβ
      rw [ih γ hγβ' hγα, Order.succ_le_iff, Ordinal.lift_lt]
      exact hγβ'
    · rw [le_rank_iff]
      intro c hc
      obtain ⟨d, hd, rfl⟩ : ∃ d < β, Ordinal.lift.{u + 1, u} d = c := by
        obtain ⟨d, rfl⟩ := Ordinal.mem_range_lift_of_le hc.le
        exact ⟨d, Ordinal.lift_lt.mp hc, rfl⟩
      exact ⟨⟨d, hd.trans hβ⟩, hd, (ih d hd (hd.trans hβ)).ge⟩

/-- The ordinal rank of an ordinal $\alpha$, viewed as the initial segment
$\mathrm{Set.Iio}\;\alpha$, is $\mathrm{Ordinal.lift}(\alpha)$. -/
@[simp]
theorem posetRank_Iio_ordinal (α : Ordinal.{u}) :
    posetRank (Set.Iio α) = Ordinal.lift.{u + 1, u} α := by
  refine le_antisymm ?_ ?_
  · rw [posetRank_le_iff]
    rintro ⟨β, hβ⟩
    rw [rank_Iio_ordinal, Ordinal.lift_lt]
    exact hβ
  · by_contra! hlt
    obtain ⟨d, hd⟩ := Ordinal.mem_range_lift_of_le hlt.le
    have hdα : d < α := Ordinal.lift_lt.mp (hd.symm ▸ hlt)
    have hlt' := rank_lt_posetRank (⟨d, hdα⟩ : Set.Iio α)
    rw [rank_Iio_ordinal, hd] at hlt'
    exact hlt'.false

/-- For every $n \in \mathbb{N}$ and $i \in \mathrm{Fin}\;n$,
$\mathrm{rank}_{\mathrm{Fin}\;n}(i) = i$. -/
@[simp, grind =]
theorem rank_fin (n : ℕ) (i : Fin n) :
    WellFounded.rank (· < ·) i = (i.val : Ordinal.{0}) := by
  obtain ⟨k, hk⟩ := i
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    refine le_antisymm ?_ ?_
    · rw [WellFounded.rank_eq, Ordinal.iSup_le_iff]
      rintro ⟨⟨j, hjn⟩, hjk⟩
      have hjk' : j < k := hjk
      rw [ih j hjk' hjn, Order.succ_le_iff, Nat.cast_lt]
      exact hjk'
    · rw [le_rank_iff]
      intro c hc
      have hck : c < (k : Ordinal.{0}) := hc
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, c = (j : Ordinal.{0}) :=
        Ordinal.lt_omega0.mp (hck.trans (Ordinal.natCast_lt_omega0 k))
      have hjk : j < k := Nat.cast_lt.mp hck
      exact ⟨⟨j, hjk.trans hk⟩, hjk, (ih j hjk (hjk.trans hk)).ge⟩

/-- For every $n \in \mathbb{N}$, the ordinal rank of $\mathrm{Fin}\;n$ is $n$. -/
@[simp, grind =]
theorem posetRank_fin (n : ℕ) : posetRank (Fin n) = (n : Ordinal.{0}) := by
  rw [posetRank_eq_type, Ordinal.type_fin]

/-- For every $n \in \mathbb{N}$, its element rank in $\mathbb{N}$ is $n$. -/
@[simp, grind =]
theorem rank_nat (n : ℕ) :
    WellFounded.rank (· < ·) n = (n : Ordinal.{0}) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine le_antisymm ?_ ?_
    · rw [WellFounded.rank_eq, Ordinal.iSup_le_iff]
      rintro ⟨m, hmn⟩
      rw [ih m hmn, Order.succ_le_iff, Nat.cast_lt]
      exact hmn
    · rw [le_rank_iff]
      intro c hc
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, c = (m : Ordinal.{0}) :=
        Ordinal.lt_omega0.mp (hc.trans (Ordinal.natCast_lt_omega0 n))
      have hmn : m < n := Nat.cast_lt.mp hc
      exact ⟨m, hmn, (ih m hmn).ge⟩

/-- The ordinal rank of $(\mathbb{N}, \le)$ is $\omega$. -/
@[simp, grind =]
theorem posetRank_nat : posetRank ℕ = Ordinal.omega0 := by
  rw [posetRank_eq_type, Ordinal.type_nat_lt]

/-- Every finite well-founded preorder has ordinal poset rank strictly less than $\omega$, because
`Order.rankIio` surjects `A` onto `Set.Iio (Order.posetRank A)`. -/
theorem posetRank_lt_omega0_of_finite (A : Type*) [Preorder A] [WellFoundedLT A] [Finite A] :
    posetRank A < Ordinal.omega0 := by
  by_contra! hle
  have hinj : Function.Injective (fun n : ℕ ↦ (⟨(n : Ordinal),
      (Ordinal.natCast_lt_omega0 n).trans_le hle⟩ : Set.Iio (posetRank A))) := by
    intro a b hab
    exact Nat.cast_injective (Subtype.ext_iff.mp hab)
  have : Finite (Set.Iio (posetRank A)) := Finite.of_surjective _ surjective_rankIio
  exact Infinite.not_finite (Finite.of_injective _ hinj)

end Order

namespace Ordinal

/-- For every $n \in \mathbb{N}$, the initial segment
`Set.Iio (Ordinal.omega0 ^ (n : Ordinal.{0}))` is countable, proved by induction on $n$ via
Euclidean division `Ordinal.div_add_mod`. -/
theorem countable_Iio_omega0_opow_nat (n : ℕ) :
    Countable (Set.Iio (Ordinal.omega0 ^ (n : Ordinal.{0}))) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, Ordinal.opow_zero, ← Nat.cast_one, ← Order.posetRank_fin]
    exact Order.instCountableIioPosetRank
  | succ n ih =>
    let d : Ordinal.{0} := Ordinal.omega0 ^ (n : Ordinal.{0})
    have hd_pos : 0 < d := Ordinal.opow_pos (n : Ordinal.{0}) Ordinal.omega0_pos
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have : Countable (Set.Iio d) := ih
    have : Countable (Set.Iio (Ordinal.omega0 : Ordinal.{0})) := by
      rw [← Order.posetRank_nat]
      exact Order.instCountableIioPosetRank
    have hpow : Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{0}) = d * Ordinal.omega0 := by
      rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
    have hdiv_lt : ∀ x : Set.Iio (Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{0})),
        x.val / d < Ordinal.omega0 := by
      intro x
      by_contra! hle
      have h1 : d * Ordinal.omega0 ≤ d * (x.val / d) :=
        (Ordinal.isNormal_mul_right hd_pos).monotone hle
      have h2 : d * (x.val / d) ≤ x.val := by
        conv_rhs => rw [← Ordinal.div_add_mod x.val d]
        exact le_self_add
      have hx : x.val < d * Ordinal.omega0 := hpow ▸ x.property
      exact hx.not_ge (h1.trans h2)
    let f : Set.Iio (Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{0})) →
        Set.Iio (Ordinal.omega0 : Ordinal.{0}) × Set.Iio d :=
      fun x ↦ ⟨⟨x.val / d, hdiv_lt x⟩, ⟨x.val % d, Ordinal.mod_lt x.val hd_ne⟩⟩
    have hf : Function.Injective f := by
      intro x y hxy
      have hdiv : x.val / d = y.val / d := congrArg (fun p ↦ p.1.val) hxy
      have hmod : x.val % d = y.val % d := congrArg (fun p ↦ p.2.val) hxy
      exact Subtype.ext ((Ordinal.div_add_mod x.val d).symm.trans
        (by rw [hdiv, hmod, Ordinal.div_add_mod]))
    exact hf.countable

/- Global `Countable` instance on the concrete ordinal initial segment `Set.Iio (ω ^ 2)`;
`Countable` is a `Prop` class and the head type is concrete, so there is no diamond or search-loop
risk. -/
/-- The initial segment `Set.Iio (Ordinal.omega0 ^ (2 : Ordinal.{0}))` of ordinals below
$\omega^2$ is countable. -/
instance instCountableIioOmega0Sq :
    Countable (Set.Iio (Ordinal.omega0 ^ (2 : Ordinal.{0}))) := by
  simpa using countable_Iio_omega0_opow_nat 2

/- Global `Countable` instance on the concrete ordinal initial segment `Set.Iio (ω ^ ω)`;
`Countable` is a `Prop` class and the head type is concrete, so there is no diamond or search-loop
risk. -/
/-- The initial segment `Set.Iio ((Ordinal.omega0 : Ordinal.{0}) ^ (Ordinal.omega0 : Ordinal.{0}))`
of ordinals below $\omega^\omega$ is countable. -/
instance instCountableIioOmega0Opow :
    Countable (Set.Iio ((Ordinal.omega0 : Ordinal.{0}) ^ (Ordinal.omega0 : Ordinal.{0}))) := by
  have h_eq : Set.Iio ((Ordinal.omega0 : Ordinal.{0}) ^ (Ordinal.omega0 : Ordinal.{0})) =
      ⋃ n : ℕ, Set.Iio (Ordinal.omega0 ^ (n : Ordinal.{0})) := by
    ext β
    simp only [Set.mem_Iio, Set.mem_iUnion]
    have hnorm := Ordinal.isNormal_opow (Ordinal.one_lt_omega0.{0})
    have hbdd : BddAbove (Set.range (Nat.cast : ℕ → Ordinal.{0})) :=
      Ordinal.bddAbove_of_small
    have hsup : ((Ordinal.omega0 : Ordinal.{0}) ^ (Ordinal.omega0 : Ordinal.{0})) =
        ⨆ n : ℕ, Ordinal.omega0 ^ (n : Ordinal.{0}) := by
      have hmap := hnorm.leftOrdContinuous.map_ciSup hbdd
      rw [Ordinal.iSup_natCast] at hmap
      exact hmap
    rw [hsup, Ordinal.lt_iSup_iff]
  have h_cnt :
      (Set.Iio ((Ordinal.omega0 : Ordinal.{0}) ^ (Ordinal.omega0 : Ordinal.{0}))).Countable := by
    rw [h_eq]
    refine Set.countable_iUnion fun n ↦ ?_
    have := countable_Iio_omega0_opow_nat n
    exact Set.to_countable _
  exact h_cnt.to_subtype

end Ordinal

end OrdinalAndFiniteOrderRanks

section PosetRankLiftAndOmegaOneBounds

universe u v

namespace Ordinal

/-- Universe lifting commutes with the supremum of any bounded-above set of ordinals:
$\mathrm{lift}(\sup S) = \sup\{\mathrm{lift}(\xi) \mid \xi \in S\}$. -/
theorem lift_sSup {S : Set Ordinal.{u}} (hS : BddAbove S) :
    Ordinal.lift.{v} (sSup S) = sSup (Ordinal.lift.{v} '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact Ordinal.liftInitialSeg.isNormal.leftOrdContinuous.map_csSup hne hS

end Ordinal

namespace Order

/-- Universe lift commutes with `Order.posetRank`: lifting $\mathrm{rank}(A, \le)$ to a higher
universe equals the indexed supremum of the lifted successor element ranks. -/
theorem lift_posetRank (A : Type u) [Preorder A] [WellFoundedLT A] :
    Ordinal.lift.{v} (posetRank A) =
      ⨆ a : A, Ordinal.lift.{v} (Order.succ (WellFounded.rank (α := A) (· < ·) a)) :=
  TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small

/-- Additive-one form of `Order.lift_posetRank`:
$\mathrm{lift}(\mathrm{rank}(A, \le)) = \bigsqcup_{a \in A} (\mathrm{lift}(\mathrm{rank}(a)) + 1)$.
-/
theorem lift_posetRank_add_one (A : Type u) [Preorder A] [WellFoundedLT A] :
    Ordinal.lift.{v} (posetRank A) =
      ⨆ a : A, (Ordinal.lift.{v} (WellFounded.rank (α := A) (· < ·) a) + 1) := by
  rw [lift_posetRank]
  refine iSup_congr fun a ↦ ?_
  rw [Order.succ_eq_add_one, Ordinal.lift_add, Ordinal.lift_one]

/-- For any universe-lifted order-isomorphic copy $e : A \simeq_o B$ with $A : \mathrm{Type}\;u$
and $B : \mathrm{Type}\;(\max u\; v)$, element ranks satisfy
$\mathrm{rank}_{(B, \le)}(e(a)) = \mathrm{lift}(\mathrm{rank}_{(A, \le)}(a))$. -/
theorem rank_orderIso_lift {A : Type u} {B : Type (max u v)} [Preorder A] [Preorder B]
    [WellFoundedLT A] [WellFoundedLT B] (e : A ≃o B) (a : A) :
    WellFounded.rank (α := B) (· < ·) (e a) =
      Ordinal.lift.{v} (WellFounded.rank (α := A) (· < ·) a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [WellFounded.rank_eq (· < ·) (e a), WellFounded.rank_eq (· < ·) a,
      TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small]
    apply le_antisymm
    · rw [Ordinal.iSup_le_iff]
      rintro ⟨b, hb⟩
      have hba : e.symm b < a := e.lt_iff_lt.mp (by rwa [e.apply_symm_apply])
      calc Order.succ (WellFounded.rank (α := B) (· < ·) b)
          = Order.succ (WellFounded.rank (α := B) (· < ·) (e (e.symm b))) := by
              rw [e.apply_symm_apply]
        _ = Order.succ (Ordinal.lift.{v} (WellFounded.rank (α := A) (· < ·) (e.symm b))) := by
              rw [ih (e.symm b) hba]
        _ = Ordinal.lift.{v} (Order.succ (WellFounded.rank (α := A) (· < ·) (e.symm b))) := by
              rw [Order.succ_eq_add_one, Order.succ_eq_add_one, Ordinal.lift_add_one]
        _ ≤ ⨆ c : { c : A // c < a },
              Ordinal.lift.{v} (Order.succ (WellFounded.rank (α := A) (· < ·) c.val)) :=
              Ordinal.le_iSup
                (fun c : { c : A // c < a } ↦
                  Ordinal.lift.{v} (Order.succ (WellFounded.rank (α := A) (· < ·) c.val)))
                ⟨e.symm b, hba⟩
    · rw [Ordinal.iSup_le_iff]
      rintro ⟨c, hc⟩
      have hce : e c < e a := e.strictMono hc
      calc Ordinal.lift.{v} (Order.succ (WellFounded.rank (α := A) (· < ·) c))
          = Order.succ (Ordinal.lift.{v} (WellFounded.rank (α := A) (· < ·) c)) := by
              rw [Order.succ_eq_add_one, Order.succ_eq_add_one, Ordinal.lift_add_one]
        _ = Order.succ (WellFounded.rank (α := B) (· < ·) (e c)) := by rw [ih c hc]
        _ ≤ ⨆ b : { b : B // b < e a },
              Order.succ (WellFounded.rank (α := B) (· < ·) b.val) :=
              Ordinal.le_iSup
                (fun b : { b : B // b < e a } ↦
                  Order.succ (WellFounded.rank (α := B) (· < ·) b.val))
                ⟨e c, hce⟩

/-- For any universe-lifted order-isomorphic copy $e : A \simeq_o B$ with $A : \mathrm{Type}\;u$
and $B : \mathrm{Type}\;(\max u\; v)$, poset rank commutes with `Ordinal.lift`:
$\mathrm{rank}(B, \le) = \mathrm{lift}(\mathrm{rank}(A, \le))$. -/
theorem posetRank_orderIso_lift {A : Type u} {B : Type (max u v)} [Preorder A] [Preorder B]
    [WellFoundedLT A] [WellFoundedLT B] (e : A ≃o B) :
    posetRank B = Ordinal.lift.{v} (posetRank A) := by
  rw [lift_posetRank, posetRank_def]
  exact (e.toEquiv.iSup_congr fun a ↦ by
    change Order.succ (WellFounded.rank (α := B) (· < ·) (e a)) = _
    rw [rank_orderIso_lift e a, Order.succ_eq_add_one, Order.succ_eq_add_one,
      Ordinal.lift_add_one]).symm

/-- Element rank on `ULift.{v} A` equals `Ordinal.lift.{v}` of the element rank on $A$. -/
@[simp, grind =]
theorem rank_ulift {A : Type u} [Preorder A] [WellFoundedLT A] (a : A) :
    WellFounded.rank (α := ULift.{v} A) (· < ·) (ULift.up.{v} a) =
      Ordinal.lift.{v} (WellFounded.rank (α := A) (· < ·) a) :=
  rank_orderIso_lift { Equiv.ulift.symm with map_rel_iff' := Iff.rfl } a

/-- Poset rank of `ULift.{v} A` equals `Ordinal.lift.{v}` of `Order.posetRank A`. -/
@[simp, grind =]
theorem posetRank_ulift (A : Type u) [Preorder A] [WellFoundedLT A] :
    posetRank (ULift.{v} A) = Ordinal.lift.{v} (posetRank A) :=
  posetRank_orderIso_lift { Equiv.ulift.symm with map_rel_iff' := Iff.rfl }

variable {A : Type u} [Preorder A] [WellFoundedLT A]

/-- The element rank function on a well-founded preorder $(A, \le)$ is strictly bounded below
$\omega_1$ on `Set.univ` (`TauCeti.BoundedRankOn`) if and only if
$\mathrm{rank}(A, \le) < \omega_1$. -/
theorem boundedRankOn_rank_univ_iff :
    TauCeti.BoundedRankOn (WellFounded.rank (α := A) (· < ·)) Set.univ ↔
      posetRank A < Ordinal.omega.{u} 1 := by
  rw [TauCeti.boundedRankOn_iff]
  constructor
  · rintro ⟨β, hβ, hbound⟩
    exact (posetRank_le_iff.mpr fun a ↦ hbound a (Set.mem_univ a)).trans_lt hβ
  · intro h
    exact ⟨posetRank A, h, fun a _ ↦ rank_lt_posetRank a⟩

/-- The element rank function on a well-founded preorder $(A, \le)$ is unbounded below $\omega_1$
on `Set.univ` (`TauCeti.UnboundedRankOn`) if and only if $\omega_1 \le \mathrm{rank}(A, \le)$. -/
theorem unboundedRankOn_rank_univ_iff :
    TauCeti.UnboundedRankOn (WellFounded.rank (α := A) (· < ·)) Set.univ ↔
      Ordinal.omega.{u} 1 ≤ posetRank A := by
  rw [TauCeti.unboundedRankOn_iff_not_boundedRankOn, boundedRankOn_rank_univ_iff, not_lt]

/-- Every countable well-founded preorder $(A, \le)$ has ordinal poset rank strictly below
$\omega_1$. -/
theorem posetRank_lt_omega_one_of_countable [Countable A] :
    posetRank A < Ordinal.omega.{u} 1 := by
  have hrank (a : A) : WellFounded.rank (α := A) (· < ·) a < Ordinal.omega.{u} 1 := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      rw [WellFounded.rank_eq]
      exact Ordinal.iSup_lt_omega_one fun b ↦
        (Cardinal.isSuccLimit_omega 1).succ_lt (ih b.val b.property)
  rw [posetRank_def]
  exact Ordinal.iSup_lt_omega_one fun a ↦
    (Cardinal.isSuccLimit_omega 1).succ_lt (hrank a)

/-- On every countable well-founded preorder $(A, \le)$, the element rank function is strictly
bounded below $\omega_1$ (`TauCeti.BoundedRankOn`) on `Set.univ`. -/
theorem boundedRankOn_rank_univ_of_countable [Countable A] :
    TauCeti.BoundedRankOn (WellFounded.rank (α := A) (· < ·)) Set.univ :=
  boundedRankOn_rank_univ_iff.mpr posetRank_lt_omega_one_of_countable

end Order

end PosetRankLiftAndOmegaOneBounds

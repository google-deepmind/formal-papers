module

public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Extended Natural Vectors, Downward $\omega$-Ideals, and Threshold Instantiation

This module develops the order-theoretic calculus of extended natural vectors
$S \to \mathrm{WithTop}\,\mathbb{N}$ ($\mathbb{N}_\omega^S$), downward $\omega$-ideals in
$\mathbb{N}^S$ and $(\mathbb{N}^S) \times A$, and uniform and partial threshold instantiation:

1. **Extended natural vectors and bounded $\mathbb{N}_\omega$-configurations**: the canonical order
   embedding `Order.toOmegaVec : (S → ℕ) ↪o (S → WithTop ℕ)`, infinite and finite coordinate
   supports (`Order.topCoords`, `Order.finCoords`), $m$-bounded extended vectors
   (`Order.IsBoundedOmegaVec`), and the explicit coordinatewise equivalence
   `Order.boundedOmegaVecEquiv` onto `S → Fin (m + 2)` yielding exact cardinality
   $(m + 2)^{\lvert S \rvert}$ (`Order.natCard_subtype_isBoundedOmegaVec`,
   `Order.card_subtype_isBoundedOmegaVec`, `Order.card_boundedOmegaVecFinset`).
2. **Downward $\omega$-ideals and threshold instantiation**: downward $\omega$-ideals
   `Order.omegaIdeal` in $S \to \mathbb{N}$, extended downward $\omega$-ideals
   `Order.extendedOmegaIdeal` in $S \to \mathrm{WithTop}\,\mathbb{N}$, fibered ideals
   `Order.fiberedOmegaIdeal` and `Order.fiberedExtendedOmegaIdeal`, lower-set, nonemptiness,
   directedness, intersection, pullback, and order-reflecting inclusion and equality theorems,
   uniform and partial threshold instantiation (`Order.instantiateTop`, `Order.instantiateTopOn`,
   `Order.maxFinCoord`), single-threshold inclusion testing at `Order.maxFinCoord v₂ + 1`, and
   join-irreducibility of $\omega$-ideals under finite unions.

## Main declarations

- `Order.toOmegaVec`, `Order.topCoords`, `Order.finCoords`: canonical order embedding of `S → ℕ`
  into `S → WithTop ℕ` and coordinate supports of `⊤` and finite entries.
- `Order.IsBoundedOmegaVec`, `Order.boundedWithTopEquivFin`, `Order.boundedOmegaVecEquiv`,
  `Order.natCard_subtype_isBoundedOmegaVec`, `Order.fintypeBoundedOmegaVec`,
  `Order.boundedOmegaVecFinset`: $\{0, \dots, m, \omega\}$-vectors, canonical bijection with
  `S → Fin (m + 2)`, and exact finite enumeration of cardinality `(m + 2) ^ Nat.card S` /
  `(m + 2) ^ Fintype.card S`.
- `Order.omegaIdeal`, `Order.extendedOmegaIdeal`, `Order.fiberedOmegaIdeal`,
  `Order.fiberedExtendedOmegaIdeal`: downward $\omega$-ideals in `S → ℕ` and `S → WithTop ℕ`,
  together with their $A$-fibered counterparts.
- `Order.instantiateTop`, `Order.instantiateTopOn`, `Order.maxFinCoord`: uniform and
  subset-restricted instantiation of `⊤`-coordinates and maximum finite coordinate bound.
- `Order.omegaIdeal_subset_omegaIdeal_iff`, `Order.le_iff_instantiateTop_maxFinCoord_succ_mem`,
  `Order.omegaIdeal_subset_iff_instantiateTop_maxFinCoord_succ_mem`,
  `Order.omegaIdeal_eq_iUnion_Iic_instantiateTop`, `Order.omegaIdeal_subset_biUnion_iff`:
  order-reflection, single-threshold characterization, principal-cone exhaustion, and
  join-irreducibility of downward $\omega$-ideals.

## References

* Haoran Zhu, *The k-aggregation Closure for Covering Sets*, arXiv:1911.12943 (2019) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

section ExtendedOmegaVectors

variable {S : Type*}

/-- Canonical order embedding of $S \to \mathbb{N}$ into $S \to \mathrm{WithTop}\,\mathbb{N}$. -/
def toOmegaVec : (S → ℕ) ↪o (S → WithTop ℕ) where
  toFun w s := (w s : WithTop ℕ)
  inj' _ _ h := funext fun s ↦ WithTop.coe_inj.mp (congr_fun h s)
  map_rel_iff' := forall_congr' fun _ ↦ WithTop.coe_le_coe

/-- Definitional equation for `Order.toOmegaVec` as coordinatewise coercion to `WithTop ℕ`. -/
lemma toOmegaVec_def (w : S → ℕ) : toOmegaVec w = fun s ↦ (w s : WithTop ℕ) := rfl

/-- Coordinate evaluation of `Order.toOmegaVec w` at $s \in S$. -/
@[simp, grind =]
lemma toOmegaVec_apply (w : S → ℕ) (s : S) : toOmegaVec w s = (w s : WithTop ℕ) := rfl

/-- The canonical embedding `Order.toOmegaVec` is injective. -/
lemma toOmegaVec_injective : Function.Injective (toOmegaVec (S := S)) := toOmegaVec.injective

/-- The canonical embedding `Order.toOmegaVec` maps the zero vector to $0$. -/
@[simp, grind =]
lemma toOmegaVec_zero : toOmegaVec (0 : S → ℕ) = 0 := by ext; rfl

/-- The canonical embedding `Order.toOmegaVec` preserves binary coordinatewise meet $\sqcap$. -/
@[simp, grind =]
lemma toOmegaVec_inf (w₁ w₂ : S → ℕ) :
    toOmegaVec (w₁ ⊓ w₂) = toOmegaVec w₁ ⊓ toOmegaVec w₂ :=
  funext fun s ↦ WithTop.coe_inf (w₁ s) (w₂ s)

/-- The canonical embedding `Order.toOmegaVec` preserves binary coordinatewise join $\sqcup$. -/
@[simp, grind =]
lemma toOmegaVec_sup (w₁ w₂ : S → ℕ) :
    toOmegaVec (w₁ ⊔ w₂) = toOmegaVec w₁ ⊔ toOmegaVec w₂ :=
  funext fun s ↦ WithTop.coe_sup (w₁ s) (w₂ s)

/-- The set of coordinates at which $v : S \to \mathrm{WithTop}\,\mathbb{N}$ equals $\top$. -/
def topCoords (v : S → WithTop ℕ) : Set S := {s : S | v s = ⊤}

/-- Definitional equation for the infinite coordinate support `Order.topCoords v`. -/
lemma topCoords_def (v : S → WithTop ℕ) : topCoords v = {s : S | v s = ⊤} := rfl

/-- Membership characterization for the infinite coordinate support `Order.topCoords v`. -/
@[simp, grind =]
lemma mem_topCoords_iff {v : S → WithTop ℕ} {s : S} : s ∈ topCoords v ↔ v s = ⊤ := Iff.rfl

/-- The set of coordinates at which $v : S \to \mathrm{WithTop}\,\mathbb{N}$ is finite. -/
def finCoords (v : S → WithTop ℕ) : Set S := {s : S | v s ≠ ⊤}

/-- Definitional equation for the finite coordinate support `Order.finCoords v`. -/
lemma finCoords_def (v : S → WithTop ℕ) : finCoords v = {s : S | v s ≠ ⊤} := rfl

/-- Membership characterization for the finite coordinate support `Order.finCoords v`. -/
@[simp, grind =]
lemma mem_finCoords_iff {v : S → WithTop ℕ} {s : S} : s ∈ finCoords v ↔ v s ≠ ⊤ := Iff.rfl

/-- The complement of `Order.topCoords v` is `Order.finCoords v`. -/
@[simp, grind =]
lemma compl_topCoords (v : S → WithTop ℕ) : (topCoords v)ᶜ = finCoords v := rfl

/-- The complement of `Order.finCoords v` is `Order.topCoords v`. -/
@[simp, grind =]
lemma compl_finCoords (v : S → WithTop ℕ) : (finCoords v)ᶜ = topCoords v := by ext; simp

/-- The infinite and finite coordinate supports of $v$ are disjoint. -/
lemma disjoint_topCoords_finCoords (v : S → WithTop ℕ) : Disjoint (topCoords v) (finCoords v) :=
  Set.disjoint_left.mpr fun _ htop hfin ↦ hfin htop

/-- Every coerced finitary vector `Order.toOmegaVec w` has empty infinite coordinate support. -/
@[simp, grind =]
lemma topCoords_toOmegaVec (w : S → ℕ) : topCoords (toOmegaVec w) = ∅ := by ext; simp

/-- Every coerced finitary vector `Order.toOmegaVec w` has full finite coordinate support. -/
@[simp, grind =]
lemma finCoords_toOmegaVec (w : S → ℕ) : finCoords (toOmegaVec w) = Set.univ := by ext; simp

/-- The top extended vector $\top$ has full infinite coordinate support. -/
@[simp, grind =]
lemma topCoords_top : topCoords (⊤ : S → WithTop ℕ) = Set.univ := by ext; simp

/-- The top extended vector $\top$ has empty finite coordinate support. -/
@[simp, grind =]
lemma finCoords_top : finCoords (⊤ : S → WithTop ℕ) = ∅ := by ext; simp

/-- Infinite coordinate support commutes with binary coordinatewise meet $\sqcap$. -/
@[simp, grind =]
lemma topCoords_inf (v₁ v₂ : S → WithTop ℕ) :
    topCoords (v₁ ⊓ v₂) = topCoords v₁ ∩ topCoords v₂ := by
  ext s; simp only [mem_topCoords_iff, Pi.inf_apply, inf_eq_top_iff, Set.mem_inter_iff]

/-- Infinite coordinate support commutes with binary coordinatewise join $\sqcup$. -/
@[simp, grind =]
lemma topCoords_sup (v₁ v₂ : S → WithTop ℕ) :
    topCoords (v₁ ⊔ v₂) = topCoords v₁ ∪ topCoords v₂ :=
  Set.ext fun _ ↦ max_eq_top

/-- An extended vector $v$ is $m$-bounded if every coordinate is $\top$ or at most $m$. -/
def IsBoundedOmegaVec (m : ℕ) (v : S → WithTop ℕ) : Prop :=
  ∀ s : S, v s = ⊤ ∨ v s ≤ (m : WithTop ℕ)

/-- Coordinatewise characterization of `Order.IsBoundedOmegaVec m v`. -/
@[simp, grind =]
lemma isBoundedOmegaVec_iff {m : ℕ} {v : S → WithTop ℕ} :
    IsBoundedOmegaVec m v ↔ ∀ s : S, v s = ⊤ ∨ v s ≤ (m : WithTop ℕ) := Iff.rfl

/-- Monotonicity of `Order.IsBoundedOmegaVec m v` in the finite coordinate bound $m$. -/
lemma IsBoundedOmegaVec.mono {m₁ m₂ : ℕ} {v : S → WithTop ℕ} (hm : m₁ ≤ m₂)
    (hv : IsBoundedOmegaVec m₁ v) : IsBoundedOmegaVec m₂ v :=
  fun s ↦ (hv s).imp_right fun hle ↦ hle.trans (WithTop.coe_le_coe.mpr hm)

/-- The zero extended vector is $m$-bounded for every $m \in \mathbb{N}$. -/
lemma isBoundedOmegaVec_zero (m : ℕ) : IsBoundedOmegaVec m (0 : S → WithTop ℕ) :=
  fun _ ↦ Or.inr zero_le

/-- The all-$\top$ extended vector is $m$-bounded for every $m \in \mathbb{N}$. -/
lemma isBoundedOmegaVec_top (m : ℕ) : IsBoundedOmegaVec m (⊤ : S → WithTop ℕ) :=
  fun _ ↦ Or.inl rfl

/-- $m$-bounded extended vectors are closed under binary coordinatewise meet $\sqcap$. -/
lemma IsBoundedOmegaVec.inf {m : ℕ} {v₁ v₂ : S → WithTop ℕ}
    (hv₁ : IsBoundedOmegaVec m v₁) (hv₂ : IsBoundedOmegaVec m v₂) :
    IsBoundedOmegaVec m (v₁ ⊓ v₂) :=
  fun s ↦ (hv₁ s).elim (fun h₁ ↦ by simpa [h₁] using hv₂ s) (fun h₁ ↦ Or.inr (inf_le_of_left_le h₁))

/-- $m$-bounded extended vectors are closed under binary coordinatewise join $\sqcup$. -/
lemma IsBoundedOmegaVec.sup {m : ℕ} {v₁ v₂ : S → WithTop ℕ}
    (hv₁ : IsBoundedOmegaVec m v₁) (hv₂ : IsBoundedOmegaVec m v₂) :
    IsBoundedOmegaVec m (v₁ ⊔ v₂) :=
  fun s ↦ (hv₁ s).elim (fun h₁ ↦ Or.inl (max_eq_top.mpr (Or.inl h₁))) fun h₁ ↦
    (hv₂ s).elim (fun h₂ ↦ Or.inl (max_eq_top.mpr (Or.inr h₂))) (fun h₂ ↦ Or.inr (sup_le h₁ h₂))

/-- Non-vacuity witness: $(1, \top)$ on `Fin 2` is $1$-bounded with finite and $\top$ entries. -/
theorem exists_nontrivial_isBoundedOmegaVec :
    ∃ v : Fin 2 → WithTop ℕ, Nontrivial (Fin 2) ∧ v 0 ≠ ⊤ ∧ v 1 = ⊤ ∧ IsBoundedOmegaVec 1 v := by
  refine ⟨fun i ↦ if i = 0 then ((1 : ℕ) : WithTop ℕ) else ⊤, inferInstance, by simp, rfl,
    fun i ↦ ?_⟩
  by_cases hi : i = 0 <;> simp [hi]

/-- Non-tautology witness: the vector $(2, \top)$ on `Fin 2` is not $1$-bounded. -/
theorem exists_nontrivial_not_isBoundedOmegaVec :
    ∃ v : Fin 2 → WithTop ℕ, Nontrivial (Fin 2) ∧ ¬ IsBoundedOmegaVec 1 v := by
  refine ⟨fun i ↦ if i = 0 then ((2 : ℕ) : WithTop ℕ) else ⊤, inferInstance, fun h ↦ ?_⟩
  rcases h 0 with htop | hle
  · exact WithTop.coe_ne_top htop
  · exact absurd (WithTop.coe_le_coe.mp hle) (by decide)

/-- Canonical bijection between $\{x : \mathrm{WithTop}\,\mathbb{N} \mid x = \top \lor x \le m\}$
and $\mathrm{Fin}\,(m + 2)$. -/
def boundedWithTopEquivFin (m : ℕ) :
    {x : WithTop ℕ // x = ⊤ ∨ x ≤ (m : WithTop ℕ)} ≃ Fin (m + 2) where
  toFun := fun ⟨x, hx⟩ ↦ ⟨x.untopD (m + 1),
    hx.elim (fun htop ↦ htop ▸ Nat.lt_succ_self (m + 1))
      (fun hle ↦ Nat.lt_succ_of_le (Nat.le_succ_of_le (WithTop.untopD_le hle)))⟩
  invFun i := ⟨if (i : ℕ) ≤ m then ((i : ℕ) : WithTop ℕ) else ⊤, by
    by_cases hi : (i : ℕ) ≤ m <;> simp [hi]⟩
  left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
    induction x with
    | top => exact ite_eq_right (Nat.not_succ_le_self m)
    | coe k =>
      have hk : k ≤ m := hx.elim (fun h ↦ absurd h WithTop.coe_ne_top) WithTop.coe_le_coe.mp
      exact ite_eq_left hk
  right_inv i := Fin.ext <| by
    dsimp only
    by_cases hi : (i : ℕ) ≤ m
    · rw [ite_eq_left hi]; rfl
    · rw [ite_eq_right hi, WithTop.untopD_top]; omega

/-- Definitional equation for the forward map of `Order.boundedWithTopEquivFin m`. -/
lemma boundedWithTopEquivFin_def (m : ℕ)
    (x : {x : WithTop ℕ // x = ⊤ ∨ x ≤ (m : WithTop ℕ)}) :
    boundedWithTopEquivFin m x =
      ⟨x.val.untopD (m + 1), x.property.elim
        (fun htop ↦ (congrArg (·.untopD (m + 1)) htop).symm ▸ Nat.lt_succ_self (m + 1))
        (fun hle ↦ Nat.lt_succ_of_le (Nat.le_succ_of_le (WithTop.untopD_le hle)))⟩ := rfl

/-- The underlying `ℕ`-value of `Order.boundedWithTopEquivFin m x` is `x.1.untopD (m + 1)`. -/
@[simp, grind =]
lemma val_boundedWithTopEquivFin_apply (m : ℕ)
    (x : {x : WithTop ℕ // x = ⊤ ∨ x ≤ (m : WithTop ℕ)}) :
    ((boundedWithTopEquivFin m x : Fin (m + 2)) : ℕ) = x.val.untopD (m + 1) := rfl

/-- The inverse of `Order.boundedWithTopEquivFin m` maps $i \le m$ to $i$ and $m + 1$ to $\top$. -/
@[simp, grind =]
lemma val_boundedWithTopEquivFin_symm_apply (m : ℕ) (i : Fin (m + 2)) :
    ((boundedWithTopEquivFin m).symm i : WithTop ℕ) =
      if (i : ℕ) ≤ m then ((i : ℕ) : WithTop ℕ) else ⊤ := rfl

variable (S) in
/-- Canonical coordinatewise bijection between $m$-bounded extended vectors and
$S \to \mathrm{Fin}\,(m + 2)$. -/
def boundedOmegaVecEquiv (m : ℕ) :
    {v : S → WithTop ℕ // IsBoundedOmegaVec m v} ≃ (S → Fin (m + 2)) where
  toFun v s := boundedWithTopEquivFin m ⟨v.val s, v.property s⟩
  invFun f := ⟨fun s ↦ ((boundedWithTopEquivFin m).symm (f s)).val,
    fun s ↦ ((boundedWithTopEquivFin m).symm (f s)).property⟩
  left_inv v := Subtype.ext <| funext fun s ↦
    congrArg Subtype.val ((boundedWithTopEquivFin m).left_inv ⟨v.val s, v.property s⟩)
  right_inv f := funext fun s ↦ (boundedWithTopEquivFin m).right_inv (f s)

/-- Definitional equation for the forward map of `Order.boundedOmegaVecEquiv S m`. -/
lemma boundedOmegaVecEquiv_def (m : ℕ)
    (v : {v : S → WithTop ℕ // IsBoundedOmegaVec m v}) :
    boundedOmegaVecEquiv S m v = fun s ↦ boundedWithTopEquivFin m ⟨v.val s, v.property s⟩ := rfl

/-- The `ℕ`-value of `Order.boundedOmegaVecEquiv S m v s` is `(v.1 s).untopD (m + 1)`. -/
@[simp, grind =]
lemma val_boundedOmegaVecEquiv_apply (m : ℕ)
    (v : {v : S → WithTop ℕ // IsBoundedOmegaVec m v}) (s : S) :
    ((boundedOmegaVecEquiv S m v s : Fin (m + 2)) : ℕ) = (v.val s).untopD (m + 1) := rfl

/-- Coordinate evaluation of the inverse `(Order.boundedOmegaVecEquiv S m).symm f` at $s$. -/
@[simp, grind =]
lemma val_boundedOmegaVecEquiv_symm_apply (m : ℕ) (f : S → Fin (m + 2)) (s : S) :
    ((boundedOmegaVecEquiv S m).symm f).val s =
      if (f s : ℕ) ≤ m then ((f s : ℕ) : WithTop ℕ) else ⊤ := rfl

/-- On a finite index type $S$, the set of $m$-bounded extended vectors is finite. -/
theorem finite_setOf_isBoundedOmegaVec [Finite S] (m : ℕ) :
    {v : S → WithTop ℕ | IsBoundedOmegaVec m v}.Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv (S → Fin (m + 2)) (boundedOmegaVecEquiv S m).symm)

variable (S) in
/-- On a finite type $S$, the $m$-bounded extended vectors have `Nat.card` $(m + 2)^{|S|}$. -/
theorem natCard_subtype_isBoundedOmegaVec [Finite S] (m : ℕ) :
    Nat.card {v : S → WithTop ℕ // IsBoundedOmegaVec m v} = (m + 2) ^ Nat.card S := by
  rw [Nat.card_congr (boundedOmegaVecEquiv S m), Nat.card_fun, Nat.card_fin]

variable (S) in
/-- Canonical `Fintype` structure on $m$-bounded extended vectors for `[Fintype S]`. -/
@[instance_reducible]
noncomputable def fintypeBoundedOmegaVec [Fintype S] (m : ℕ) :
    Fintype {v : S → WithTop ℕ // IsBoundedOmegaVec m v} := by
  classical exact Fintype.ofEquiv (S → Fin (m + 2)) (boundedOmegaVecEquiv S m).symm

variable (S) in
/-- Definitional equation for the canonical `Fintype` instance `Order.fintypeBoundedOmegaVec`. -/
lemma fintypeBoundedOmegaVec_def [Fintype S] (m : ℕ) :
    fintypeBoundedOmegaVec S m =
      (by classical exact Fintype.ofEquiv (S → Fin (m + 2)) (boundedOmegaVecEquiv S m).symm) :=
  Subsingleton.elim _ _

variable (S) in
/-- On `[Fintype S]`, the subtype of $m$-bounded extended vectors has card $(m + 2)^{|S|}$. -/
theorem card_subtype_isBoundedOmegaVec [Fintype S] (m : ℕ) :
    @Fintype.card {v : S → WithTop ℕ // IsBoundedOmegaVec m v} (fintypeBoundedOmegaVec S m) =
      (m + 2) ^ Fintype.card S := by
  let _ : Fintype {v : S → WithTop ℕ // IsBoundedOmegaVec m v} := fintypeBoundedOmegaVec S m
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  exact natCard_subtype_isBoundedOmegaVec S m

variable (S) in
/-- Explicit `Finset` of all $m$-bounded extended vectors on `[Fintype S]`. -/
noncomputable def boundedOmegaVecFinset [Fintype S] (m : ℕ) : Finset (S → WithTop ℕ) := by
  classical
  exact (Finset.univ : Finset (S → Fin (m + 2))).map
    ⟨fun f ↦ ((boundedOmegaVecEquiv S m).symm f).val,
      fun _ _ h ↦ (boundedOmegaVecEquiv S m).symm.injective (Subtype.ext h)⟩

variable (S) in
/-- Definitional equation for the `Finset` enumeration `Order.boundedOmegaVecFinset S m`. -/
lemma boundedOmegaVecFinset_def [Fintype S] (m : ℕ) :
    boundedOmegaVecFinset S m =
      @Finset.map _ _ ⟨fun f ↦ ((boundedOmegaVecEquiv S m).symm f).val,
        fun _ _ h ↦ (boundedOmegaVecEquiv S m).symm.injective (Subtype.ext h)⟩
        (@Finset.univ (S → Fin (m + 2)) (by classical infer_instance)) := by
  classical ext v; simp [boundedOmegaVecFinset]

/-- Membership in `Order.boundedOmegaVecFinset S m` is equivalent to `Order.IsBoundedOmegaVec`. -/
@[simp, grind =]
lemma mem_boundedOmegaVecFinset_iff [Fintype S] {m : ℕ} {v : S → WithTop ℕ} :
    v ∈ boundedOmegaVecFinset S m ↔ IsBoundedOmegaVec m v := by
  classical
  simp only [boundedOmegaVecFinset, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun ⟨f, hf⟩ ↦ hf ▸ ((boundedOmegaVecEquiv S m).symm f).property,
    fun hv ↦ ⟨boundedOmegaVecEquiv S m ⟨v, hv⟩,
      congrArg Subtype.val ((boundedOmegaVecEquiv S m).left_inv ⟨v, hv⟩)⟩⟩

variable (S) in
/-- The `Finset` of $m$-bounded extended vectors on $S$ has cardinality $(m + 2)^{|S|}$. -/
theorem card_boundedOmegaVecFinset [Fintype S] (m : ℕ) :
    (boundedOmegaVecFinset S m).card = (m + 2) ^ Fintype.card S := by
  classical
  simp only [boundedOmegaVecFinset, Finset.card_map, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]

end ExtendedOmegaVectors

section OmegaIdealsAndInstantiation

variable {S A : Type*}

/-- Downward $\omega$-ideal in $S \to \mathbb{N}$ generated by $v$. -/
def omegaIdeal (v : S → WithTop ℕ) : Set (S → ℕ) :=
  {w : S → ℕ | ∀ s : S, (w s : WithTop ℕ) ≤ v s}

/-- Definitional equation for the downward $\omega$-ideal `Order.omegaIdeal v`. -/
lemma omegaIdeal_def (v : S → WithTop ℕ) :
    omegaIdeal v = {w : S → ℕ | ∀ s : S, (w s : WithTop ℕ) ≤ v s} := rfl

/-- Coordinatewise membership characterization for `Order.omegaIdeal v`. -/
@[simp, grind =]
lemma mem_omegaIdeal_iff {v : S → WithTop ℕ} {w : S → ℕ} :
    w ∈ omegaIdeal v ↔ ∀ s : S, (w s : WithTop ℕ) ≤ v s := Iff.rfl

/-- Membership in `Order.omegaIdeal v` is equivalent to `Order.toOmegaVec w ≤ v`. -/
lemma mem_omegaIdeal_iff_toOmegaVec_le {v : S → WithTop ℕ} {w : S → ℕ} :
    w ∈ omegaIdeal v ↔ toOmegaVec w ≤ v := Iff.rfl

/-- Every downward $\omega$-ideal `Order.omegaIdeal v` is a lower set in $S \to \mathbb{N}$. -/
theorem isLowerSet_omegaIdeal (v : S → WithTop ℕ) : IsLowerSet (omegaIdeal v) :=
  fun _ _ hle hw₂ s ↦ (WithTop.coe_le_coe.mpr (hle s)).trans (hw₂ s)

/-- The zero finitary vector belongs to every downward $\omega$-ideal `Order.omegaIdeal v`. -/
lemma zero_mem_omegaIdeal (v : S → WithTop ℕ) : (0 : S → ℕ) ∈ omegaIdeal v :=
  fun _ ↦ zero_le

/-- Every downward $\omega$-ideal `Order.omegaIdeal v` is nonempty. -/
lemma omegaIdeal_nonempty (v : S → WithTop ℕ) : (omegaIdeal v).Nonempty :=
  ⟨0, zero_mem_omegaIdeal v⟩

/-- Downward $\omega$-ideals are closed under binary coordinatewise join $\sqcup$. -/
lemma sup_mem_omegaIdeal {v : S → WithTop ℕ} {w₁ w₂ : S → ℕ}
    (hw₁ : w₁ ∈ omegaIdeal v) (hw₂ : w₂ ∈ omegaIdeal v) :
    w₁ ⊔ w₂ ∈ omegaIdeal v := by
  rw [mem_omegaIdeal_iff_toOmegaVec_le, toOmegaVec_sup]
  exact sup_le hw₁ hw₂

/-- Binary meet with any $w_2 : S \to \mathbb{N}$ preserves membership in `Order.omegaIdeal v`. -/
lemma inf_mem_omegaIdeal_left {v : S → WithTop ℕ} {w₁ : S → ℕ}
    (hw₁ : w₁ ∈ omegaIdeal v) (w₂ : S → ℕ) :
    w₁ ⊓ w₂ ∈ omegaIdeal v :=
  isLowerSet_omegaIdeal v inf_le_left hw₁

/-- Left binary meet with any $w_1 : S \to \mathbb{N}$ preserves `Order.omegaIdeal v`. -/
lemma inf_mem_omegaIdeal_right {v : S → WithTop ℕ} (w₁ : S → ℕ) {w₂ : S → ℕ}
    (hw₂ : w₂ ∈ omegaIdeal v) :
    w₁ ⊓ w₂ ∈ omegaIdeal v :=
  isLowerSet_omegaIdeal v inf_le_right hw₂

/-- Every downward $\omega$-ideal `Order.omegaIdeal v` is upward-directed under $\le$. -/
theorem directedOn_omegaIdeal (v : S → WithTop ℕ) : DirectedOn (· ≤ ·) (omegaIdeal v) :=
  fun _ hw₁ _ hw₂ ↦ ⟨_, sup_mem_omegaIdeal hw₁ hw₂, le_sup_left, le_sup_right⟩

/-- The downward $\omega$-ideal of the all-$\top$ extended vector is `Set.univ`. -/
@[simp, grind =]
lemma omegaIdeal_top : omegaIdeal (⊤ : S → WithTop ℕ) = Set.univ := by ext; simp

/-- The downward $\omega$-ideal of a coerced vector `Order.toOmegaVec u` is `Set.Iic u`. -/
@[simp, grind =]
lemma omegaIdeal_toOmegaVec (u : S → ℕ) : omegaIdeal (toOmegaVec u) = Set.Iic u :=
  Set.ext fun _ ↦ forall_congr' fun _ ↦ WithTop.coe_le_coe

/-- Binary intersection of downward $\omega$-ideals corresponds to coordinatewise meet $\sqcap$. -/
@[simp, grind =]
theorem omegaIdeal_inf (v₁ v₂ : S → WithTop ℕ) :
    omegaIdeal (v₁ ⊓ v₂) = omegaIdeal v₁ ∩ omegaIdeal v₂ := by
  ext w
  simp only [mem_omegaIdeal_iff, Pi.inf_apply, le_inf_iff, Set.mem_inter_iff, forall_and]

/-- Inclusion of downward $\omega$-ideals reflects and preserves the coordinatewise order. -/
@[simp, grind =]
theorem omegaIdeal_subset_omegaIdeal_iff {v₁ v₂ : S → WithTop ℕ} :
    omegaIdeal v₁ ⊆ omegaIdeal v₂ ↔ v₁ ≤ v₂ := by
  refine ⟨fun hsub s ↦ ?_, fun hle _ hw s ↦ (hw s).trans (hle s)⟩
  induction hv₂ : v₂ s with
  | top => exact le_top
  | coe m =>
    have hw : (fun s' ↦ (v₁ s').untopD (m + 1)) ∈ omegaIdeal v₁ :=
      fun s' ↦ WithTop.coe_untopD_le (v₁ s') (m + 1)
    have hm : (v₁ s).untopD (m + 1) ≤ m := WithTop.coe_le_coe.mp (hv₂ ▸ hsub hw s)
    induction hv₁ : v₁ s with
    | top => rw [hv₁, WithTop.untopD_top] at hm; omega
    | coe k => rw [hv₁] at hm; exact WithTop.coe_le_coe.mpr hm

/-- The map `Order.omegaIdeal` is injective on $S \to \mathrm{WithTop}\,\mathbb{N}$. -/
lemma omegaIdeal_injective : Function.Injective (omegaIdeal (S := S)) :=
  fun _ _ h ↦ le_antisymm (omegaIdeal_subset_omegaIdeal_iff.mp h.subset)
    (omegaIdeal_subset_omegaIdeal_iff.mp h.superset)

/-- Two downward $\omega$-ideals are equal if and only if their generating vectors are equal. -/
@[simp, grind =]
lemma omegaIdeal_eq_omegaIdeal_iff {v₁ v₂ : S → WithTop ℕ} :
    omegaIdeal v₁ = omegaIdeal v₂ ↔ v₁ = v₂ :=
  omegaIdeal_injective.eq_iff

/-- Non-vacuity witness: $(1, 5) \ne 0$ belongs to `Order.omegaIdeal` of $(1, \top)$ on `Fin 2`. -/
theorem exists_nontrivial_mem_omegaIdeal :
    ∃ (v : Fin 2 → WithTop ℕ) (w : Fin 2 → ℕ),
      Nontrivial (Fin 2) ∧ v 0 ≠ ⊤ ∧ v 1 = ⊤ ∧ w ≠ 0 ∧ w ∈ omegaIdeal v := by
  refine ⟨fun i ↦ if i = 0 then ((1 : ℕ) : WithTop ℕ) else ⊤,
    fun i ↦ if i = 0 then 1 else 5, inferInstance, by simp, rfl, ?_, fun i ↦ ?_⟩
  · intro h0
    have h1 : (if (1 : Fin 2) = 0 then (1 : ℕ) else 5) = 0 := congr_fun h0 1
    revert h1; decide
  · by_cases hi : i = 0 <;> simp [hi]

/-- Non-tautology witness: $(2, 0)$ is not in `Order.omegaIdeal` of $(1, \top)$ on `Fin 2`. -/
theorem exists_nontrivial_notMem_omegaIdeal :
    ∃ (v : Fin 2 → WithTop ℕ) (w : Fin 2 → ℕ),
      Nontrivial (Fin 2) ∧ w ∉ omegaIdeal v := by
  refine ⟨fun i ↦ if i = 0 then ((1 : ℕ) : WithTop ℕ) else ⊤,
    fun i ↦ if i = 0 then 2 else 0, inferInstance, fun hw ↦ ?_⟩
  exact absurd (WithTop.coe_le_coe.mp (hw 0)) (by decide)

/-- Fibered downward $\omega$-ideal in $(S \to \mathbb{N}) \times A$ generated by $p = (v, a)$. -/
def fiberedOmegaIdeal (p : (S → WithTop ℕ) × A) : Set ((S → ℕ) × A) :=
  {q : (S → ℕ) × A | q.2 = p.2 ∧ q.1 ∈ omegaIdeal p.1}

/-- Definitional equation for the fibered downward $\omega$-ideal `Order.fiberedOmegaIdeal p`. -/
lemma fiberedOmegaIdeal_def (p : (S → WithTop ℕ) × A) :
    fiberedOmegaIdeal p = {q : (S → ℕ) × A | q.2 = p.2 ∧ q.1 ∈ omegaIdeal p.1} := rfl

/-- Coordinatewise membership characterization for `Order.fiberedOmegaIdeal p`. -/
@[simp, grind =]
lemma mem_fiberedOmegaIdeal_iff {p : (S → WithTop ℕ) × A} {q : (S → ℕ) × A} :
    q ∈ fiberedOmegaIdeal p ↔ q.2 = p.2 ∧ ∀ s : S, (q.1 s : WithTop ℕ) ≤ p.1 s := Iff.rfl

/-- Characterization of `Order.fiberedOmegaIdeal p` in terms of `Order.omegaIdeal p.1`. -/
lemma mem_fiberedOmegaIdeal_iff_mem_omegaIdeal {p : (S → WithTop ℕ) × A} {q : (S → ℕ) × A} :
    q ∈ fiberedOmegaIdeal p ↔ q.2 = p.2 ∧ q.1 ∈ omegaIdeal p.1 := Iff.rfl

/-- Every fibered downward $\omega$-ideal contains the zero-vector pair `(0, a)` in its fiber. -/
lemma zero_prod_mem_fiberedOmegaIdeal (v : S → WithTop ℕ) (a : A) :
    ((0 : S → ℕ), a) ∈ fiberedOmegaIdeal (v, a) :=
  ⟨rfl, zero_mem_omegaIdeal v⟩

/-- Every fibered downward $\omega$-ideal is nonempty. -/
lemma fiberedOmegaIdeal_nonempty (p : (S → WithTop ℕ) × A) :
    (fiberedOmegaIdeal p).Nonempty :=
  ⟨(0, p.2), zero_prod_mem_fiberedOmegaIdeal p.1 p.2⟩

/-- Inclusion of fibered downward $\omega$-ideals holds iff labels agree and vectors are ordered. -/
@[simp, grind =]
lemma fiberedOmegaIdeal_subset_fiberedOmegaIdeal_iff {p₁ p₂ : (S → WithTop ℕ) × A} :
    fiberedOmegaIdeal p₁ ⊆ fiberedOmegaIdeal p₂ ↔ p₁.2 = p₂.2 ∧ p₁.1 ≤ p₂.1 := by
  refine ⟨fun h ↦ ⟨(h (zero_prod_mem_fiberedOmegaIdeal p₁.1 p₁.2)).1,
    omegaIdeal_subset_omegaIdeal_iff.mp fun w hw ↦ (@h (w, p₁.2) ⟨rfl, hw⟩).2⟩,
    fun ⟨heq, hle⟩ q hq ↦ ⟨hq.1.trans heq, omegaIdeal_subset_omegaIdeal_iff.mpr hle hq.2⟩⟩

/-- The map `Order.fiberedOmegaIdeal` is injective. -/
lemma fiberedOmegaIdeal_injective :
    Function.Injective (fiberedOmegaIdeal (S := S) (A := A)) := by
  intro p₁ p₂ h
  obtain ⟨h2, h12⟩ := fiberedOmegaIdeal_subset_fiberedOmegaIdeal_iff.mp h.subset
  obtain ⟨_, h21⟩ := fiberedOmegaIdeal_subset_fiberedOmegaIdeal_iff.mp h.superset
  exact Prod.ext (le_antisymm h12 h21) h2

/-- Equality of fibered downward $\omega$-ideals reflects and preserves generator equality. -/
@[simp, grind =]
lemma fiberedOmegaIdeal_eq_fiberedOmegaIdeal_iff {p₁ p₂ : (S → WithTop ℕ) × A} :
    fiberedOmegaIdeal p₁ = fiberedOmegaIdeal p₂ ↔ p₁ = p₂ :=
  fiberedOmegaIdeal_injective.eq_iff

/-- Extended downward $\omega$-ideal in $S \to \mathrm{WithTop}\,\mathbb{N}$ generated by $v$. -/
def extendedOmegaIdeal (v : S → WithTop ℕ) : Set (S → WithTop ℕ) :=
  {u : S → WithTop ℕ | ∀ s : S, u s ≤ v s}

/-- Definitional equation for the extended downward $\omega$-ideal `Order.extendedOmegaIdeal`. -/
lemma extendedOmegaIdeal_def (v : S → WithTop ℕ) :
    extendedOmegaIdeal v = {u : S → WithTop ℕ | ∀ s : S, u s ≤ v s} := rfl

/-- Coordinatewise membership characterization for `Order.extendedOmegaIdeal v`. -/
@[simp, grind =]
lemma mem_extendedOmegaIdeal_iff {v u : S → WithTop ℕ} :
    u ∈ extendedOmegaIdeal v ↔ ∀ s : S, u s ≤ v s := Iff.rfl

/-- `Order.extendedOmegaIdeal v` coincides with the principal lower cone `Set.Iic v`. -/
lemma extendedOmegaIdeal_eq_Iic (v : S → WithTop ℕ) : extendedOmegaIdeal v = Set.Iic v := by
  ext u; simp [Pi.le_def]

/-- Every extended downward $\omega$-ideal `Order.extendedOmegaIdeal v` is a lower set. -/
theorem isLowerSet_extendedOmegaIdeal (v : S → WithTop ℕ) :
    IsLowerSet (extendedOmegaIdeal v) := by
  rw [extendedOmegaIdeal_eq_Iic]
  exact IsLowerSet.Iic v

/-- Every extended downward $\omega$-ideal `Order.extendedOmegaIdeal v` is nonempty. -/
lemma extendedOmegaIdeal_nonempty (v : S → WithTop ℕ) : (extendedOmegaIdeal v).Nonempty :=
  ⟨v, fun _ ↦ le_rfl⟩

/-- Every extended downward $\omega$-ideal `Order.extendedOmegaIdeal v` is upward-directed. -/
lemma directedOn_extendedOmegaIdeal (v : S → WithTop ℕ) :
    DirectedOn (· ≤ ·) (extendedOmegaIdeal v) :=
  fun _ hu₁ _ hu₂ ↦ ⟨v, fun _ ↦ le_rfl, hu₁, hu₂⟩

/-- Binary intersection of extended downward $\omega$-ideals corresponds to coordinatewise meet. -/
@[simp, grind =]
lemma extendedOmegaIdeal_inf (v₁ v₂ : S → WithTop ℕ) :
    extendedOmegaIdeal (v₁ ⊓ v₂) = extendedOmegaIdeal v₁ ∩ extendedOmegaIdeal v₂ := by
  ext u
  simp only [mem_extendedOmegaIdeal_iff, Pi.inf_apply, le_inf_iff, Set.mem_inter_iff, forall_and]

/-- Preimage of `Order.extendedOmegaIdeal v` under `Order.toOmegaVec` is `Order.omegaIdeal v`. -/
@[simp, grind =]
theorem preimage_toOmegaVec_extendedOmegaIdeal (v : S → WithTop ℕ) :
    toOmegaVec ⁻¹' extendedOmegaIdeal v = omegaIdeal v := rfl

/-- Inclusion of extended downward $\omega$-ideals reflects and preserves $\le$. -/
@[simp, grind =]
theorem extendedOmegaIdeal_subset_extendedOmegaIdeal_iff {v₁ v₂ : S → WithTop ℕ} :
    extendedOmegaIdeal v₁ ⊆ extendedOmegaIdeal v₂ ↔ v₁ ≤ v₂ := by
  rw [extendedOmegaIdeal_eq_Iic, extendedOmegaIdeal_eq_Iic, Set.Iic_subset_Iic]

/-- Equality of extended downward $\omega$-ideals reflects and preserves generator equality. -/
@[simp, grind =]
lemma extendedOmegaIdeal_eq_extendedOmegaIdeal_iff {v₁ v₂ : S → WithTop ℕ} :
    extendedOmegaIdeal v₁ = extendedOmegaIdeal v₂ ↔ v₁ = v₂ := by
  rw [extendedOmegaIdeal_eq_Iic, extendedOmegaIdeal_eq_Iic, Set.Iic_inj]

/-- The fibered extended downward $\omega$-ideal generated by $p = (v, a)$. -/
def fiberedExtendedOmegaIdeal (p : (S → WithTop ℕ) × A) : Set ((S → WithTop ℕ) × A) :=
  {q : (S → WithTop ℕ) × A | q.2 = p.2 ∧ ∀ s : S, q.1 s ≤ p.1 s}

/-- Definitional equation for the fibered extended ideal `Order.fiberedExtendedOmegaIdeal p`. -/
lemma fiberedExtendedOmegaIdeal_def (p : (S → WithTop ℕ) × A) :
    fiberedExtendedOmegaIdeal p =
      {q : (S → WithTop ℕ) × A | q.2 = p.2 ∧ ∀ s : S, q.1 s ≤ p.1 s} := rfl

/-- Coordinatewise membership characterization for `Order.fiberedExtendedOmegaIdeal p`. -/
@[simp, grind =]
lemma mem_fiberedExtendedOmegaIdeal_iff {p q : (S → WithTop ℕ) × A} :
    q ∈ fiberedExtendedOmegaIdeal p ↔ q.2 = p.2 ∧ ∀ s : S, q.1 s ≤ p.1 s := Iff.rfl

/-- Every fibered extended downward $\omega$-ideal is nonempty. -/
lemma fiberedExtendedOmegaIdeal_nonempty (p : (S → WithTop ℕ) × A) :
    (fiberedExtendedOmegaIdeal p).Nonempty :=
  ⟨p, rfl, fun _ ↦ le_rfl⟩

/-- Inclusion of fibered extended downward $\omega$-ideals reflects fiber equality and $\le$. -/
@[simp, grind =]
lemma fiberedExtendedOmegaIdeal_subset_iff {p₁ p₂ : (S → WithTop ℕ) × A} :
    fiberedExtendedOmegaIdeal p₁ ⊆ fiberedExtendedOmegaIdeal p₂ ↔
      p₁.2 = p₂.2 ∧ p₁.1 ≤ p₂.1 := by
  refine ⟨fun h ↦ ?_, fun ⟨heq, hle⟩ q hq ↦ ⟨hq.1.trans heq, fun s ↦ (hq.2 s).trans (hle s)⟩⟩
  have hp : p₁ ∈ fiberedExtendedOmegaIdeal p₂ := h ⟨rfl, fun _ ↦ le_rfl⟩
  exact ⟨hp.1, hp.2⟩

/-- Equality of fibered extended downward $\omega$-ideals reflects and preserves equality. -/
@[simp, grind =]
lemma fiberedExtendedOmegaIdeal_eq_iff {p₁ p₂ : (S → WithTop ℕ) × A} :
    fiberedExtendedOmegaIdeal p₁ = fiberedExtendedOmegaIdeal p₂ ↔ p₁ = p₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨h2, h12⟩ := fiberedExtendedOmegaIdeal_subset_iff.mp h.subset
  obtain ⟨_, h21⟩ := fiberedExtendedOmegaIdeal_subset_iff.mp h.superset
  exact Prod.ext (le_antisymm h12 h21) h2

/-- Preimage of `Order.fiberedExtendedOmegaIdeal p` under `Prod.map Order.toOmegaVec id`. -/
@[simp, grind =]
theorem preimage_prodMap_toOmegaVec_fiberedExtendedOmegaIdeal (p : (S → WithTop ℕ) × A) :
    Prod.map toOmegaVec id ⁻¹' fiberedExtendedOmegaIdeal p = fiberedOmegaIdeal p := rfl

/-- Uniform threshold instantiation of $v$ replacing every $\top$ coordinate by $N$. -/
def instantiateTop (v : S → WithTop ℕ) (N : ℕ) : S → ℕ := fun s ↦ (v s).untopD N

/-- Definitional equation for uniform threshold instantiation `Order.instantiateTop v N`. -/
lemma instantiateTop_def (v : S → WithTop ℕ) (N : ℕ) :
    instantiateTop v N = fun s ↦ (v s).untopD N := rfl

/-- Coordinate evaluation of `Order.instantiateTop v N` at $s \in S$. -/
@[simp, grind =]
lemma instantiateTop_apply (v : S → WithTop ℕ) (N : ℕ) (s : S) :
    instantiateTop v N s = (v s).untopD N := rfl

/-- Threshold instantiation leaves every coerced finitary vector `Order.toOmegaVec w` fixed. -/
@[simp, grind =]
lemma instantiateTop_toOmegaVec (w : S → ℕ) (N : ℕ) : instantiateTop (toOmegaVec w) N = w :=
  rfl

/-- Uniform threshold instantiation of $\top$ at threshold $N$ is the constant vector $N$. -/
@[simp, grind =]
lemma instantiateTop_top (N : ℕ) :
    instantiateTop (⊤ : S → WithTop ℕ) N = fun _ ↦ N := by ext; simp

/-- Uniform threshold instantiation of the zero extended vector is $0$. -/
@[simp, grind =]
lemma instantiateTop_zero (N : ℕ) :
    instantiateTop (0 : S → WithTop ℕ) N = 0 := by ext; rfl

/-- Every threshold instantiation `Order.instantiateTop v N` belongs to `Order.omegaIdeal v`. -/
theorem instantiateTop_mem_omegaIdeal (v : S → WithTop ℕ) (N : ℕ) :
    instantiateTop v N ∈ omegaIdeal v :=
  fun s ↦ WithTop.coe_untopD_le (v s) N

/-- Uniform threshold instantiation `Order.instantiateTop v N` is monotone in the threshold $N$. -/
theorem monotone_instantiateTop (v : S → WithTop ℕ) : Monotone (instantiateTop v) := by
  intro N₁ N₂ hN s
  rw [instantiateTop_apply, instantiateTop_apply]
  induction v s with
  | top => exact hN
  | coe k => exact le_rfl

/-- If $v_1$ is $N$-bounded and $v_1 \le v_2$, then
`Order.instantiateTop v₁ N ≤ Order.instantiateTop v₂ N`. -/
theorem instantiateTop_le_instantiateTop_of_isBoundedOmegaVec {v₁ v₂ : S → WithTop ℕ} {N : ℕ}
    (hv₁ : IsBoundedOmegaVec N v₁) (hle : v₁ ≤ v₂) :
    instantiateTop v₁ N ≤ instantiateTop v₂ N := by
  intro s
  by_cases h2 : v₂ s = ⊤
  · rw [instantiateTop_apply, instantiateTop_apply, h2, WithTop.untopD_top]
    exact (hv₁ s).elim (fun h1 ↦ h1 ▸ le_rfl) WithTop.untopD_le
  · exact WithTop.untopD_mono h2 (hle s)

/-- If $\mathrm{topCoords}\,v_2 \subseteq \mathrm{topCoords}\,v_1$ and $v_1 \le v_2$, then
`Order.instantiateTop v₁ N ≤ Order.instantiateTop v₂ N` for every $N \in \mathbb{N}$. -/
lemma instantiateTop_le_instantiateTop_of_topCoords_subset {v₁ v₂ : S → WithTop ℕ}
    (htop : topCoords v₂ ⊆ topCoords v₁) (hle : v₁ ≤ v₂) (N : ℕ) :
    instantiateTop v₁ N ≤ instantiateTop v₂ N := by
  intro s
  by_cases h2 : v₂ s = ⊤
  · rw [instantiateTop_apply, instantiateTop_apply, h2, htop h2]
  · exact WithTop.untopD_mono h2 (hle s)

/-- Partial subset instantiation of $v$ on $T \subseteq S$ at threshold $N \in \mathbb{N}$. -/
noncomputable def instantiateTopOn (v : S → WithTop ℕ) (T : Set S) (N : ℕ) : S → WithTop ℕ := by
  classical exact fun s ↦ if s ∈ T then (instantiateTop v N s : WithTop ℕ) else v s

/-- Definitional equation for partial subset instantiation `Order.instantiateTopOn v T N`. -/
lemma instantiateTopOn_def (v : S → WithTop ℕ) (T : Set S) (N : ℕ) :
    instantiateTopOn v T N =
      (by classical exact fun s ↦ if s ∈ T then (instantiateTop v N s : WithTop ℕ) else v s) := rfl

/-- Coordinate evaluation of `Order.instantiateTopOn v T N` at $s \in S$. -/
@[simp, grind =]
lemma instantiateTopOn_apply (v : S → WithTop ℕ) (T : Set S) (N : ℕ) (s : S)
    [Decidable (s ∈ T)] :
    instantiateTopOn v T N s = if s ∈ T then (instantiateTop v N s : WithTop ℕ) else v s := by
  classical dsimp only [instantiateTopOn]; split_ifs <;> rfl

/-- On coordinates $s \in T$, `Order.instantiateTopOn v T N` agrees with `Order.instantiateTop`. -/
lemma instantiateTopOn_of_mem {v : S → WithTop ℕ} {T : Set S} {s : S} (hs : s ∈ T) (N : ℕ) :
    instantiateTopOn v T N s = (instantiateTop v N s : WithTop ℕ) := by
  classical exact ite_eq_left hs

/-- On coordinates $s \notin T$, `Order.instantiateTopOn v T N` leaves `v s` unchanged. -/
lemma instantiateTopOn_of_notMem {v : S → WithTop ℕ} {T : Set S} {s : S} (hs : s ∉ T) (N : ℕ) :
    instantiateTopOn v T N s = v s := by
  classical exact ite_eq_right hs

/-- Partial instantiation on the empty subset leaves $v$ unchanged. -/
@[simp, grind =]
lemma instantiateTopOn_empty (v : S → WithTop ℕ) (N : ℕ) : instantiateTopOn v ∅ N = v :=
  funext fun s ↦ instantiateTopOn_of_notMem (Set.notMem_empty s) N

/-- Partial instantiation on `Set.univ` equals `Order.toOmegaVec (Order.instantiateTop v N)`. -/
@[simp, grind =]
lemma instantiateTopOn_univ (v : S → WithTop ℕ) (N : ℕ) :
    instantiateTopOn v Set.univ N = toOmegaVec (instantiateTop v N) :=
  funext fun s ↦ instantiateTopOn_of_mem (Set.mem_univ s) N

/-- Partial subset instantiation `Order.instantiateTopOn v T N` is bounded above by $v$. -/
lemma instantiateTopOn_le (v : S → WithTop ℕ) (T : Set S) (N : ℕ) :
    instantiateTopOn v T N ≤ v := by
  intro s
  by_cases hs : s ∈ T
  · rw [instantiateTopOn_of_mem hs]
    exact instantiateTop_mem_omegaIdeal v N s
  · rw [instantiateTopOn_of_notMem hs]

/-- Partial subset instantiation `Order.instantiateTopOn v T` is monotone in the threshold $N$. -/
lemma monotone_instantiateTopOn (v : S → WithTop ℕ) (T : Set S) :
    Monotone (instantiateTopOn v T) := by
  intro N₁ N₂ hN s
  by_cases hs : s ∈ T
  · rw [instantiateTopOn_of_mem hs, instantiateTopOn_of_mem hs]
    exact WithTop.coe_le_coe.mpr (monotone_instantiateTop v hN s)
  · rw [instantiateTopOn_of_notMem hs, instantiateTopOn_of_notMem hs]

/-- Partial subset instantiation `Order.instantiateTopOn v T N` is antitone in the subset $T$. -/
lemma antitone_instantiateTopOn_set (v : S → WithTop ℕ) (N : ℕ) :
    Antitone (fun T : Set S ↦ instantiateTopOn v T N) := by
  intro T₁ T₂ hT s
  dsimp only
  by_cases hs₁ : s ∈ T₁
  · rw [instantiateTopOn_of_mem hs₁, instantiateTopOn_of_mem (hT hs₁)]
  · rw [instantiateTopOn_of_notMem hs₁]
    exact instantiateTopOn_le v T₂ N s

/-- Partial instantiation on $T$ removes $T$ from the infinite coordinate support of $v$. -/
@[simp, grind =]
lemma topCoords_instantiateTopOn (v : S → WithTop ℕ) (T : Set S) (N : ℕ) :
    topCoords (instantiateTopOn v T N) = topCoords v \ T := by
  ext s
  by_cases hs : s ∈ T <;> simp [instantiateTopOn_of_mem, instantiateTopOn_of_notMem, hs]

/-- Partial instantiation on $T$ adjoins $T$ to the finite coordinate support of $v$. -/
@[simp, grind =]
lemma finCoords_instantiateTopOn (v : S → WithTop ℕ) (T : Set S) (N : ℕ) :
    finCoords (instantiateTopOn v T N) = finCoords v ∪ T := by
  ext s
  by_cases hs : s ∈ T <;> simp [instantiateTopOn_of_mem, instantiateTopOn_of_notMem, hs]

/-- Maximum finite coordinate of $v : S \to \mathrm{WithTop}\,\mathbb{N}$ on `[Fintype S]`. -/
def maxFinCoord [Fintype S] (v : S → WithTop ℕ) : ℕ :=
  Finset.univ.sup fun s ↦ (v s).untopD 0

/-- Definitional equation for the maximum finite coordinate `Order.maxFinCoord v`. -/
lemma maxFinCoord_def [Fintype S] (v : S → WithTop ℕ) :
    maxFinCoord v = Finset.univ.sup fun s ↦ (v s).untopD 0 := rfl

/-- The maximum finite coordinate of the all-$\top$ extended vector is $0$. -/
@[simp, grind =]
lemma maxFinCoord_top [Fintype S] : maxFinCoord (⊤ : S → WithTop ℕ) = 0 := by simp [maxFinCoord]

/-- The maximum finite coordinate of the zero extended vector is $0$. -/
@[simp, grind =]
lemma maxFinCoord_zero [Fintype S] : maxFinCoord (0 : S → WithTop ℕ) = 0 :=
  Nat.eq_zero_of_le_zero ((Finset.sup_le_iff).mpr fun _ _ ↦ le_rfl)

/-- On `Order.toOmegaVec w`, `Order.maxFinCoord` equals `Finset.univ.sup w`. -/
@[simp, grind =]
lemma maxFinCoord_toOmegaVec [Fintype S] (w : S → ℕ) :
    maxFinCoord (toOmegaVec w) = Finset.univ.sup w :=
  rfl

/-- Any finite coordinate value $k$ of $v$ is bounded above by `Order.maxFinCoord v`. -/
lemma le_maxFinCoord_of_eq_coe [Fintype S] {v : S → WithTop ℕ} {s : S} {k : ℕ}
    (hv : v s = WithTop.some k) : k ≤ maxFinCoord v := by
  have hsup : (v s).untopD 0 ≤ maxFinCoord v :=
    Finset.le_sup (f := fun s' : S ↦ (v s').untopD 0) (Finset.mem_univ s)
  rwa [hv, WithTop.untopD_coe] at hsup

/-- On `[Fintype S]`, $v$ is $m$-bounded iff `Order.maxFinCoord v ≤ m`. -/
@[grind =]
theorem isBoundedOmegaVec_iff_maxFinCoord_le [Fintype S] {m : ℕ} {v : S → WithTop ℕ} :
    IsBoundedOmegaVec m v ↔ maxFinCoord v ≤ m := by
  rw [maxFinCoord, Finset.sup_le_iff]
  refine ⟨fun hv s _ ↦ (hv s).elim (fun htop ↦ htop ▸ Nat.zero_le m) WithTop.untopD_le,
    fun h s ↦ ?_⟩
  induction hvs : v s with
  | top => exact Or.inl rfl
  | coe k =>
    have hk := h s (Finset.mem_univ s)
    rw [hvs, WithTop.untopD_coe] at hk
    exact Or.inr (WithTop.coe_le_coe.mpr hk)

/-- On a `Fintype` index set $S$, every extended vector $v$ is `Order.maxFinCoord v`-bounded. -/
lemma isBoundedOmegaVec_maxFinCoord [Fintype S] (v : S → WithTop ℕ) :
    IsBoundedOmegaVec (maxFinCoord v) v :=
  isBoundedOmegaVec_iff_maxFinCoord_le.mpr le_rfl

/-- Dominance $v_1 \le v_2$ iff every `Order.instantiateTop v₁ N` lies in `Order.omegaIdeal v₂`. -/
theorem le_iff_forall_instantiateTop_mem_omegaIdeal {v₁ v₂ : S → WithTop ℕ} :
    v₁ ≤ v₂ ↔ ∀ N : ℕ, instantiateTop v₁ N ∈ omegaIdeal v₂ := by
  refine ⟨fun hle N s ↦ (instantiateTop_mem_omegaIdeal v₁ N s).trans (hle s), fun h s ↦ ?_⟩
  induction hv₂ : v₂ s with
  | top => exact le_top
  | coe m =>
    induction hv₁ : v₁ s with
    | top =>
      have hm := h (m + 1) s
      rw [instantiateTop_apply, hv₁, hv₂] at hm
      exact absurd (WithTop.coe_le_coe.mp hm) (Nat.not_succ_le_self m)
    | coe k =>
      have hk := h 0 s
      rwa [instantiateTop_apply, hv₁, hv₂] at hk

/-- Inclusion `Order.omegaIdeal v₁ ⊆ Order.omegaIdeal v₂` via all threshold instantiations. -/
theorem omegaIdeal_subset_iff_forall_instantiateTop_mem {v₁ v₂ : S → WithTop ℕ} :
    omegaIdeal v₁ ⊆ omegaIdeal v₂ ↔ ∀ N : ℕ, instantiateTop v₁ N ∈ omegaIdeal v₂ :=
  omegaIdeal_subset_omegaIdeal_iff.trans le_iff_forall_instantiateTop_mem_omegaIdeal

/-- Single-threshold dominance criterion at `Order.maxFinCoord v₂ + 1` on `[Fintype S]`. -/
theorem le_iff_instantiateTop_maxFinCoord_succ_mem [Fintype S] {v₁ v₂ : S → WithTop ℕ} :
    v₁ ≤ v₂ ↔ instantiateTop v₁ (maxFinCoord v₂ + 1) ∈ omegaIdeal v₂ := by
  refine ⟨fun hle ↦ le_iff_forall_instantiateTop_mem_omegaIdeal.mp hle (maxFinCoord v₂ + 1),
    fun h s ↦ ?_⟩
  induction hv₂ : v₂ s with
  | top => exact le_top
  | coe m =>
    have hm_bound : m ≤ maxFinCoord v₂ := le_maxFinCoord_of_eq_coe hv₂
    have hs := h s
    induction hv₁ : v₁ s with
    | top =>
      rw [instantiateTop_apply, hv₁, hv₂] at hs
      exact absurd ((WithTop.coe_le_coe.mp hs).trans hm_bound) (Nat.not_succ_le_self _)
    | coe k => rwa [instantiateTop_apply, hv₁, hv₂] at hs

/-- Single-threshold ideal inclusion criterion at `Order.maxFinCoord v₂ + 1` on `[Fintype S]`. -/
theorem omegaIdeal_subset_iff_instantiateTop_maxFinCoord_succ_mem [Fintype S]
    {v₁ v₂ : S → WithTop ℕ} :
    omegaIdeal v₁ ⊆ omegaIdeal v₂ ↔
      instantiateTop v₁ (maxFinCoord v₂ + 1) ∈ omegaIdeal v₂ :=
  omegaIdeal_subset_omegaIdeal_iff.trans le_iff_instantiateTop_maxFinCoord_succ_mem

/-- On `[Finite S]`, `Order.omegaIdeal v` is the union of `Set.Iic (Order.instantiateTop v N)`. -/
theorem omegaIdeal_eq_iUnion_Iic_instantiateTop [Finite S] (v : S → WithTop ℕ) :
    omegaIdeal v = ⋃ N : ℕ, Set.Iic (instantiateTop v N) := by
  cases nonempty_fintype S
  ext w
  simp only [Set.mem_iUnion, Set.mem_Iic]
  refine ⟨fun hw ↦ ⟨Finset.univ.sup w, fun s ↦
    (WithTop.le_untopD_iff fun _ ↦ Finset.le_sup (f := w) (Finset.mem_univ s)).mpr (hw s)⟩,
    fun ⟨N, hN⟩ ↦ isLowerSet_omegaIdeal v hN (instantiateTop_mem_omegaIdeal v N)⟩

/-- Join-irreducibility of downward $\omega$-ideals under finite unions on `[Finite S]`. -/
theorem omegaIdeal_subset_biUnion_iff [Finite S] {v : S → WithTop ℕ}
    {B : Finset (S → WithTop ℕ)} :
    omegaIdeal v ⊆ (⋃ u ∈ B, omegaIdeal u) ↔ ∃ u ∈ B, v ≤ u := by
  cases nonempty_fintype S
  refine ⟨fun hsub ↦ ?_, fun ⟨u, huB, hvu⟩ w hw ↦ Set.mem_biUnion huB
    (omegaIdeal_subset_omegaIdeal_iff.mpr hvu hw)⟩
  let N : ℕ := B.sup maxFinCoord + 1
  rcases Set.mem_iUnion₂.mp (hsub (instantiateTop_mem_omegaIdeal v N)) with ⟨u, huB, hu_mem⟩
  refine ⟨u, huB, le_iff_instantiateTop_maxFinCoord_succ_mem.mpr ?_⟩
  have hN : maxFinCoord u + 1 ≤ N := Nat.succ_le_succ (Finset.le_sup (f := maxFinCoord) huB)
  exact isLowerSet_omegaIdeal u (monotone_instantiateTop v hN) hu_mem

end OmegaIdealsAndInstantiation

end Order

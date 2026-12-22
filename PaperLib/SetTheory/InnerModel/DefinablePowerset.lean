module

public import PaperLib.SetTheory.InnerModel.HereditarilyCard

/-!
# Definable Power Sets and Gödel's Constructible Hierarchy

This module develops the first-order definable power set operator $\mathrm{Def}(x)$ over $(x, \in)$
and Gödel's constructible hierarchy $(L_\alpha)_{\alpha \in \mathrm{On}}$ together with the
constructible universe $L = \bigcup_{\alpha \in \mathrm{On}} L_\alpha$ inside `ZFSet.{u}` and
`ZFClass.{u}`:

1. **Definable power sets and constructible stages (`ZFSet.definablePowerset`,
   `ZFSet.constructible`, `ZFSet.constructibleClass`)**:
   first-order definability with parameters from `x` in `FirstOrder.Language.set`, bridges to unary
   bounded formulas (`ZFSet.mem_definablePowerset_iff_boundedFormula`) and `Set.Definable₁`
   (`ZFSet.mem_definablePowerset_iff_definable₁`), transfinite recursion for `constructible α` at
   zero, successor, and limit ordinals, and the ambient class `constructibleClass`.
2. **Calculus of `ZFSet.definablePowerset`**:
   Boolean closure under `∅`, `x`, relative complements `x \ y`, binary unions, binary
   intersections, and set differences; containment of singletons, `insert`, unordered pairs, and all
   finite subsets of `x`; equality `x.definablePowerset = x.powerset` for finite `x`; preservation
   of transitivity (`ZFSet.IsTransitive.subset_definablePowerset`,
   `ZFSet.IsTransitive.definablePowerset`); and the cardinal bound
   `x.definablePowerset.card ≤ max ℵ₀ x.card`.
3. **Stage properties of `ZFSet.constructible`**:
   transitivity and inclusion in `vonNeumann α`, strict monotonicity and injectivity across
   ordinals, the parameter-free $\Delta_0$ ordinal formula `ZFSet.thetaOrd` and its absoluteness for
   transitive classes, ordinal containment `(constructible α).sep IsOrdinal = α.toZFSet` and
   `α.toZFSet ∈ constructible (α + 1)`, exact foundation rank `(constructible α).rank = α`, class
   containment of all von Neumann ordinals in `constructibleClass`, and exact agreement with the
   von Neumann hierarchy through stage `ω` (`constructible (n : Ordinal) = vonNeumann n` and
   `constructible Ordinal.omega0 = vonNeumann Ordinal.omega0 = hereditarilyLT ℵ₀`).
4. **Infinite stage cardinalities and strict separation from `ZFSet.powerset`**:
   exact stage cardinality `(constructible α).card = α.card` for all `Ordinal.omega0 ≤ α` (including
   `(constructible (Ordinal.omega 1)).card = Cardinal.aleph 1`), and strict inclusion
   `x.definablePowerset ⊂ x.powerset` for every infinite set `x`, specialized at stage `ω + 1` to
   `constructible (Ordinal.omega0 + 1) ⊂ vonNeumann (Ordinal.omega0 + 1)`.

## Main declarations

- `ZFSet.definablePowerset`, `ZFSet.definablePowerset_def`, `ZFSet.mem_definablePowerset_iff`,
  `ZFSet.mem_definablePowerset_iff_boundedFormula`, `ZFSet.mem_definablePowerset_iff_definable₁`:
  definable power set $\mathrm{Def}(x)$ and its formula/model-theoretic characterizations.
- `ZFSet.constructible`, `ZFSet.constructible_def`, `ZFSet.constructible_zero`,
  `ZFSet.constructible_add_one`, `ZFSet.constructible_of_isSuccLimit`,
  `ZFSet.constructibleClass`, `ZFSet.constructibleClass_def`, `ZFSet.mem_constructibleClass_iff`:
  Gödel's constructible hierarchy $L_\alpha$ and constructible class $L$.
- `ZFSet.empty_mem_definablePowerset`, `ZFSet.self_mem_definablePowerset`,
  `ZFSet.sdiff_self_mem_definablePowerset`, `ZFSet.union_mem_definablePowerset`,
  `ZFSet.inter_mem_definablePowerset`, `ZFSet.sdiff_mem_definablePowerset`,
  `ZFSet.singleton_mem_definablePowerset`, `ZFSet.insert_mem_definablePowerset`,
  `ZFSet.upair_mem_definablePowerset`, `ZFSet.mem_definablePowerset_of_subset_of_finite`,
  `ZFSet.mem_definablePowerset_of_subset_of_card_lt_aleph0`,
  `ZFSet.definablePowerset_eq_powerset_of_card_lt_aleph0`: Boolean and finite-subset closure of
  $\mathrm{Def}(x)$.
- `ZFSet.IsTransitive.subset_definablePowerset`, `ZFSet.IsTransitive.definablePowerset`,
  `ZFSet.card_definablePowerset_le`: transitivity preservation and first-order syntax cardinal bound
  for $\mathrm{Def}(x)$.
- `ZFSet.thetaOrd`, `ZFSet.isDelta0_thetaOrd`, `ZFSet.realize_thetaOrd_zfSet_iff`,
  `ZFSet.realize_thetaOrd_iff_isOrdinal`:
  parameter-free $\Delta_0$ formula characterizing von Neumann ordinals inside any transitive class.
- `ZFSet.isTransitive_constructible`, `ZFSet.constructible_subset_vonNeumann`,
  `ZFSet.constructible_mem_of_lt`, `ZFSet.constructible_subset_of_le`,
  `ZFSet.constructible_strictMono`, `ZFSet.constructible_injective`,
  `ZFSet.toZFSet_subset_constructible`, `ZFSet.toZFSet_mem_constructible_add_one`,
  `ZFSet.sep_isOrdinal_constructible`, `ZFSet.toZFSet_mem_constructible_iff`,
  `ZFSet.rank_constructible`, `ZFSet.toZFSet_mem_constructibleClass`,
  `ZFSet.isOrdinal_mem_constructibleClass`, `ZFSet.constructible_natCast`,
  `ZFSet.constructible_omega0`, `ZFSet.constructible_omega0_eq_hereditarilyLT_aleph0`: cumulative,
  ordinal, and finite/$\omega$-stage properties of $L_\alpha$.
- `ZFSet.card_constructible_of_omega0_le`, `ZFSet.card_constructible_omega_one`,
  `ZFSet.definablePowerset_ssubset_powerset_of_lt_two_power`,
  `ZFSet.definablePowerset_ssubset_powerset_of_aleph0_le_card`,
  `ZFSet.constructible_omega0_add_one_ssubset_vonNeumann`: infinite stage cardinalities and strict
  separation between $\mathrm{Def}(x)$ and $\mathcal{P}(x)$.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### Definable power sets and Gödel's constructible hierarchy -/

section Defs

variable {x y : ZFSet.{u}} {o : Ordinal.{u}}

/-- The *definable power set* `x.definablePowerset` ($\mathrm{Def}(x)$) of a ZFC set `x`, consisting
of all subsets `y ⊆ x` that are first-order definable over `(x, ∈)` in `FirstOrder.Language.set`
with parameters from `x`. -/
noncomputable def definablePowerset (x : ZFSet.{u}) : ZFSet.{u} :=
  x.powerset.sep fun y ↦
    ∃ φ : Language.set.Formula ((x : ZFClass.{u}) ⊕ Fin 1),
      ∀ z : (x : ZFClass.{u}), z.val ∈ y ↔ φ.Realize (Sum.elim id ![z])

/-- Definitional formula for `ZFSet.definablePowerset`. -/
theorem definablePowerset_def (x : ZFSet.{u}) :
    x.definablePowerset =
      x.powerset.sep fun y ↦
        ∃ φ : Language.set.Formula ((x : ZFClass.{u}) ⊕ Fin 1),
          ∀ z : (x : ZFClass.{u}), z.val ∈ y ↔ φ.Realize (Sum.elim id ![z]) :=
  rfl

/-- Membership characterization for `ZFSet.definablePowerset`. -/
@[simp, grind =]
theorem mem_definablePowerset_iff :
    y ∈ x.definablePowerset ↔
      y ⊆ x ∧ ∃ φ : Language.set.Formula ((x : ZFClass.{u}) ⊕ Fin 1),
        ∀ z : (x : ZFClass.{u}), z.val ∈ y ↔ φ.Realize (Sum.elim id ![z]) := by
  rw [definablePowerset_def, mem_sep, mem_powerset]

/-- Every definable subset of `x` belongs to `x.powerset`. -/
theorem definablePowerset_subset_powerset (x : ZFSet.{u}) :
    x.definablePowerset ⊆ x.powerset :=
  sep_subset

/-- Every element of `x.definablePowerset` is a subset of `x`. -/
theorem subset_of_mem_definablePowerset (hy : y ∈ x.definablePowerset) : y ⊆ x :=
  (mem_definablePowerset_iff.mp hy).1

/-- Characterization of `ZFSet.definablePowerset` via unary bounded formulas with parameters in
`x`. -/
theorem mem_definablePowerset_iff_boundedFormula :
    y ∈ x.definablePowerset ↔
      y ⊆ x ∧ ∃ φ : Language.set.BoundedFormula (x : ZFClass.{u}) 1,
        ∀ z : (x : ZFClass.{u}), z.val ∈ y ↔ φ.Realize id ![z] := by
  rw [mem_definablePowerset_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨BoundedFormula.relabel id φ, fun z ↦ (hφ z).trans ?_⟩
    simp only [BoundedFormula.realize_relabel, Function.comp_id, Fin.castAdd_zero, Fin.cast_refl]
    rw [Formula.Realize]
    refine iff_of_eq (congr (congr rfl ?_) (funext finZeroElim))
    ext (a | i)
    · rfl
    · match i with | ⟨0, _⟩ => rfl
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.toFormula, fun z ↦ (hφ z).trans ?_⟩
    rw [BoundedFormula.realize_toFormula]
    simp

/-- Model-theoretic characterization of `ZFSet.definablePowerset` via `Set.Definable₁` over the
canonical $\mathcal{L}_{\in}$-structure `(x, ∈)` with all parameters from `x`. -/
theorem mem_definablePowerset_iff_definable₁ :
    y ∈ x.definablePowerset ↔
      y ⊆ x ∧ (Set.univ : Set (x : ZFClass.{u})).Definable₁ Language.set
        {z : (x : ZFClass.{u}) | z.val ∈ y} := by
  rw [mem_definablePowerset_iff, Set.Definable₁, Set.definable_iff_exists_formula_sum]
  refine and_congr_right fun _ ↦ ?_
  let e : ((Set.univ : Set (x : ZFClass.{u})) ⊕ Fin 1) ≃ ((x : ZFClass.{u}) ⊕ Fin 1) :=
    Equiv.sumCongr (Equiv.Set.univ (x : ZFClass.{u})) (Equiv.refl (Fin 1))
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨Formula.relabel e.symm φ, ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
    refine (hφ (v 0)).trans (iff_of_eq (congrArg φ.Realize ?_))
    ext (a | i)
    · rfl
    · match i with | ⟨0, _⟩ => rfl
  · rintro ⟨ψ, hψ⟩
    refine ⟨Formula.relabel e ψ, fun z ↦ ?_⟩
    have hz := Set.ext_iff.mp hψ ![z]
    simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Formula.realize_relabel] at hz ⊢
    refine hz.trans (iff_of_eq (congrArg ψ.Realize ?_))
    ext (a | i)
    · rfl
    · match i with | ⟨0, _⟩ => rfl

/-- *Gödel's constructible hierarchy* `constructible o` ($L_o$), defined by transfinite recursion on
ordinals `o : Ordinal.{u}` with $L_0 = \emptyset$, $L_{\alpha + 1} = \mathrm{Def}(L_\alpha)$, and
$L_\lambda = \bigcup_{\beta < \lambda} L_\beta$ at limit ordinals $\lambda$. -/
noncomputable def constructible (o : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn o ∅ (fun _ Lα ↦ definablePowerset Lα)
    (fun a _ IH ↦ ⋃ b : Set.Iio a, IH b.val b.property)

/-- Definitional formula for `ZFSet.constructible`. -/
theorem constructible_def (o : Ordinal.{u}) :
    constructible o =
      Ordinal.limitRecOn o ∅ (fun _ Lα ↦ definablePowerset Lα)
        (fun a _ IH ↦ ⋃ b : Set.Iio a, IH b.val b.property) :=
  rfl

/-- Stage `0` of the constructible hierarchy is empty: $L_0 = \emptyset$. -/
@[simp]
theorem constructible_zero : constructible (0 : Ordinal.{u}) = ∅ :=
  Ordinal.limitRecOn_zero _ _ _

/-- Successor stage of the constructible hierarchy: $L_{o + 1} = \mathrm{Def}(L_o)$. -/
@[simp]
theorem constructible_add_one (o : Ordinal.{u}) :
    constructible (o + 1) = (constructible o).definablePowerset :=
  Ordinal.limitRecOn_add_one o _ _ _

/-- Limit stage of the constructible hierarchy: $L_o = \bigcup_{b < o} L_b$ for any limit ordinal
`o`. -/
theorem constructible_of_isSuccLimit (ho : IsSuccLimit o) :
    constructible o = ⋃ b : Set.Iio o, constructible b.val :=
  Ordinal.limitRecOn_limit o _ _ _ ho

/-- *Gödel's constructible universe* `constructibleClass` ($L = \bigcup_{o \in \mathrm{On}} L_o$),
viewed as a `ZFClass.{u}`. -/
noncomputable def constructibleClass : ZFClass.{u} :=
  ⋃ o : Ordinal.{u}, (constructible o : ZFClass.{u})

/-- Definitional formula for `ZFSet.constructibleClass`. -/
theorem constructibleClass_def :
    constructibleClass.{u} = ⋃ o : Ordinal.{u}, (constructible o : ZFClass.{u}) :=
  rfl

/-- A set `x` belongs to the constructible universe `constructibleClass` if and only if it belongs
to some constructible stage `constructible o`. -/
@[simp, grind =]
theorem mem_constructibleClass_iff :
    x ∈ constructibleClass.{u} ↔ ∃ o : Ordinal.{u}, x ∈ constructible o :=
  Set.mem_iUnion

end Defs

/-! ### Calculus of `ZFSet.definablePowerset`: Boolean closure, finite subsets, and cardinality -/

section DefinablePowersetCalculus

variable {a b x y y₁ y₂ : ZFSet.{u}}

/-- The empty set belongs to `x.definablePowerset` for every set `x` (defined by `⊥`). -/
theorem empty_mem_definablePowerset (x : ZFSet.{u}) : ∅ ∈ x.definablePowerset :=
  mem_definablePowerset_iff.mpr ⟨empty_subset x, ⊥, fun _ ↦ by simp⟩

/-- Every set `x` belongs to `x.definablePowerset` (defined by `⊤`). -/
theorem self_mem_definablePowerset (x : ZFSet.{u}) : x ∈ x.definablePowerset :=
  mem_definablePowerset_iff.mpr ⟨subset_rfl, ⊤, fun z ↦ by simp⟩

/-- Relative complementation: if `y ∈ x.definablePowerset`, then `x \ y ∈ x.definablePowerset`. -/
theorem sdiff_self_mem_definablePowerset (hy : y ∈ x.definablePowerset) :
    x \ y ∈ x.definablePowerset := by
  obtain ⟨_, φ, hφ⟩ := mem_definablePowerset_iff.mp hy
  refine mem_definablePowerset_iff.mpr ⟨fun _ hz ↦ (mem_sdiff.mp hz).1, φ.not, fun z ↦ ?_⟩
  rw [mem_sdiff, Formula.realize_not, ← hφ z]
  exact and_iff_right z.property

/-- Binary union closure of `ZFSet.definablePowerset`. -/
theorem union_mem_definablePowerset (hy₁ : y₁ ∈ x.definablePowerset)
    (hy₂ : y₂ ∈ x.definablePowerset) : y₁ ∪ y₂ ∈ x.definablePowerset := by
  obtain ⟨hy₁x, φ₁, hφ₁⟩ := mem_definablePowerset_iff.mp hy₁
  obtain ⟨hy₂x, φ₂, hφ₂⟩ := mem_definablePowerset_iff.mp hy₂
  refine mem_definablePowerset_iff.mpr ⟨fun _ hz ↦ (mem_union.mp hz).elim
    (fun h ↦ hy₁x h) (fun h ↦ hy₂x h), φ₁ ⊔ φ₂, fun z ↦ ?_⟩
  rw [mem_union, hφ₁ z, hφ₂ z, Formula.realize_sup]

/-- Binary intersection closure of `ZFSet.definablePowerset`. -/
theorem inter_mem_definablePowerset (hy₁ : y₁ ∈ x.definablePowerset)
    (hy₂ : y₂ ∈ x.definablePowerset) : y₁ ∩ y₂ ∈ x.definablePowerset := by
  obtain ⟨hy₁x, φ₁, hφ₁⟩ := mem_definablePowerset_iff.mp hy₁
  obtain ⟨_, φ₂, hφ₂⟩ := mem_definablePowerset_iff.mp hy₂
  refine mem_definablePowerset_iff.mpr ⟨fun _ hz ↦ hy₁x (mem_inter.mp hz).1, φ₁ ⊓ φ₂, fun z ↦ ?_⟩
  rw [mem_inter, hφ₁ z, hφ₂ z, Formula.realize_inf]

/-- Set-difference closure of `ZFSet.definablePowerset`. -/
theorem sdiff_mem_definablePowerset (hy₁ : y₁ ∈ x.definablePowerset)
    (hy₂ : y₂ ∈ x.definablePowerset) : y₁ \ y₂ ∈ x.definablePowerset := by
  have heq : y₁ \ y₂ = y₁ ∩ (x \ y₂) := by
    ext z
    simp only [mem_sdiff, mem_inter]
    have hy₁x := subset_of_mem_definablePowerset hy₁
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, hy₁x h₁, h₂⟩, fun ⟨h₁, _, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
  rw [heq]
  exact inter_mem_definablePowerset hy₁ (sdiff_self_mem_definablePowerset hy₂)

/-- Every singleton subset `{a}` with `a ∈ x` belongs to `x.definablePowerset`. -/
theorem singleton_mem_definablePowerset (ha : a ∈ x) :
    ({a} : ZFSet.{u}) ∈ x.definablePowerset := by
  refine mem_definablePowerset_iff.mpr ⟨fun _ hz ↦ (mem_singleton.mp hz) ▸ ha,
    Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inl ⟨a, ha⟩)), fun z ↦ ?_⟩
  simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero,
    Sum.elim_inl, id_eq, Subtype.ext_iff, mem_singleton]

/-- Inserting an element `a ∈ x` into a definable subset `y ∈ x.definablePowerset` yields a
definable subset of `x`. -/
theorem insert_mem_definablePowerset (ha : a ∈ x) (hy : y ∈ x.definablePowerset) :
    insert a y ∈ x.definablePowerset := by
  rw [insert_eq]
  exact union_mem_definablePowerset (singleton_mem_definablePowerset ha) hy

/-- Every unordered pair `{a, b}` of elements `a, b ∈ x` belongs to `x.definablePowerset`. -/
theorem upair_mem_definablePowerset (ha : a ∈ x) (hb : b ∈ x) :
    ({a, b} : ZFSet.{u}) ∈ x.definablePowerset :=
  insert_mem_definablePowerset ha (singleton_mem_definablePowerset hb)

/-- Every finite subset `y ⊆ x` (expressed via `Set.Finite (y : Set ZFSet.{u})`) belongs to
`x.definablePowerset`. -/
theorem mem_definablePowerset_of_subset_of_finite (hyx : y ⊆ x)
    (hfin : (y : Set ZFSet.{u}).Finite) : y ∈ x.definablePowerset := by
  suffices ∀ s : Set ZFSet.{u}, s.Finite →
      ∀ w : ZFSet.{u}, (w : Set ZFSet.{u}) = s → w ⊆ x → w ∈ x.definablePowerset from
    this (y : Set ZFSet.{u}) hfin y rfl hyx
  intro s hs
  refine Set.Finite.induction_on s hs (fun w hw0 _ ↦ ?_) (fun {c t} hct _ ih w hwt hwx ↦ ?_)
  · have hw : w = ∅ := by ext z; simpa using Set.ext_iff.mp hw0 z
    exact hw ▸ empty_mem_definablePowerset x
  · have hcw : c ∈ w := by
      have hc : c ∈ (w : Set ZFSet.{u}) := hwt ▸ Set.mem_insert c t
      exact hc
    let w' : ZFSet.{u} := w \ {c}
    have hw't : (w' : Set ZFSet.{u}) = t := by
      ext z
      have hz := Set.ext_iff.mp hwt z
      simp only [w', SetLike.mem_coe, mem_sdiff, mem_singleton, Set.mem_insert_iff] at hz ⊢
      exact ⟨fun ⟨hzw, hzc⟩ ↦ (hz.mp hzw).resolve_left hzc,
        fun hzt ↦ ⟨hz.mpr (Or.inr hzt), fun hzc ↦ hct (hzc ▸ hzt)⟩⟩
    have hw_eq : w = insert c w' := by
      ext z
      simp only [w', mem_insert_iff, mem_sdiff, mem_singleton]
      by_cases hzc : z = c
      · subst hzc; simp [hcw]
      · simp [hzc]
    rw [hw_eq]
    exact insert_mem_definablePowerset (hwx hcw)
      (ih w' hw't fun _ hz ↦ hwx (mem_sdiff.mp hz).1)

/-- Every subset `y ⊆ x` of finite ZFC cardinality `y.card < ℵ₀` belongs to
`x.definablePowerset`. -/
theorem mem_definablePowerset_of_subset_of_card_lt_aleph0 (hyx : y ⊆ x) (hfin : y.card < ℵ₀) :
    y ∈ x.definablePowerset := by
  refine mem_definablePowerset_of_subset_of_finite hyx ?_
  rw [← mk_set_lt_aleph0_iff]
  change #y < ℵ₀
  rwa [cardinalMk_coe_sort, Cardinal.lift_lt_aleph0]

/-- If `x` is finite (`Set.Finite (x : Set ZFSet.{u})`), then `x.definablePowerset = x.powerset`. -/
theorem definablePowerset_eq_powerset_of_finite (hx : (x : Set ZFSet.{u}).Finite) :
    x.definablePowerset = x.powerset :=
  subset_antisymm (definablePowerset_subset_powerset x) fun _ hy ↦
    mem_definablePowerset_of_subset_of_finite (mem_powerset.mp hy)
      (hx.subset (coe_subset_coe.mpr (mem_powerset.mp hy)))

/-- If `x` has finite cardinality `x.card < ℵ₀`, then `x.definablePowerset = x.powerset`. -/
theorem definablePowerset_eq_powerset_of_card_lt_aleph0 (hx : x.card < ℵ₀) :
    x.definablePowerset = x.powerset :=
  subset_antisymm (definablePowerset_subset_powerset x) fun _ hy ↦
    mem_definablePowerset_of_subset_of_card_lt_aleph0 (mem_powerset.mp hy)
      ((card_mono (mem_powerset.mp hy)).trans_lt hx)

/-- If `x` is transitive, then `x ⊆ x.definablePowerset` because each `a ∈ x` is defined over
`(x, ∈)` by the atomic formula $v_0 \dot{\in} a$. -/
theorem IsTransitive.subset_definablePowerset (hx : x.IsTransitive) :
    x ⊆ x.definablePowerset := by
  intro a ha
  refine mem_definablePowerset_iff_boundedFormula.mpr ⟨hx.subset_of_mem ha,
    Term.bdMem (&0) (Term.var (Sum.inl ⟨a, ha⟩)), fun z ↦ ?_⟩
  simp

/-- If `x` is transitive, then `x.definablePowerset` is transitive. -/
theorem IsTransitive.definablePowerset (hx : x.IsTransitive) :
    x.definablePowerset.IsTransitive :=
  fun _ hy _ hz ↦ hx.subset_definablePowerset (subset_of_mem_definablePowerset hy hz)

/-- Cardinal bound for `ZFSet.definablePowerset`: for every set `x`,
`x.definablePowerset.card ≤ max ℵ₀ x.card`. -/
theorem card_definablePowerset_le (x : ZFSet.{u}) :
    x.definablePowerset.card ≤ max ℵ₀ x.card := by
  let α : Type u := Shrink.{u} x ⊕ PUnit.{u + 1}
  let e : ((x : ZFClass.{u}) ⊕ Fin 1) ≃ α :=
    Equiv.sumCongr (equivShrink.{u} x) (Equiv.equivPUnit (Fin 1))
  have hdef : ∀ u : Shrink.{u} x.definablePowerset,
      ∃ ψ : Language.set.Formula α,
        ∀ z : (x : ZFClass.{u}),
          z.val ∈ ((equivShrink.{u} x.definablePowerset).symm u).val ↔
            ψ.Realize (Sum.elim id ![z] ∘ e.symm) := by
    intro u
    obtain ⟨_, φ, hφ⟩ :=
      mem_definablePowerset_iff.mp ((equivShrink.{u} x.definablePowerset).symm u).property
    refine ⟨Formula.relabel e φ, fun z ↦ (hφ z).trans ?_⟩
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg φ.Realize ?_)
    ext (c | i) <;> simp
  choose f hf using hdef
  let g : Shrink.{u} x.definablePowerset → Σ n, Language.set.BoundedFormula α n :=
    fun u ↦ ⟨0, f u⟩
  have hginj : Function.Injective g := by
    intro u₁ u₂ hu
    have hfu : f u₁ = f u₂ := eq_of_heq (Sigma.mk.inj_iff.mp hu).2
    apply (equivShrink.{u} x.definablePowerset).symm.injective
    ext1
    have hy₁ : ((equivShrink.{u} x.definablePowerset).symm u₁).val ⊆ x :=
      subset_of_mem_definablePowerset ((equivShrink.{u} x.definablePowerset).symm u₁).property
    have hy₂ : ((equivShrink.{u} x.definablePowerset).symm u₂).val ⊆ x :=
      subset_of_mem_definablePowerset ((equivShrink.{u} x.definablePowerset).symm u₂).property
    ext w
    exact ⟨fun hw ↦ (hf u₂ ⟨w, hy₁ hw⟩).mpr (hfu ▸ (hf u₁ ⟨w, hy₁ hw⟩).mp hw),
      fun hw ↦ (hf u₁ ⟨w, hy₂ hw⟩).mpr (hfu.symm ▸ (hf u₂ ⟨w, hy₂ hw⟩).mp hw)⟩
  refine (Cardinal.mk_le_of_injective hginj).trans (BoundedFormula.card_le.trans ?_)
  rw [Language.set.card_eq_one, Cardinal.lift_uzero, Cardinal.lift_one]
  have hα : #α = x.card + 1 := by
    simp only [α, mk_sum, Cardinal.lift_id, mk_punit]
    rfl
  rw [hα]
  rcases lt_or_ge x.card ℵ₀ with hfin | hinf
  · rw [max_eq_left hfin.le]
    exact max_le le_rfl (add_lt_aleph0 (add_lt_aleph0 hfin (natCast_lt_aleph0 (n := 1)))
      (natCast_lt_aleph0 (n := 1))).le
  · rw [max_eq_right hinf]
    refine max_le hinf ?_
    rw [add_assoc, one_add_one_eq_two]
    have h2 : (2 : Cardinal.{u}) ≤ x.card :=
      (by exact_mod_cast (natCast_lt_aleph0 (n := 2)).le : (2 : Cardinal.{u}) ≤ ℵ₀).trans hinf
    exact (Cardinal.add_eq_left hinf h2).le

end DefinablePowersetCalculus

/-! ### Stage properties, ordinals, and finite/$\omega$ stages of $L_\alpha$ -/

section ConstructibleStages

variable {α β : Ordinal.{u}} {x : ZFSet.{u}}

/-- Every stage `constructible α` of the constructible hierarchy is transitive. -/
theorem isTransitive_constructible (α : Ordinal.{u}) : (constructible α).IsTransitive := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one γ ih =>
    rw [constructible_add_one]
    exact ih.definablePowerset
  | limit γ hγ ih =>
    rw [constructible_of_isSuccLimit hγ]
    exact IsTransitive.iUnion fun b ↦ ih b.val b.property

/-- Every constructible stage `constructible α` is contained in the corresponding von Neumann stage
`vonNeumann α`. -/
theorem constructible_subset_vonNeumann (α : Ordinal.{u}) :
    constructible α ⊆ vonNeumann α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one γ ih =>
    rw [constructible_add_one, vonNeumann_add_one]
    exact fun _ hy ↦ mem_powerset.mpr ((subset_of_mem_definablePowerset hy).trans ih)
  | limit γ hγ ih =>
    rw [constructible_of_isSuccLimit hγ, vonNeumann_of_isSuccPrelimit hγ.isSuccPrelimit]
    intro w hw
    obtain ⟨b, hb⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨b, ih b.val b.property hb⟩

/-- Strict stage membership: if `α < β`, then `constructible α ∈ constructible β`. -/
@[gcongr]
theorem constructible_mem_of_lt (h : α < β) : constructible α ∈ constructible β := by
  induction β using Ordinal.limitRecOn with
  | zero => exact (not_lt_bot h).elim
  | add_one γ ih =>
    rw [constructible_add_one]
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp h) with hlt | rfl
    · exact (isTransitive_constructible γ).subset_definablePowerset (ih hlt)
    · exact self_mem_definablePowerset (constructible α)
  | limit γ hγ ih =>
    rw [constructible_of_isSuccLimit hγ]
    exact mem_iUnion.mpr ⟨⟨α + 1, hγ.succ_lt h⟩,
      ih (α + 1) (hγ.succ_lt h) (lt_add_of_pos_right α zero_lt_one)⟩

/-- Stage monotonicity: if `α ≤ β`, then `constructible α ⊆ constructible β`. -/
@[gcongr]
theorem constructible_subset_of_le (h : α ≤ β) : constructible α ⊆ constructible β := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact subset_rfl
  · exact (isTransitive_constructible β).subset_of_mem (constructible_mem_of_lt hlt)

/-- Every stage `constructible α` is an element of the constructible universe
`constructibleClass`. -/
theorem constructible_mem_constructibleClass (α : Ordinal.{u}) :
    constructible α ∈ constructibleClass.{u} :=
  mem_constructibleClass_iff.mpr
    ⟨α + 1, constructible_mem_of_lt (lt_add_of_pos_right α zero_lt_one)⟩

/-- The constructible universe `constructibleClass` is a transitive class. -/
theorem isTransitiveClass_constructibleClass :
    ZFClass.IsTransitiveClass constructibleClass.{u} :=
  ZFClass.isTransitiveClass_iUnion fun α ↦
    ZFClass.isTransitiveClass_coe_iff.mpr (isTransitive_constructible α)

/-- Parameter-free $\Delta_0$ formula $\theta_{\mathrm{ord}}(v_0)$ in `FirstOrder.Language.set`
asserting that $v_0$ is transitive and every member of $v_0$ is transitive:
$(\forall v_1 \dot{\in} v_0,\, \forall v_2 \dot{\in} v_1,\, v_2 \dot{\in} v_0) \wedge
(\forall v_1 \dot{\in} v_0,\, \forall v_2 \dot{\in} v_1,\, \forall v_3 \dot{\in} v_2,\,
v_3 \dot{\in} v_1)$. -/
def thetaOrd : Language.set.BoundedFormula Empty 1 :=
  BoundedFormula.bdAll (&0) (BoundedFormula.bdAll (&1) (Term.bdMem (&2) (&0))) ⊓
    BoundedFormula.bdAll (&0)
      (BoundedFormula.bdAll (&1) (BoundedFormula.bdAll (&2) (Term.bdMem (&3) (&1))))

/-- Definitional formula for `ZFSet.thetaOrd`. -/
theorem thetaOrd_def :
    thetaOrd =
      (BoundedFormula.bdAll (&0) (BoundedFormula.bdAll (&1) (Term.bdMem (&2) (&0))) ⊓
        BoundedFormula.bdAll (&0)
          (BoundedFormula.bdAll (&1) (BoundedFormula.bdAll (&2) (Term.bdMem (&3) (&1))))) :=
  rfl

/-- The ordinal-characterizing formula `ZFSet.thetaOrd` is $\Delta_0$. -/
theorem isDelta0_thetaOrd : thetaOrd.IsDelta0 :=
  (BoundedFormula.IsDelta0.bdAll _ (BoundedFormula.IsDelta0.bdAll _
    (BoundedFormula.IsDelta0.mem _ _))).inf
    (BoundedFormula.IsDelta0.bdAll _ (BoundedFormula.IsDelta0.bdAll _
      (BoundedFormula.IsDelta0.bdAll _ (BoundedFormula.IsDelta0.mem _ _))))

/-- In the ambient universe `(ZFSet.{u}, ∈)`, `ZFSet.thetaOrd` holds of `z` if and only if `z` is
a von Neumann ordinal (`ZFSet.IsOrdinal`). -/
theorem realize_thetaOrd_zfSet_iff (z : ZFSet.{u}) :
    thetaOrd.Realize Empty.elim ![z] ↔ z.IsOrdinal := by
  rw [isOrdinal_iff_forall_mem_isTransitive, IsTransitive]
  simp only [thetaOrd, BoundedFormula.realize_inf, BoundedFormula.realize_bdAll,
    Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine and_congr ?_ ?_
  · exact forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ Iff.rfl
  · refine forall₂_congr fun _ _ ↦ ?_
    rw [IsTransitive]
    exact forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ Iff.rfl

/-- In any transitive class `M`, `ZFSet.thetaOrd` holds of `z : M` if and only if `z.1` is a von
Neumann ordinal (`ZFSet.IsOrdinal`). -/
theorem realize_thetaOrd_iff_isOrdinal {M : ZFClass.{u}} (hM : ZFClass.IsTransitiveClass M)
    (v : Empty → M) (z : M) :
    thetaOrd.Realize v ![z] ↔ z.val.IsOrdinal := by
  have habs := isDelta0_thetaOrd.realize_subtype_iff hM v ![z]
  rw [← habs]
  have hv : Subtype.val ∘ v = Empty.elim := funext fun e ↦ e.elim
  have hxs : Subtype.val ∘ (![z] : Fin 1 → M) = ![z.val] := funext fun i ↦ by
    match i with | ⟨0, _⟩ => rfl
  rw [hv, hxs]
  exact realize_thetaOrd_zfSet_iff z.val

private lemma toZFSet_subset_and_mem_constructible_add_one (α : Ordinal.{u}) :
    α.toZFSet ⊆ constructible α ∧ α.toZFSet ∈ constructible (α + 1) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [Ordinal.toZFSet_zero, constructible_add_one]
    exact empty_mem_definablePowerset (constructible 0)
  | add_one γ ih =>
    obtain ⟨hsub, hmem⟩ := ih
    have hsub' : (γ + 1).toZFSet ⊆ constructible (γ + 1) := by
      rw [Ordinal.toZFSet_add_one]
      intro w hw
      rcases mem_insert_iff.mp hw with rfl | hwγ
      · exact hmem
      · exact constructible_subset_of_le le_self_add (hsub hwγ)
    refine ⟨hsub', ?_⟩
    rw [constructible_add_one (γ + 1), Ordinal.toZFSet_add_one]
    exact insert_mem_definablePowerset hmem
      ((isTransitive_constructible (γ + 1)).subset_definablePowerset hmem)
  | limit γ hγ ih =>
    have hsub : γ.toZFSet ⊆ constructible γ := by
      intro w hw
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
      exact constructible_subset_of_le (Order.add_one_le_of_lt hβ) (ih β hβ).2
    refine ⟨hsub, ?_⟩
    rw [constructible_add_one]
    let ψ : Language.set.BoundedFormula (constructible γ : ZFClass.{u}) 1 :=
      BoundedFormula.relabel (fun e : Empty ↦ e.elim) thetaOrd
    refine mem_definablePowerset_iff_boundedFormula.mpr ⟨hsub, ψ, fun z ↦ ?_⟩
    have htrans : ZFClass.IsTransitiveClass (constructible γ : ZFClass.{u}) :=
      ZFClass.isTransitiveClass_coe_iff.mpr (isTransitive_constructible γ)
    have hrel : ψ.Realize id ![z] ↔ z.val.IsOrdinal := by
      simp only [ψ, BoundedFormula.realize_relabel, Fin.natAdd_zero, Fin.cast_refl,
        Function.comp_id]
      exact realize_thetaOrd_iff_isOrdinal htrans _ z
    rw [hrel]
    refine ⟨fun hz ↦ (isOrdinal_toZFSet γ).mem hz, fun hz ↦ ?_⟩
    rw [← hz.toZFSet_rank_eq]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (mem_vonNeumann.mp (constructible_subset_vonNeumann γ z.property))

/-- For every ordinal `α`, its von Neumann ordinal `α.toZFSet` is a subset of `constructible α`. -/
theorem toZFSet_subset_constructible (α : Ordinal.{u}) : α.toZFSet ⊆ constructible α :=
  (toZFSet_subset_and_mem_constructible_add_one α).1

/-- For every ordinal `α`, its von Neumann ordinal `α.toZFSet` belongs to `constructible (α + 1)`.
-/
theorem toZFSet_mem_constructible_add_one (α : Ordinal.{u}) :
    α.toZFSet ∈ constructible (α + 1) :=
  (toZFSet_subset_and_mem_constructible_add_one α).2

/-- If `α < β`, then `α.toZFSet ∈ constructible β`. -/
theorem toZFSet_mem_constructible_of_lt (h : α < β) : α.toZFSet ∈ constructible β :=
  constructible_subset_of_le (Order.add_one_le_of_lt h) (toZFSet_mem_constructible_add_one α)

/-- A von Neumann ordinal `α.toZFSet` belongs to `constructible β` if and only if `α < β`. -/
@[simp]
theorem toZFSet_mem_constructible_iff : α.toZFSet ∈ constructible β ↔ α < β :=
  ⟨fun h ↦ by simpa using mem_vonNeumann.mp (constructible_subset_vonNeumann β h),
    toZFSet_mem_constructible_of_lt⟩

/-- Separating von Neumann ordinals inside `constructible α` recovers `α.toZFSet`:
$L_\alpha \cap \mathrm{On} = \alpha$. -/
@[simp]
theorem sep_isOrdinal_constructible (α : Ordinal.{u}) :
    (constructible α).sep IsOrdinal = α.toZFSet := by
  ext z
  rw [mem_sep]
  refine ⟨fun ⟨hz, hord⟩ ↦ ?_, fun hz ↦ ⟨toZFSet_subset_constructible α hz,
    (isOrdinal_toZFSet α).mem hz⟩⟩
  rw [← hord.toZFSet_rank_eq]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
    (mem_vonNeumann.mp (constructible_subset_vonNeumann α hz))

/-- The foundation rank of `constructible α` is `α`: $\mathrm{rk}(L_\alpha) = \alpha$. -/
@[simp]
theorem rank_constructible (α : Ordinal.{u}) : (constructible α).rank = α := by
  refine le_antisymm (subset_vonNeumann.mp (constructible_subset_vonNeumann α)) ?_
  simpa using rank_mono (toZFSet_subset_constructible α)

/-- `constructible α ∈ constructible β` holds if and only if `α < β`. -/
@[simp]
theorem constructible_mem_constructible_iff :
    constructible α ∈ constructible β ↔ α < β :=
  ⟨fun h ↦ by simpa using rank_lt_of_mem h, constructible_mem_of_lt⟩

/-- `constructible α ⊆ constructible β` holds if and only if `α ≤ β`. -/
@[simp]
theorem constructible_subset_constructible_iff :
    constructible α ⊆ constructible β ↔ α ≤ β :=
  ⟨fun h ↦ by simpa using rank_mono h, constructible_subset_of_le⟩

/-- Strict monotonicity of `ZFSet.constructible` with respect to subset inclusion. -/
theorem constructible_strictMono : StrictMono constructible.{u} :=
  strictMono_of_le_iff_le fun _ _ ↦ constructible_subset_constructible_iff.symm

/-- Injectivity of `ZFSet.constructible`. -/
theorem constructible_injective : Function.Injective constructible.{u} :=
  constructible_strictMono.injective

/-- Equality of constructible stages reduces to equality of their ordinal indices. -/
@[simp]
theorem constructible_inj : constructible α = constructible β ↔ α = β :=
  constructible_injective.eq_iff

/-- Every von Neumann ordinal `α.toZFSet` belongs to the constructible universe
`constructibleClass`. -/
theorem toZFSet_mem_constructibleClass (α : Ordinal.{u}) :
    α.toZFSet ∈ constructibleClass.{u} :=
  mem_constructibleClass_iff.mpr ⟨α + 1, toZFSet_mem_constructible_add_one α⟩

/-- Every ZFC set satisfying `ZFSet.IsOrdinal` belongs to `constructibleClass` ($\mathrm{On}
\subseteq L$). -/
theorem isOrdinal_mem_constructibleClass (hx : x.IsOrdinal) :
    x ∈ constructibleClass.{u} :=
  hx.toZFSet_rank_eq ▸ toZFSet_mem_constructibleClass x.rank

/-- At every finite ordinal `n : ℕ`, the constructible stage coincides with the von Neumann stage:
$L_n = V_n$. -/
theorem constructible_natCast (n : ℕ) :
    constructible (n : Ordinal.{u}) = vonNeumann (n : Ordinal.{u}) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, constructible_add_one, vonNeumann_add_one, ih]
    refine definablePowerset_eq_powerset_of_card_lt_aleph0 ?_
    rw [card_vonNeumann, preBeth_natCast]
    exact natCast_lt_aleph0

/-- At stage `ω`, the constructible hierarchy coincides with the von Neumann hierarchy:
$L_\omega = V_\omega$. -/
theorem constructible_omega0 :
    constructible (Ordinal.omega0 : Ordinal.{u}) = vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
  rw [constructible_of_isSuccLimit isSuccLimit_omega0,
    vonNeumann_of_isSuccPrelimit isSuccLimit_omega0.isSuccPrelimit]
  ext z
  simp only [mem_iUnion]
  refine exists_congr fun b ↦ ?_
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp b.property
  rw [hn, constructible_natCast]

/-- Stage `ω` of the constructible hierarchy equals the set of hereditarily finite sets:
$L_\omega = H(\aleph_0)$. -/
theorem constructible_omega0_eq_hereditarilyLT_aleph0 :
    constructible (Ordinal.omega0 : Ordinal.{u}) = hereditarilyLT (ℵ₀ : Cardinal.{u}) := by
  rw [constructible_omega0, hereditarilyLT_aleph0]

end ConstructibleStages

/-! ### Infinite stage cardinalities and strict separation from `ZFSet.powerset` -/

section StageCardinalities

variable {α : Ordinal.{u}} {x : ZFSet.{u}}

/-- Stage `ω` of the constructible hierarchy has cardinality `ℵ₀`. -/
@[simp]
theorem card_constructible_omega0 :
    (constructible (Ordinal.omega0 : Ordinal.{u})).card = ℵ₀ := by
  rw [constructible_omega0_eq_hereditarilyLT_aleph0, card_hereditarilyLT_aleph0]

/-- For every infinite ordinal `α ≥ ω`, the cardinality of `constructible α` equals the cardinality
of `α`: $|L_\alpha| = |\alpha|$. -/
theorem card_constructible_of_omega0_le (hα : Ordinal.omega0 ≤ α) :
    (constructible α).card = α.card := by
  refine le_antisymm ?_ (by simpa using card_mono (toZFSet_subset_constructible α))
  induction α using Ordinal.limitRecOn with
  | zero =>
    exact (Ordinal.omega0_pos.not_ge hα).elim
  | add_one γ ih =>
    rcases lt_or_eq_of_le hα with hlt | heq
    · have hγω : Ordinal.omega0 ≤ γ := Order.lt_add_one_iff.mp hlt
      have hcardγ : ℵ₀ ≤ γ.card := Ordinal.aleph0_le_card.mpr hγω
      have hsucc : (γ + 1).card = γ.card := by
        rw [Ordinal.card_add_one]
        exact Cardinal.add_eq_left hcardγ (one_le_aleph0.trans hcardγ)
      rw [constructible_add_one, hsucc]
      exact (card_definablePowerset_le _).trans (max_le hcardγ (ih hγω))
    · exact (not_isSuccLimit_add_one γ (heq ▸ isSuccLimit_omega0)).elim
  | limit γ hγ ih =>
    rcases eq_or_lt_of_le hα with rfl | hlt
    · simp
    · rw [constructible_of_isSuccLimit hγ]
      have hcardγ : ℵ₀ ≤ γ.card := Ordinal.aleph0_le_card.mpr hα
      let g : Shrink.{u} (Set.Iio γ) → ZFSet.{u} :=
        fun i ↦ constructible ((equivShrink.{u} (Set.Iio γ)).symm i).val
      have hiU : (⋃ b : Set.Iio γ, constructible b.val) = ⋃ i, g i := by
        ext z
        simp only [g, mem_iUnion]
        exact ⟨fun ⟨b, hb⟩ ↦ ⟨equivShrink.{u} (Set.Iio γ) b, by simpa using hb⟩,
          fun ⟨i, hi⟩ ↦ ⟨(equivShrink.{u} (Set.Iio γ)).symm i, hi⟩⟩
      rw [hiU]
      have hshrink : #(Shrink.{u} (Set.Iio γ)) = γ.card := by
        rw [← Cardinal.lift_inj.{u, u + 1}, lift_mk_shrink'', Ordinal.cardinalMk_Iio]
      have hbound : ∀ i, (g i).card ≤ γ.card := by
        intro i
        let β := ((equivShrink.{u} (Set.Iio γ)).symm i).val
        have hβγ : β < γ := ((equivShrink.{u} (Set.Iio γ)).symm i).property
        change (constructible β).card ≤ γ.card
        rcases lt_or_ge β Ordinal.omega0 with hβfin | hβinf
        · obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hβfin
          rw [hn, constructible_natCast, card_vonNeumann, preBeth_natCast]
          exact natCast_lt_aleph0.le.trans hcardγ
        · exact (ih β hβγ hβinf).trans (Ordinal.card_le_card hβγ.le)
      refine (Cardinal.lift_id _ ▸ lift_card_iUnion_le_sum_card.{u, u} (f := g)).trans ?_
      have hsum : (Cardinal.sum fun i ↦ (g i).card) ≤
          #(Shrink.{u} (Set.Iio γ)) * γ.card := by
        simpa [Cardinal.sum_const'] using Cardinal.sum_le_sum (fun i ↦ (g i).card)
          (fun _ ↦ γ.card) hbound
      refine hsum.trans ?_
      rw [hshrink, Cardinal.mul_eq_self hcardγ]

/-- Specialization at the first uncountable ordinal $\omega_1$: $|L_{\omega_1}| = \aleph_1$. -/
@[simp]
theorem card_constructible_omega_one :
    (constructible (Ordinal.omega 1 : Ordinal.{u})).card = Cardinal.aleph 1 := by
  rw [card_constructible_of_omega0_le (Ordinal.omega0_le_omega 1), Ordinal.card_omega]

/-- Whenever `max ℵ₀ x.card < 2 ^ x.card`, `x.definablePowerset` is a strict subset of
`x.powerset`. -/
theorem definablePowerset_ssubset_powerset_of_lt_two_power
    (hx : max ℵ₀ x.card < (2 : Cardinal.{u}) ^ x.card) :
    x.definablePowerset ⊂ x.powerset := by
  refine (ssubset_iff_subset_ne.mpr ⟨definablePowerset_subset_powerset x, fun heq ↦ ?_⟩)
  have hlt : x.definablePowerset.card < x.powerset.card := by
    rw [card_powerset]
    exact (card_definablePowerset_le x).trans_lt hx
  exact hlt.ne (congrArg card heq)

/-- For every infinite set `x` (`ℵ₀ ≤ x.card`), `x.definablePowerset` is a strict subset of
`x.powerset`. -/
theorem definablePowerset_ssubset_powerset_of_aleph0_le_card (hx : ℵ₀ ≤ x.card) :
    x.definablePowerset ⊂ x.powerset := by
  refine definablePowerset_ssubset_powerset_of_lt_two_power ?_
  rw [max_eq_right hx]
  exact Cardinal.cantor x.card

/-- Strict separation of the constructible and von Neumann hierarchies at stage `ω + 1`:
$L_{\omega + 1} = \mathrm{Def}(V_\omega) \subsetneq \mathcal{P}(V_\omega) = V_{\omega + 1}$. -/
theorem constructible_omega0_add_one_ssubset_vonNeumann :
    constructible ((Ordinal.omega0 : Ordinal.{u}) + 1) ⊂
      vonNeumann ((Ordinal.omega0 : Ordinal.{u}) + 1) := by
  rw [constructible_add_one, vonNeumann_add_one, constructible_omega0]
  refine definablePowerset_ssubset_powerset_of_aleph0_le_card ?_
  rw [card_vonNeumann, preBeth_omega]

/-- Non-tautology witness for `ZFSet.definablePowerset`: on `V_ω`, there exists a subset `y ⊆ V_ω`
that is not first-order definable over `(V_ω, ∈)` with parameters from `V_ω`. -/
theorem exists_mem_powerset_notMem_definablePowerset :
    ∃ x y : ZFSet.{u}, y ∈ x.powerset ∧ y ∉ x.definablePowerset := by
  have hss := definablePowerset_ssubset_powerset_of_aleph0_le_card
    (x := vonNeumann (Ordinal.omega0 : Ordinal.{u}))
    (by rw [card_vonNeumann, preBeth_omega])
  obtain ⟨hsub, hnot⟩ := ssubset_iff_subset_not_subset.mp hss
  by_contra! h
  exact hnot fun y hy ↦ h (vonNeumann (Ordinal.omega0 : Ordinal.{u})) y hy

end StageCardinalities

end ZFSet

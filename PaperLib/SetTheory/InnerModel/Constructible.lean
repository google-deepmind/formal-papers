module

public import PaperLib.SetTheory.InnerModel.Basic
public import PaperLib.SetTheory.InnerModel.DefinablePowerset
public import PaperLib.SetTheory.InnerModel.LevyReflection

/-!
# Gödel's Constructible Universe as an Inner Model of $\mathrm{ZF}$

Inner-model rank-slice reflection and Gödel's theorem that the constructible universe
$L = \bigcup_{\alpha \in \mathrm{On}} L_\alpha$ (`ZFSet.constructibleClass`) is a proper-class
inner model of $\mathrm{ZF}$ over `ZFSet.{u}` and `ZFClass.{u}`:
1. **Inner-model rank-slice hierarchy and reflection**: transitivity, ordinal containment, exact
   rank $\mathrm{rk}(M \cap V_\alpha) = \alpha$, and club Montague–Lévy reflection along
   $M_\alpha = M \cap V_\alpha$ for any inner model $M$.
2. **Cumulative filtration, reflection, and almost-universality on $L$**:
   `ZFSet.isCumulativeFiltration_constructible`, limit-stage and parameterized reflection along
   $(L_\alpha)_{\alpha \in \mathrm{On}}$, `ZFSet.isAlmostUniversal_constructibleClass`, and
   agreement of constructible stages with rank slices of $L$ through stage $\omega$.
3. **Explicit stage bounds and rudimentary closure of $L$**: definability of unary unions, set
   differences, binary unions/intersections, insertions, ordered pairs, and Cartesian products over
   transitive sets via iterated `ZFSet.definablePowerset`, yielding sharp stage bounds
   $L_{\alpha + 1}$, $L_{\alpha + 2}$, and $L_{\alpha + 3}$, rudimentary closure of limit stages
   $L_o$ ($o > \omega$), and `ZFSet.isRudimentaryClosed_constructibleClass`.
4. **Gödel's inner-model theorem**: relativized Comprehension on $L$ via Montague–Lévy formula
   reflection to a constructible stage $L_\alpha$, deduction of relativized Power Set, Replacement,
   `ZFClass.IsZFModel`, `ZFClass.IsInnerModel`, and proper-classness of $L$, plus negative
   witnesses on set stages $L_o$.

## Main declarations
* `ZFClass.IsTransitiveClass.exists_isSuccLimit_gt_reflectsFormulas_rankSlice`,
  `ZFClass.IsTransitiveClass.isClub_reflectsFormulas_rankSlice`,
  `ZFClass.IsInnerModel.isTransitive_rankSlice`, `ZFClass.IsInnerModel.sep_isOrdinal_rankSlice`,
  `ZFClass.IsInnerModel.rank_rankSlice`,
  `ZFClass.IsInnerModel.exists_isSuccLimit_gt_reflectsFormulas_rankSlice`,
  `ZFClass.IsInnerModel.isClub_reflectsFormulas_rankSlice`.
* `ZFSet.isCumulativeFiltration_constructible`,
  `ZFSet.exists_isSuccLimit_gt_reflectsFormulas_constructible`,
  `ZFSet.exists_gt_restrict_formula_reflects_constructible`,
  `ZFSet.isClub_reflectsFormulas_constructible`, `ZFSet.isAlmostUniversal_constructibleClass`,
  `ZFSet.constructible_subset_rankSlice_constructibleClass`,
  `ZFSet.rankSlice_constructibleClass_natCast`, `ZFSet.rankSlice_constructibleClass_omega0`.
* `ZFSet.empty_mem_constructibleClass`, `ZFSet.omega_mem_constructibleClass`,
  `ZFSet.sUnion_mem_definablePowerset_of_isTransitive`,
  `ZFSet.sdiff_mem_definablePowerset_of_isTransitive`,
  `ZFSet.pair_mem_definablePowerset_definablePowerset`,
  `ZFSet.prod_mem_definablePowerset_iterate_three_of_isTransitive`,
  `ZFSet.upair_mem_constructible_add_one`, `ZFSet.sUnion_mem_constructible_add_one`,
  `ZFSet.sdiff_mem_constructible_add_one`, `ZFSet.pair_mem_constructible_add_two`,
  `ZFSet.prod_mem_constructible_add_three`,
  `ZFSet.isRudimentaryClosed_constructible_of_omega0_lt_of_isSuccLimit`,
  `ZFSet.isRudimentaryClosed_constructibleClass`.
* `ZFSet.satisfiesComprehension_constructibleClass`, `ZFSet.satisfiesPowerset_constructibleClass`,
  `ZFSet.satisfiesReplacement_constructibleClass`, `ZFSet.isZFModel_constructibleClass`,
  `ZFSet.isInnerModel_constructibleClass`, `ZFSet.constructibleClass_notCMem_univ`,
  `ZFSet.not_isAlmostUniversal_constructible`, `ZFSet.not_isInnerModel_constructible`.

## References

* Vera Fischer, Corey Bacal Switzer, *Cohen Preservation and Independence*, arXiv:2208.09854
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

/-! ### Inner-model rank-slice hierarchy and Montague–Lévy reflection -/

namespace ZFClass

open FirstOrder FirstOrder.Language

/-- For any transitive class `M`, every finite list `Φ` of bounded $\mathcal{L}_{\in}$-formulas is
reflected in `M` by a transitive rank slice `rankSlice M α` at a limit ordinal `α > β`. -/
theorem IsTransitiveClass.exists_isSuccLimit_gt_reflectsFormulas_rankSlice {M : ZFClass.{u}}
    (hM : M.IsTransitiveClass)
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) (β : Ordinal.{u}) :
    ∃ α > β, Order.IsSuccLimit α ∧ (rankSlice M α).IsTransitive ∧
      ReflectsFormulas Φ ((isCumulativeFiltration_rankSlice M).coe_subset α) := by
  obtain ⟨α, hβα, hlim, hrefl⟩ := ZFClass.exists_isSuccLimit_gt_reflectsFormulas_rankSlice M Φ β
  exact ⟨α, hβα, hlim, hM.isTransitive_rankSlice α, hrefl⟩

/-- For any transitive class `M`, the ordinals `α` whose rank slice `rankSlice M α` is transitive
and reflects `Φ` in `M` form a club in `Ordinal.{u}`. -/
theorem IsTransitiveClass.isClub_reflectsFormulas_rankSlice {M : ZFClass.{u}}
    (hM : M.IsTransitiveClass) (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) :
    IsClub {α : Ordinal.{u} | (rankSlice M α).IsTransitive ∧
      ReflectsFormulas Φ ((isCumulativeFiltration_rankSlice M).coe_subset α)} := by
  have heq : {α : Ordinal.{u} | (rankSlice M α).IsTransitive ∧
      ReflectsFormulas Φ ((isCumulativeFiltration_rankSlice M).coe_subset α)} =
    {α : Ordinal.{u} | ReflectsFormulas Φ ((isCumulativeFiltration_rankSlice M).coe_subset α)} :=
    Set.ext fun α ↦ and_iff_right (hM.isTransitive_rankSlice α)
  exact heq ▸ ZFClass.isClub_reflectsFormulas_rankSlice M Φ

/-- Every rank slice `rankSlice M α` ($M \cap V_\alpha$) of an inner model `M` is transitive. -/
theorem IsInnerModel.isTransitive_rankSlice {M : ZFClass.{u}} (hM : M.IsInnerModel)
    (α : Ordinal.{u}) : (rankSlice M α).IsTransitive :=
  hM.isTransitiveClass.isTransitive_rankSlice α

/-- Every rank slice `rankSlice M α` of an inner model `M` contains `α.toZFSet` as a subset. -/
theorem IsInnerModel.toZFSet_subset_rankSlice {M : ZFClass.{u}} (hM : M.IsInnerModel)
    (α : Ordinal.{u}) : α.toZFSet ⊆ rankSlice M α := by
  intro z hz; obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
  exact mem_rankSlice_iff.mpr ⟨ZFSet.toZFSet_mem_vonNeumann_iff.mpr hβα, hM.toZFSet_mem β⟩

/-- For an inner model `M`, `α.toZFSet ∈ rankSlice M β` holds if and only if `α < β`. -/
theorem IsInnerModel.toZFSet_mem_rankSlice_iff {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {α β : Ordinal.{u}} : α.toZFSet ∈ rankSlice M β ↔ α < β := by
  rw [mem_rankSlice_iff, ZFSet.toZFSet_mem_vonNeumann_iff, and_iff_left (hM.toZFSet_mem α)]

/-- Separating `ZFSet.IsOrdinal` inside `rankSlice M α` of an inner model `M` recovers `α.toZFSet`:
$(M \cap V_\alpha) \cap \mathrm{On} = \alpha$. -/
theorem IsInnerModel.sep_isOrdinal_rankSlice {M : ZFClass.{u}} (hM : M.IsInnerModel)
    (α : Ordinal.{u}) : (rankSlice M α).sep ZFSet.IsOrdinal = α.toZFSet := by
  ext z; rw [ZFSet.mem_sep]
  refine ⟨fun ⟨hz, hord⟩ ↦ ?_, fun hz ↦ ⟨hM.toZFSet_subset_rankSlice α hz,
    (ZFSet.isOrdinal_toZFSet α).mem hz⟩⟩
  rw [← hord.toZFSet_rank_eq]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hz).1)

/-- The foundation rank of the `α`-th rank slice `rankSlice M α` of any inner model `M` is `α`. -/
theorem IsInnerModel.rank_rankSlice {M : ZFClass.{u}} (hM : M.IsInnerModel)
    (α : Ordinal.{u}) : (rankSlice M α).rank = α := by
  refine le_antisymm (ZFSet.subset_vonNeumann.mp (rankSlice_subset_vonNeumann M α)) ?_
  simpa using ZFSet.rank_mono (hM.toZFSet_subset_rankSlice α)

/-- **Montague–Lévy Reflection for Inner-Model Rank Slices (Limit Form)**: for any inner model `M`,
finite list `Φ` of bounded $\mathcal{L}_{\in}$-formulas, and `β : Ordinal.{u}`, there exists a limit
ordinal `α > β` such that `rankSlice M α` is transitive, has rank `α`, and reflects `Φ` in `M`. -/
theorem IsInnerModel.exists_isSuccLimit_gt_reflectsFormulas_rankSlice {M : ZFClass.{u}}
    (hM : M.IsInnerModel)
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) (β : Ordinal.{u}) :
    ∃ α > β, Order.IsSuccLimit α ∧ (rankSlice M α).IsTransitive ∧ (rankSlice M α).rank = α ∧
      ReflectsFormulas Φ ((isCumulativeFiltration_rankSlice M).coe_subset α) := by
  obtain ⟨α, hβα, hlim, hrefl⟩ := ZFClass.exists_isSuccLimit_gt_reflectsFormulas_rankSlice M Φ β
  exact ⟨α, hβα, hlim, hM.isTransitive_rankSlice α, hM.rank_rankSlice α, hrefl⟩

/-- **Club Montague–Lévy Reflection for Inner-Model Rank Slices**: for any inner model `M`, the
ordinals `α` whose rank slice `rankSlice M α` is transitive, has rank `α`, and reflects `Φ` in `M`
form a club in `Ordinal.{u}`. -/
theorem IsInnerModel.isClub_reflectsFormulas_rankSlice {M : ZFClass.{u}} (hM : M.IsInnerModel)
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) :
    IsClub {α : Ordinal.{u} | (rankSlice M α).IsTransitive ∧ (rankSlice M α).rank = α ∧
      ReflectsFormulas Φ ((isCumulativeFiltration_rankSlice M).coe_subset α)} := by
  have heq : {α : Ordinal.{u} | (rankSlice M α).IsTransitive ∧ (rankSlice M α).rank = α ∧
      ReflectsFormulas Φ ((isCumulativeFiltration_rankSlice M).coe_subset α)} =
    {α : Ordinal.{u} | ReflectsFormulas Φ ((isCumulativeFiltration_rankSlice M).coe_subset α)} :=
    Set.ext fun α ↦ ⟨fun h ↦ h.2.2, fun h ↦ ⟨hM.isTransitive_rankSlice α, hM.rank_rankSlice α, h⟩⟩
  exact heq ▸ ZFClass.isClub_reflectsFormulas_rankSlice M Φ

end ZFClass

/-! ### Continuous cumulative filtration, reflection, and almost-universality on $L$ -/

namespace ZFSet

open FirstOrder FirstOrder.Language Order Ordinal
open scoped ZFClass

/-- `ZFSet.constructible` is a continuous cumulative filtration of `ZFSet.constructibleClass`. -/
theorem isCumulativeFiltration_constructible :
    ZFClass.IsCumulativeFiltration constructible.{u} constructibleClass.{u} :=
  ZFClass.isCumulativeFiltration_iff.mpr ⟨constructible_strictMono.monotone,
    fun _ ho ↦ constructible_of_isSuccLimit ho, constructibleClass_def.symm⟩

/-- Every constructible stage `constructible α` is a subclass of `constructibleClass`. -/
theorem coe_constructible_subset_constructibleClass (α : Ordinal.{u}) :
    (constructible α : ZFClass.{u}) ⊆ constructibleClass.{u} :=
  isCumulativeFiltration_constructible.coe_subset α

/-- Every member of `constructible α` belongs to `constructibleClass`. -/
theorem mem_constructibleClass_of_mem_constructible {α : Ordinal.{u}} {x : ZFSet.{u}}
    (hx : x ∈ constructible α) : x ∈ constructibleClass.{u} :=
  isCumulativeFiltration_constructible.mem_class hx

private lemma exists_mem_constructible_both {x y : ZFSet.{u}}
    (hx : x ∈ constructibleClass.{u}) (hy : y ∈ constructibleClass.{u}) :
    ∃ α : Ordinal.{u}, x ∈ constructible α ∧ y ∈ constructible α := by
  obtain ⟨α, hxα⟩ := mem_constructibleClass_iff.mp hx
  obtain ⟨β, hyβ⟩ := mem_constructibleClass_iff.mp hy
  exact ⟨max α β, constructible_subset_of_le (le_max_left α β) hxα,
    constructible_subset_of_le (le_max_right α β) hyβ⟩

/-- **Montague–Lévy Reflection in $L$ (Limit Form)**: for any finite list `Φ` of bounded
$\mathcal{L}_{\in}$-formulas and `β : Ordinal.{u}`, there exists a limit ordinal `α > β` such that
`constructible α` reflects `Φ` in `constructibleClass`. -/
theorem exists_isSuccLimit_gt_reflectsFormulas_constructible
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) (β : Ordinal.{u}) :
    ∃ α > β, Order.IsSuccLimit α ∧
      ZFClass.ReflectsFormulas Φ (isCumulativeFiltration_constructible.coe_subset α) :=
  isCumulativeFiltration_constructible.exists_isSuccLimit_gt_reflectsFormulas Φ β

/-- **Parameterized Montague–Lévy Reflection in $L$**: any formula `φ` with parameters in
`constructibleClass` restricts at some limit stage `α > β` to a formula `φ_α` with parameters in
`constructible α` reflecting `φ` over `constructibleClass`. -/
theorem exists_gt_restrict_formula_reflects_constructible {n : ℕ}
    (φ : Language.set.Formula (constructibleClass.{u} ⊕ Fin n)) (β : Ordinal.{u}) :
    ∃ α > β, Order.IsSuccLimit α ∧
      ∃ φ_α : Language.set.Formula ((constructible α : ZFClass.{u}) ⊕ Fin n),
        ∀ xs : Fin n → (constructible α : ZFClass.{u}),
          φ_α.Realize (Sum.elim id xs) ↔
            φ.Realize (Sum.elim id
              (Set.inclusion (isCumulativeFiltration_constructible.coe_subset α) ∘ xs)) :=
  isCumulativeFiltration_constructible.exists_gt_restrict_formula_reflects φ β

/-- Order-topological closure of `Φ`-reflecting stages along `ZFSet.constructible`. -/
theorem isClosed_reflectsFormulas_constructible
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) : IsClosed {α : Ordinal.{u} |
      ZFClass.ReflectsFormulas Φ (isCumulativeFiltration_constructible.coe_subset α)} :=
  isCumulativeFiltration_constructible.isClosed_reflectsFormulas Φ

/-- **Club Reflection in $L$**: `Φ`-reflecting stages along `constructible` form a club. -/
theorem isClub_reflectsFormulas_constructible
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) : IsClub {α : Ordinal.{u} |
      ZFClass.ReflectsFormulas Φ (isCumulativeFiltration_constructible.coe_subset α)} :=
  isCumulativeFiltration_constructible.isClub_reflectsFormulas Φ

/-- `constructibleClass` is almost universal: every subset of $L$ lies in some $L_\alpha \in L$. -/
theorem isAlmostUniversal_constructibleClass :
    ZFClass.IsAlmostUniversal constructibleClass.{u} :=
  ZFClass.isAlmostUniversal_of_filtration isCumulativeFiltration_constructible.monotone
    isCumulativeFiltration_constructible.iUnion_eq constructible_mem_constructibleClass

/-- Every stage `constructible α` lies in `ZFClass.rankSlice constructibleClass α`. -/
theorem constructible_subset_rankSlice_constructibleClass (α : Ordinal.{u}) :
    constructible α ⊆ ZFClass.rankSlice constructibleClass.{u} α :=
  fun _ hx ↦ ZFClass.mem_rankSlice_iff.mpr
    ⟨constructible_subset_vonNeumann α hx, mem_constructibleClass_of_mem_constructible hx⟩

/-- At every finite ordinal `n : ℕ`, the rank slice `L ∩ V_n` equals `constructible n`. -/
@[simp] theorem rankSlice_constructibleClass_natCast (n : ℕ) :
    ZFClass.rankSlice constructibleClass.{u} (n : Ordinal.{u}) = constructible (n : Ordinal.{u}) :=
  subset_antisymm (constructible_natCast n ▸ ZFClass.rankSlice_subset_vonNeumann _ _)
    (constructible_subset_rankSlice_constructibleClass _)

/-- At stage `ω`, the rank slice `L ∩ V_ω` equals `constructible Ordinal.omega0`. -/
@[simp] theorem rankSlice_constructibleClass_omega0 : ZFClass.rankSlice constructibleClass.{u}
    Ordinal.omega0 = constructible (Ordinal.omega0 : Ordinal.{u}) :=
  subset_antisymm (constructible_omega0 ▸ ZFClass.rankSlice_subset_vonNeumann _ _)
    (constructible_subset_rankSlice_constructibleClass _)

/-! ### Explicit stage bounds and rudimentary closure of $L$ -/

section RudimentaryClosure

/-- The empty set belongs to `constructible α` if and only if `0 < α`. -/
@[simp] theorem empty_mem_constructible_iff {α : Ordinal.{u}} :
    (∅ : ZFSet.{u}) ∈ constructible α ↔ 0 < α := by simp [← Ordinal.toZFSet_zero]

/-- The empty set belongs to `constructibleClass` ($\emptyset \in L$). -/
theorem empty_mem_constructibleClass : (∅ : ZFSet.{u}) ∈ constructibleClass.{u} :=
  Ordinal.toZFSet_zero ▸ toZFSet_mem_constructibleClass 0

/-- `ZFSet.omega` belongs to `constructible α` if and only if `Ordinal.omega0 < α`. -/
@[simp] theorem omega_mem_constructible_iff {α : Ordinal.{u}} :
    (omega : ZFSet.{u}) ∈ constructible α ↔ Ordinal.omega0 < α := by simp [omega_eq_toZFSet_omega0]

/-- `ZFSet.omega` belongs to `constructible (Ordinal.omega0 + 1)` ($\omega \in L_{\omega + 1}$). -/
theorem omega_mem_constructible_omega0_add_one :
    (omega : ZFSet.{u}) ∈ constructible ((Ordinal.omega0 : Ordinal.{u}) + 1) :=
  omega_eq_toZFSet_omega0 ▸ toZFSet_mem_constructible_add_one Ordinal.omega0

/-- `ZFSet.omega` belongs to `constructibleClass` ($\omega \in L$). -/
theorem omega_mem_constructibleClass : (omega : ZFSet.{u}) ∈ constructibleClass.{u} :=
  omega_eq_toZFSet_omega0 ▸ toZFSet_mem_constructibleClass Ordinal.omega0

/-- Over any transitive set `t`, if `x ∈ t`, then `⋃₀ x` (`sUnion x`) belongs to
`t.definablePowerset`, defined by $\exists w,\, w \dot{\in} x \wedge v_0 \dot{\in} w$. -/
theorem sUnion_mem_definablePowerset_of_isTransitive {t x : ZFSet.{u}}
    (ht : t.IsTransitive) (hx : x ∈ t) : sUnion x ∈ t.definablePowerset := by
  have hsub : sUnion x ⊆ t := fun z hz ↦ by
    obtain ⟨w, hwx, hzw⟩ := mem_sUnion.mp hz
    exact ht.mem_trans hzw (ht.mem_trans hwx hx)
  let φ : Language.set.BoundedFormula (t : ZFClass.{u}) 1 :=
    (((&1).bdMem (Term.var (Sum.inl ⟨x, hx⟩))) ⊓ ((&0).bdMem (&1))).ex
  refine mem_definablePowerset_iff_boundedFormula.mpr ⟨hsub, φ, fun z ↦ ?_⟩
  simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, Term.realize_bdMem,
    Term.realize_var, Sum.elim_inl, id_eq]
  exact ⟨fun hz ↦ let ⟨w, hwx, hzw⟩ := mem_sUnion.mp hz; ⟨⟨w, ht.mem_trans hwx hx⟩, hwx, hzw⟩,
    fun ⟨w, hwx, hzw⟩ ↦ mem_sUnion.mpr ⟨w.val, hwx, hzw⟩⟩

/-- Over any transitive set `t`, if `x, y ∈ t`, then `x \ y ∈ t.definablePowerset`. -/
theorem sdiff_mem_definablePowerset_of_isTransitive {t x y : ZFSet.{u}}
    (ht : t.IsTransitive) (hx : x ∈ t) (hy : y ∈ t) : x \ y ∈ t.definablePowerset :=
  sdiff_mem_definablePowerset (ht.subset_definablePowerset hx) (ht.subset_definablePowerset hy)

/-- Over any transitive set `t`, if `x, y ∈ t`, then `x ∪ y ∈ t.definablePowerset`. -/
theorem union_mem_definablePowerset_of_isTransitive {t x y : ZFSet.{u}}
    (ht : t.IsTransitive) (hx : x ∈ t) (hy : y ∈ t) : x ∪ y ∈ t.definablePowerset :=
  union_mem_definablePowerset (ht.subset_definablePowerset hx) (ht.subset_definablePowerset hy)

/-- Over any transitive set `t`, if `x, y ∈ t`, then `x ∩ y ∈ t.definablePowerset`. -/
theorem inter_mem_definablePowerset_of_isTransitive {t x y : ZFSet.{u}}
    (ht : t.IsTransitive) (hx : x ∈ t) (hy : y ∈ t) : x ∩ y ∈ t.definablePowerset :=
  inter_mem_definablePowerset (ht.subset_definablePowerset hx) (ht.subset_definablePowerset hy)

/-- Over any transitive set `t`, if `x, y ∈ t`, then `insert x y ∈ t.definablePowerset`. -/
theorem insert_mem_definablePowerset_of_isTransitive {t x y : ZFSet.{u}}
    (ht : t.IsTransitive) (hx : x ∈ t) (hy : y ∈ t) : insert x y ∈ t.definablePowerset :=
  insert_mem_definablePowerset hx (ht.subset_definablePowerset hy)

/-- For any set `t` and `x, y ∈ t`, `pair x y ∈ t.definablePowerset.definablePowerset`. -/
theorem pair_mem_definablePowerset_definablePowerset {t x y : ZFSet.{u}}
    (hx : x ∈ t) (hy : y ∈ t) : pair x y ∈ t.definablePowerset.definablePowerset :=
  upair_mem_definablePowerset (singleton_mem_definablePowerset hx)
    (upair_mem_definablePowerset hx hy)

private def singletonRelFormula {M : ZFClass.{u}} {n : ℕ}
    (a s : Language.set.Term (M ⊕ Fin n)) : Language.set.BoundedFormula M n :=
  (((Term.var (Sum.inr (Fin.last n))).bdMem (s.liftAt 1 n)).iff
    ((Term.var (Sum.inr (Fin.last n))).bdEqual (a.liftAt 1 n))).all

private lemma realize_singletonRelFormula {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {n : ℕ}
    (a s : Language.set.Term (M ⊕ Fin n)) (xs : Fin n → M) :
    (singletonRelFormula a s).Realize id xs ↔
      (s.realize (Sum.elim id xs)).val = ({(a.realize (Sum.elim id xs)).val} : ZFSet.{u}) := by
  simp only [singletonRelFormula, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    Term.realize_bdMem, BoundedFormula.realize_bdEqual, ZFClass.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_liftAt_one_self, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last, Subtype.ext_iff]
  refine ⟨fun h ↦ ?_, fun h _ ↦ by simp [h]⟩
  ext z; rw [mem_singleton]
  exact ⟨fun hzs ↦ (h ⟨z, hM.mem_of_mem (s.realize (Sum.elim id xs)).property hzs⟩).mp hzs,
    fun hza ↦ hza ▸ (h (a.realize (Sum.elim id xs))).mpr rfl⟩

private def prodDefFormula {M : ZFClass.{u}} (cx cy : M) : Language.set.BoundedFormula M 1 :=
  let vr {k : ℕ} (i : Fin k) : Language.set.Term (M ⊕ Fin k) := Term.var (Sum.inr i)
  let vz := vr (0 : Fin 1).castSucc.castSucc.castSucc.castSucc
  let va := vr (Fin.last 1).castSucc.castSucc.castSucc
  let vb := vr (Fin.last 2).castSucc.castSucc
  let vs := vr (Fin.last 3).castSucc; let vp := vr (Fin.last 4)
  (((((va.bdMem (Term.var (Sum.inl cx))) ⊓ (vb.bdMem (Term.var (Sum.inl cy)))) ⊓
    singletonRelFormula va vs) ⊓ ZFClass.isUpairFormula va vb vp) ⊓
    ZFClass.isUpairFormula vs vp vz).ex.ex.ex.ex

/-- For transitive `t` and `x, y ∈ t`,
`prod x y ∈ t.definablePowerset.definablePowerset.definablePowerset`. -/
theorem prod_mem_definablePowerset_iterate_three_of_isTransitive {t x y : ZFSet.{u}}
    (ht : t.IsTransitive) (hx : x ∈ t) (hy : y ∈ t) :
    prod x y ∈ t.definablePowerset.definablePowerset.definablePowerset := by
  let t₁ := t.definablePowerset; let t₂ := t₁.definablePowerset
  have ht₁ : t₁.IsTransitive := ht.definablePowerset
  have ht₂ : t₂.IsTransitive := ht₁.definablePowerset
  have htt₂ : t ⊆ t₂ := ht.subset_definablePowerset.trans ht₁.subset_definablePowerset
  have ht₁t₂ : t₁ ⊆ t₂ := ht₁.subset_definablePowerset
  have hsub : prod x y ⊆ t₂ := fun z hz ↦ by
    obtain ⟨a, hax, b, hby, rfl⟩ := mem_prod.mp hz
    exact pair_mem_definablePowerset_definablePowerset (ht.mem_trans hax hx) (ht.mem_trans hby hy)
  have ht₂_cls : ZFClass.IsTransitiveClass (t₂ : ZFClass.{u}) :=
    ZFClass.isTransitiveClass_coe_iff.mpr ht₂
  refine mem_definablePowerset_iff_boundedFormula.mpr
    ⟨hsub, prodDefFormula ⟨x, htt₂ hx⟩ ⟨y, htt₂ hy⟩, fun z ↦ ?_⟩
  simp only [prodDefFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_singletonRelFormula (M := (t₂ : ZFClass.{u})) ht₂_cls,
    ZFClass.realize_isUpairFormula (M := (t₂ : ZFClass.{u})) ht₂_cls,
    Term.realize_bdMem, Matrix.cons_val_zero, Term.realize_var, Sum.elim_inl, Sum.elim_inr, id_eq,
    Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨a, hax, b, hby, hpair⟩ := mem_prod.mp hz
    have hat : a ∈ t := ht.mem_trans hax hx; have hbt : b ∈ t := ht.mem_trans hby hy
    exact ⟨⟨a, htt₂ hat⟩, ⟨b, htt₂ hbt⟩, ⟨{a}, ht₁t₂ (singleton_mem_definablePowerset hat)⟩,
      ⟨{a, b}, ht₁t₂ (upair_mem_definablePowerset hat hbt)⟩, ⟨⟨⟨⟨hax, hby⟩, rfl⟩, rfl⟩, hpair⟩⟩
  · rintro ⟨a, b, s, p, ⟨⟨⟨⟨hax, hby⟩, hs⟩, hp⟩, hz⟩⟩
    rw [hz, hs, hp]; exact mem_prod.mpr ⟨a.val, hax, b.val, hby, rfl⟩

/-- Stage bound for singletons: `x ∈ constructible α` implies `{x} ∈ constructible (α + 1)`. -/
theorem singleton_mem_constructible_add_one {x : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ constructible α) : ({x} : ZFSet.{u}) ∈ constructible (α + 1) :=
  constructible_add_one α ▸ singleton_mem_definablePowerset hx

/-- Stage bound for unordered pairs: `x, y ∈ constructible α → {x, y} ∈ constructible (α + 1)`. -/
theorem upair_mem_constructible_add_one {x y : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ constructible α) (hy : y ∈ constructible α) :
    ({x, y} : ZFSet.{u}) ∈ constructible (α + 1) :=
  constructible_add_one α ▸ upair_mem_definablePowerset hx hy

/-- Stage bound for unary unions: `x ∈ constructible α → sUnion x ∈ constructible (α + 1)`. -/
theorem sUnion_mem_constructible_add_one {x : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ constructible α) : sUnion x ∈ constructible (α + 1) :=
  constructible_add_one α ▸
    sUnion_mem_definablePowerset_of_isTransitive (isTransitive_constructible α) hx

/-- Stage bound for set differences: `x, y ∈ constructible α → x \ y ∈ constructible (α + 1)`. -/
theorem sdiff_mem_constructible_add_one {x y : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ constructible α) (hy : y ∈ constructible α) : x \ y ∈ constructible (α + 1) :=
  constructible_add_one α ▸
    sdiff_mem_definablePowerset_of_isTransitive (isTransitive_constructible α) hx hy

/-- Stage bound for binary unions: `x, y ∈ constructible α → x ∪ y ∈ constructible (α + 1)`. -/
theorem union_mem_constructible_add_one {x y : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ constructible α) (hy : y ∈ constructible α) : x ∪ y ∈ constructible (α + 1) :=
  constructible_add_one α ▸
    union_mem_definablePowerset_of_isTransitive (isTransitive_constructible α) hx hy

/-- Stage bound for intersections: `x, y ∈ constructible α → x ∩ y ∈ constructible (α + 1)`. -/
theorem inter_mem_constructible_add_one {x y : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ constructible α) (hy : y ∈ constructible α) : x ∩ y ∈ constructible (α + 1) :=
  constructible_add_one α ▸
    inter_mem_definablePowerset_of_isTransitive (isTransitive_constructible α) hx hy

/-- Stage bound for `insert`: `x, y ∈ constructible α → insert x y ∈ constructible (α + 1)`. -/
theorem insert_mem_constructible_add_one {x y : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ constructible α) (hy : y ∈ constructible α) : insert x y ∈ constructible (α + 1) :=
  constructible_add_one α ▸
    insert_mem_definablePowerset_of_isTransitive (isTransitive_constructible α) hx hy

/-- Ordered-pair stage bound: `x, y ∈ constructible α → pair x y ∈ constructible (α + 1 + 1)`. -/
theorem pair_mem_constructible_add_two {x y : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ constructible α) (hy : y ∈ constructible α) :
    pair x y ∈ constructible (α + 1 + 1) := by
  rw [constructible_add_one, constructible_add_one]
  exact pair_mem_definablePowerset_definablePowerset hx hy

/-- Product stage bound: `x, y ∈ constructible α → prod x y ∈ constructible (α + 1 + 1 + 1)`. -/
theorem prod_mem_constructible_add_three {x y : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ constructible α) (hy : y ∈ constructible α) :
    prod x y ∈ constructible (α + 1 + 1 + 1) := by
  rw [constructible_add_one, constructible_add_one, constructible_add_one]
  exact prod_mem_definablePowerset_iterate_three_of_isTransitive
    (isTransitive_constructible α) hx hy

/-- At every limit ordinal `o > ω`, `(constructible o : ZFClass.{u})` is rudimentarily closed. -/
theorem isRudimentaryClosed_constructible_of_omega0_lt_of_isSuccLimit {o : Ordinal.{u}}
    (hω : Ordinal.omega0 < o) (ho : Order.IsSuccLimit o) :
    ZFClass.IsRudimentaryClosed (constructible o : ZFClass.{u}) := by
  have hpair : ∀ {x y : ZFSet.{u}}, x ∈ constructible o → y ∈ constructible o →
      ∃ γ < o, x ∈ constructible γ ∧ y ∈ constructible γ := fun hx hy ↦ by
    obtain ⟨a, hao, hxa⟩ := (isCumulativeFiltration_constructible.mem_of_isSuccLimit_iff ho).mp hx
    obtain ⟨b, hbo, hyb⟩ := (isCumulativeFiltration_constructible.mem_of_isSuccLimit_iff ho).mp hy
    exact ⟨max a b, max_lt hao hbo, constructible_subset_of_le (le_max_left a b) hxa,
      constructible_subset_of_le (le_max_right a b) hyb⟩
  refine ZFClass.isRudimentaryClosed_iff.mpr
    ⟨empty_mem_constructible_iff.mpr (Ordinal.omega0_pos.trans hω),
      omega_mem_constructible_iff.mpr hω, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy; obtain ⟨γ, hγo, hxγ, hyγ⟩ := hpair hx hy
    have hle : γ + 1 ≤ o := by simpa only [Order.succ_eq_add_one] using (ho.succ_lt hγo).le
    exact constructible_subset_of_le hle (upair_mem_constructible_add_one hxγ hyγ)
  · intro x hx
    obtain ⟨a, hao, hxa⟩ := (isCumulativeFiltration_constructible.mem_of_isSuccLimit_iff ho).mp hx
    have hle : a + 1 ≤ o := by simpa only [Order.succ_eq_add_one] using (ho.succ_lt hao).le
    exact constructible_subset_of_le hle (sUnion_mem_constructible_add_one hxa)
  · intro x y hx hy; obtain ⟨γ, hγo, hxγ, hyγ⟩ := hpair hx hy
    have hle : γ + 1 ≤ o := by simpa only [Order.succ_eq_add_one] using (ho.succ_lt hγo).le
    exact constructible_subset_of_le hle (sdiff_mem_constructible_add_one hxγ hyγ)
  · intro x y hx hy; obtain ⟨γ, hγo, hxγ, hyγ⟩ := hpair hx hy
    have hle : γ + 1 + 1 + 1 ≤ o := by
      simpa only [Order.succ_eq_add_one] using (ho.succ_lt (ho.succ_lt (ho.succ_lt hγo))).le
    exact constructible_subset_of_le hle (prod_mem_constructible_add_three hxγ hyγ)

/-- Closure of `constructibleClass` under unordered pairs `{x, y}`. -/
theorem upair_mem_constructibleClass {x y : ZFSet.{u}}
    (hx : x ∈ constructibleClass.{u}) (hy : y ∈ constructibleClass.{u}) :
    ({x, y} : ZFSet.{u}) ∈ constructibleClass.{u} := by
  obtain ⟨α, hxα, hyα⟩ := exists_mem_constructible_both hx hy
  exact mem_constructibleClass_iff.mpr ⟨α + 1, upair_mem_constructible_add_one hxα hyα⟩

/-- Closure of `constructibleClass` under unary unions `sUnion x`. -/
theorem sUnion_mem_constructibleClass {x : ZFSet.{u}} (hx : x ∈ constructibleClass.{u}) :
    sUnion x ∈ constructibleClass.{u} := by
  obtain ⟨α, hxα⟩ := mem_constructibleClass_iff.mp hx
  exact mem_constructibleClass_iff.mpr ⟨α + 1, sUnion_mem_constructible_add_one hxα⟩

/-- Closure of `constructibleClass` under set differences `x \ y`. -/
theorem sdiff_mem_constructibleClass {x y : ZFSet.{u}}
    (hx : x ∈ constructibleClass.{u}) (hy : y ∈ constructibleClass.{u}) :
    x \ y ∈ constructibleClass.{u} := by
  obtain ⟨α, hxα, hyα⟩ := exists_mem_constructible_both hx hy
  exact mem_constructibleClass_iff.mpr ⟨α + 1, sdiff_mem_constructible_add_one hxα hyα⟩

/-- Closure of `constructibleClass` under Cartesian products `prod x y`. -/
theorem prod_mem_constructibleClass {x y : ZFSet.{u}}
    (hx : x ∈ constructibleClass.{u}) (hy : y ∈ constructibleClass.{u}) :
    prod x y ∈ constructibleClass.{u} := by
  obtain ⟨α, hxα, hyα⟩ := exists_mem_constructible_both hx hy
  exact mem_constructibleClass_iff.mpr ⟨α + 1 + 1 + 1, prod_mem_constructible_add_three hxα hyα⟩

/-- Gödel's constructible universe `constructibleClass` is rudimentarily closed. -/
theorem isRudimentaryClosed_constructibleClass :
    ZFClass.IsRudimentaryClosed constructibleClass.{u} :=
  ZFClass.isRudimentaryClosed_iff.mpr ⟨empty_mem_constructibleClass, omega_mem_constructibleClass,
    fun _ _ ↦ upair_mem_constructibleClass, fun _ ↦ sUnion_mem_constructibleClass,
    fun _ _ ↦ sdiff_mem_constructibleClass, fun _ _ ↦ prod_mem_constructibleClass⟩

/-- Closure of `constructibleClass` under singletons `{x}`. -/
theorem singleton_mem_constructibleClass {x : ZFSet.{u}} (hx : x ∈ constructibleClass.{u}) :
    ({x} : ZFSet.{u}) ∈ constructibleClass.{u} :=
  isRudimentaryClosed_constructibleClass.singleton_mem hx

/-- Closure of `constructibleClass` under binary unions `x ∪ y`. -/
theorem union_mem_constructibleClass {x y : ZFSet.{u}}
    (hx : x ∈ constructibleClass.{u}) (hy : y ∈ constructibleClass.{u}) :
    x ∪ y ∈ constructibleClass.{u} := isRudimentaryClosed_constructibleClass.union_mem hx hy

/-- Closure of `constructibleClass` under binary intersections `x ∩ y`. -/
theorem inter_mem_constructibleClass {x y : ZFSet.{u}}
    (hx : x ∈ constructibleClass.{u}) (hy : y ∈ constructibleClass.{u}) :
    x ∩ y ∈ constructibleClass.{u} := isRudimentaryClosed_constructibleClass.inter_mem hx hy

/-- Closure of `constructibleClass` under `insert x y`. -/
theorem insert_mem_constructibleClass {x y : ZFSet.{u}}
    (hx : x ∈ constructibleClass.{u}) (hy : y ∈ constructibleClass.{u}) :
    insert x y ∈ constructibleClass.{u} := isRudimentaryClosed_constructibleClass.insert_mem hx hy

/-- Closure of `constructibleClass` under Kuratowski ordered pairs `pair x y`. -/
theorem pair_mem_constructibleClass {x y : ZFSet.{u}}
    (hx : x ∈ constructibleClass.{u}) (hy : y ∈ constructibleClass.{u}) :
    pair x y ∈ constructibleClass.{u} := isRudimentaryClosed_constructibleClass.pair_mem hx hy

end RudimentaryClosure

/-! ### Gödel's theorem: relativized $\mathrm{ZF}$ axioms and `IsInnerModel` for $L$ -/

section InnerModel

/-- **Relativized Comprehension in $L$**: Gödel's constructible universe `constructibleClass`
satisfies `ZFClass.SatisfiesComprehension`. -/
theorem satisfiesComprehension_constructibleClass :
    ZFClass.SatisfiesComprehension constructibleClass.{u} := by
  refine ZFClass.satisfiesComprehension_iff.mpr fun x hx φ ↦ ?_
  obtain ⟨β, hxβ⟩ := mem_constructibleClass_iff.mp hx
  obtain ⟨α, hβα, _, φ_α, hφ_α⟩ :=
    isCumulativeFiltration_constructible.exists_gt_restrict_formula_reflects φ β
  have hxα : x ∈ constructible α := constructible_subset_of_le hβα.le hxβ
  have hx_sub : x ⊆ constructible α := (isTransitive_constructible α).subset_of_mem hxα
  let y_φ : ZFSet.{u} := (constructible α).sep fun z ↦
    ∃ hz : z ∈ constructible α, φ_α.Realize (Sum.elim id ![⟨z, hz⟩])
  have hy_φ : y_φ ∈ (constructible α).definablePowerset :=
    mem_definablePowerset_iff.mpr ⟨sep_subset, φ_α, fun _ ↦ by simp [y_φ]⟩
  have hinter : x ∩ y_φ ∈ constructible (α + 1) :=
    constructible_add_one α ▸ inter_mem_definablePowerset
      ((isTransitive_constructible α).subset_definablePowerset hxα) hy_φ
  have heq : x.sep (fun z ↦ ∃ hz : z ∈ constructibleClass.{u},
      φ.Realize (Sum.elim id ![⟨z, hz⟩])) = x ∩ y_φ := by
    ext z; rw [mem_sep, mem_inter]; refine and_congr_right fun hzx ↦ ?_
    have hzα : z ∈ constructible α := hx_sub hzx
    have hzL : z ∈ constructibleClass.{u} := coe_constructible_subset_constructibleClass α hzα
    have hincl : Set.inclusion (isCumulativeFiltration_constructible.coe_subset α) ∘
        ![⟨z, hzα⟩] = ![⟨z, hzL⟩] := funext (Fin.forall_fin_one.mpr rfl)
    simp only [y_φ, mem_sep, hzα, hzL, exists_true_left, true_and, hφ_α ![⟨z, hzα⟩], hincl]
  exact mem_constructibleClass_iff.mpr ⟨α + 1, heq ▸ hinter⟩

/-- **Relativized Power Set in $L$**: `constructibleClass` satisfies `ZFClass.SatisfiesPowerset`. -/
theorem satisfiesPowerset_constructibleClass :
    ZFClass.SatisfiesPowerset constructibleClass.{u} :=
  isAlmostUniversal_constructibleClass.satisfiesPowerset isTransitiveClass_constructibleClass
    satisfiesComprehension_constructibleClass

/-- **Relativized Replacement in $L$**: `constructibleClass` satisfies `SatisfiesReplacement`. -/
theorem satisfiesReplacement_constructibleClass :
    ZFClass.SatisfiesReplacement constructibleClass.{u} :=
  isAlmostUniversal_constructibleClass.satisfiesReplacement
    satisfiesComprehension_constructibleClass

/-- **Gödel's Theorem ($\mathrm{ZF}$-Model Form)**: `constructibleClass` satisfies `IsZFModel`. -/
theorem isZFModel_constructibleClass : ZFClass.IsZFModel constructibleClass.{u} :=
  ZFClass.isZFModel_of_isAlmostUniversal isTransitiveClass_constructibleClass
    isRudimentaryClosed_constructibleClass isAlmostUniversal_constructibleClass
    satisfiesComprehension_constructibleClass

/-- **Gödel's Inner-Model Theorem**: `constructibleClass` is an inner model of $\mathrm{ZF}$. -/
theorem isInnerModel_constructibleClass : ZFClass.IsInnerModel constructibleClass.{u} :=
  ⟨isZFModel_constructibleClass, isAlmostUniversal_constructibleClass,
    toZFSet_mem_constructibleClass⟩

/-- Gödel's constructible universe `constructibleClass` is a proper class (not set-sized in `V`). -/
theorem constructibleClass_notCMem_univ : constructibleClass.{u} ᶜ∉ (.univ : ZFClass.{u}) :=
  isInnerModel_constructibleClass.notCMem_univ

/-- No individual constructible stage `(constructible o : ZFClass.{u})` is almost universal. -/
@[simp] theorem not_isAlmostUniversal_constructible (o : Ordinal.{u}) :
    ¬ ZFClass.IsAlmostUniversal (constructible o : ZFClass.{u}) := by
  intro halm; obtain ⟨b, hb, hsub⟩ := halm (constructible o) fun _ hz ↦ hz
  exact ((rank_constructible o ▸ rank_mono hsub).trans_lt
    (rank_constructible o ▸ rank_lt_of_mem hb)).false

/-- No individual constructible stage `(constructible o : ZFClass.{u})` is an inner model. -/
@[simp] theorem not_isInnerModel_constructible (o : Ordinal.{u}) :
    ¬ ZFClass.IsInnerModel (constructible o : ZFClass.{u}) :=
  fun h ↦ (lt_irrefl o) (toZFSet_mem_constructible_iff.mp (h.toZFSet_mem o))

end InnerModel

end ZFSet

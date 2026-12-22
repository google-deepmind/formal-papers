module

public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Linear Valuations, Leaf Spaces, Adapted Bases, and Algebra Valuations

Valuation-like functions (`LinearValuation`) on vector spaces over division rings and
multiplicative-additive valuations (`AlgebraValuation`) on commutative algebras over fields,
providing the core algebraic foundations of Newton–Okounkov theory.

## Main declarations

* `LinearValuation`, `comap`, `restrict`, `filtration`, `strictFiltration`, `leaf`, `leafMk`,
  `valueSet`, `IsAdaptedBasis`, `isAdaptedBasis_iff_map_eq_inf`,
  `IsAdaptedBasis.exists_mem_support_map_eq`, `isAdaptedBasis_iff_exists_mem_support_map_eq`,
  `isAdaptedBasis_iff_filtration_eq_span`, `IsAdaptedBasis.filtrationBasis`,
  `IsAdaptedBasis.strictFiltrationBasis`, `exists_isAdaptedBasis_and_not`, `HasOneDimLeaves`,
  `adaptedBasisOfSection`, `ncard_valueSet_eq_finrank_iff_hasOneDimLeaves`.
* `AlgebraValuation`, `toAddValuation`, `ofAddValuation`, `isDomain`, `semigroup`,
  `restrictSubalgebra`, `valuationSubring`, `leafLinearEquivResidueField`,
  `hasOneDimLeaves_iff_surjective_algebraMap_residueField`.

## References

* Alexey Yashunsky, Dmitrii Tabalin, *Value distributions for read-once polynomials on finite
  fields*, arXiv:2608.00081 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-- A linear valuation on a left `k`-vector space `E` over `k` with values in `WithTop Γ`. -/
structure LinearValuation (k E Γ : Type*) [DivisionRing k] [AddCommGroup E] [Module k E]
    [LinearOrder Γ] where
  /-- The underlying valuation map `E → WithTop Γ`. -/
  toFun : E → WithTop Γ
  /-- The zero vector has valuation `⊤`. -/
  map_zero' : toFun 0 = ⊤
  /-- Any vector of valuation `⊤` is zero. -/
  eq_zero_of_map_eq_top' : ∀ {x : E}, toFun x = ⊤ → x = 0
  /-- Ultrametric subadditivity `min (v x) (v y) ≤ v (x + y)`. -/
  min_le_map_add' : ∀ x y : E, min (toFun x) (toFun y) ≤ toFun (x + y)
  /-- Invariance under nonzero scalar multiplication. -/
  map_smul_ne_zero' : ∀ {c : k}, c ≠ 0 → ∀ x : E, toFun (c • x) = toFun x

namespace LinearValuation
section DivisionRing
variable {k E F Γ : Type*} [DivisionRing k] [AddCommGroup E] [Module k E]
  [AddCommGroup F] [Module k F] [LinearOrder Γ]

/-- `LinearValuation k E Γ` coerces to functions `E → WithTop Γ`. -/
instance instFunLike : FunLike (LinearValuation k E Γ) E (WithTop Γ) where
  coe v := v.toFun; coe_injective v₁ v₂ h := by cases v₁; cases v₂; congr

/-- Coercion of a `LinearValuation` to a function agrees with `toFun`. -/
@[simp, grind =] lemma toFun_eq_coe (v : LinearValuation k E Γ) : v.toFun = v := rfl

/-- Evaluating `LinearValuation.mk f ...` at `x` returns `f x`. -/
@[simp, grind =] lemma mk_apply (f : E → WithTop Γ) (h0 htop hadd hsmul) (x : E) :
    (LinearValuation.mk f h0 htop hadd hsmul : LinearValuation k E Γ) x = f x := rfl

/-- Two linear valuations are equal if they agree pointwise on `E`. -/
@[ext] theorem ext {v₁ v₂ : LinearValuation k E Γ} (h : ∀ x, v₁ x = v₂ x) : v₁ = v₂ :=
  DFunLike.ext _ _ h

/-- A linear valuation maps `0` to `⊤`. -/
@[simp, grind =] theorem map_zero (v : LinearValuation k E Γ) : v 0 = ⊤ := v.map_zero'

/-- A vector has valuation `⊤` if and only if it is `0`. -/
@[simp, grind =] theorem map_eq_top_iff (v : LinearValuation k E Γ) {x : E} : v x = ⊤ ↔ x = 0 :=
  ⟨v.eq_zero_of_map_eq_top', fun hx ↦ hx ▸ v.map_zero⟩

/-- A vector has valuation different from `⊤` if and only if it is nonzero. -/
theorem map_ne_top_iff (v : LinearValuation k E Γ) {x : E} : v x ≠ ⊤ ↔ x ≠ 0 := v.map_eq_top_iff.not

/-- Every nonzero vector has a finite valuation `(γ : WithTop Γ)` for some `γ : Γ`. -/
theorem exists_coe_eq_of_ne_zero (v : LinearValuation k E Γ) {x : E} (hx : x ≠ 0) :
    ∃ γ : Γ, v x = (γ : WithTop Γ) :=
  (WithTop.ne_top_iff_exists.mp (v.map_ne_top_iff.mpr hx)).imp fun _ h ↦ h.symm

/-- Ultrametric inequality for addition: `min (v x) (v y) ≤ v (x + y)`. -/
theorem min_le_map_add (v : LinearValuation k E Γ) (x y : E) : min (v x) (v y) ≤ v (x + y) :=
  v.min_le_map_add' x y

/-- Nonzero scalar multiplication preserves a linear valuation. -/
@[simp, grind =] theorem map_smul_of_ne_zero (v : LinearValuation k E Γ) {c : k} (hc : c ≠ 0)
    (x : E) : v (c • x) = v x := v.map_smul_ne_zero' hc x

/-- Scalar multiplication never decreases a linear valuation: `v x ≤ v (c • x)`. -/
theorem le_map_smul (v : LinearValuation k E Γ) (c : k) (x : E) : v x ≤ v (c • x) := by
  by_cases hc : c = 0 <;> simp [hc]

/-- Negation preserves a linear valuation. -/
@[simp, grind =] theorem map_neg (v : LinearValuation k E Γ) (x : E) : v (-x) = v x := by
  rw [← neg_one_smul k x, v.map_smul_of_ne_zero (neg_ne_zero.mpr one_ne_zero)]

/-- Symmetry of a linear valuation on differences: `v (x - y) = v (y - x)`. -/
theorem map_sub_swap (v : LinearValuation k E Γ) (x y : E) : v (x - y) = v (y - x) := by
  rw [← neg_sub, v.map_neg]

/-- Ultrametric inequality for subtraction: `min (v x) (v y) ≤ v (x - y)`. -/
theorem min_le_map_sub (v : LinearValuation k E Γ) (x y : E) : min (v x) (v y) ≤ v (x - y) := by
  simpa [sub_eq_add_neg] using v.min_le_map_add x (-y)

/-- If `γ ≤ v x` and `γ ≤ v y`, then `γ ≤ v (x + y)`. -/
theorem le_map_add (v : LinearValuation k E Γ) {x y : E} {γ : WithTop Γ}
    (hx : γ ≤ v x) (hy : γ ≤ v y) : γ ≤ v (x + y) := le_trans (le_min hx hy) (v.min_le_map_add x y)

/-- If `γ < v x` and `γ < v y`, then `γ < v (x + y)`. -/
theorem lt_map_add (v : LinearValuation k E Γ) {x y : E} {γ : WithTop Γ}
    (hx : γ < v x) (hy : γ < v y) : γ < v (x + y) :=
  lt_of_lt_of_le (lt_min hx hy) (v.min_le_map_add x y)

/-- If `γ ≤ v (f i)` for all `i ∈ s`, then `γ ≤ v (∑ i ∈ s, f i)`. -/
theorem le_map_sum (v : LinearValuation k E Γ) {ι : Type*} {s : Finset ι} {f : ι → E}
    {γ : WithTop Γ} (hf : ∀ i ∈ s, γ ≤ v (f i)) : γ ≤ v (∑ i ∈ s, f i) := by classical
  induction s using Finset.cons_induction with | empty => simp | cons a t _ ih =>
    rw [Finset.sum_cons]; exact v.le_map_add (hf a (by simp)) (ih fun i hi ↦ hf i (by simp [hi]))

/-- If `γ < ⊤` and `γ < v (f i)` for all `i ∈ s`, then `γ < v (∑ i ∈ s, f i)`. -/
theorem lt_map_sum (v : LinearValuation k E Γ) {ι : Type*} {s : Finset ι} {f : ι → E}
    {γ : WithTop Γ} (hγ : γ < ⊤) (hf : ∀ i ∈ s, γ < v (f i)) : γ < v (∑ i ∈ s, f i) := by classical
  induction s using Finset.cons_induction with | empty => simpa using hγ | cons a t _ ih =>
    rw [Finset.sum_cons]; exact v.lt_map_add (hf a (by simp)) (ih fun i hi ↦ hf i (by simp [hi]))

/-- Strict ultrametric equality on the left: if `v x < v y`, then `v (x + y) = v x`. -/
theorem map_add_eq_left_of_lt (v : LinearValuation k E Γ) {x y : E} (h : v x < v y) :
    v (x + y) = v x := by
  refine le_antisymm ?_ (le_trans (min_eq_left_of_lt h).ge (v.min_le_map_add x y))
  have h1 := v.min_le_map_add (x + y) (-y); rw [add_neg_cancel_right, v.map_neg] at h1
  exact (min_cases (v (x + y)) (v y)).elim (fun ⟨hm, _⟩ ↦ hm ▸ h1)
    fun ⟨hm, _⟩ ↦ False.elim ((not_le_of_gt h) (hm ▸ h1))

/-- Strict ultrametric equality on the right: if `v y < v x`, then `v (x + y) = v y`. -/
theorem map_add_eq_right_of_lt (v : LinearValuation k E Γ) {x y : E} (h : v y < v x) :
    v (x + y) = v y := by rw [add_comm, v.map_add_eq_left_of_lt h]

/-- When `v x ≠ v y`, the valuation of `x + y` equals `min (v x) (v y)`. -/
theorem map_add_of_ne (v : LinearValuation k E Γ) {x y : E} (h : v x ≠ v y) :
    v (x + y) = min (v x) (v y) :=
  h.lt_or_gt.elim (fun hlt ↦ by rw [v.map_add_eq_left_of_lt hlt, min_eq_left_of_lt hlt])
    (fun hgt ↦ by rw [v.map_add_eq_right_of_lt hgt, min_eq_right_of_lt hgt])

/-- If `i₀ ∈ s` has `f i₀ ≠ 0` and strictly minimizes `v ∘ f`, `v (∑ i ∈ s, f i) = v (f i₀)`. -/
theorem map_sum_eq_of_lt (v : LinearValuation k E Γ) {ι : Type*} {s : Finset ι} {f : ι → E}
    {i₀ : ι} (hi₀ : i₀ ∈ s) (h0 : f i₀ ≠ 0) (hlt : ∀ i ∈ s, i ≠ i₀ → v (f i₀) < v (f i)) :
    v (∑ i ∈ s, f i) = v (f i₀) := by classical
  rw [← Finset.add_sum_erase s f hi₀]
  exact v.map_add_eq_left_of_lt (v.lt_map_sum (lt_top_iff_ne_top.mpr (v.map_ne_top_iff.mpr h0))
    fun i hi ↦ hlt i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))

/-- Any family of nonzero vectors with pairwise distinct valuations is `k`-linearly independent. -/
theorem linearIndependent_of_injective (v : LinearValuation k E Γ) {ι : Type*} {e : ι → E}
    (he : ∀ i, e i ≠ 0) (hinj : Function.Injective (fun i ↦ v (e i))) : LinearIndependent k e := by
  classical
  refine linearIndependent_iff'.mpr fun s g hsum i hi ↦ by_contradiction fun hgi ↦ ?_
  let t := s.filter fun j ↦ g j ≠ 0; have hsum' : ∑ j ∈ t, g j • e j = 0 := by
    rw [← hsum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : g j = 0 <;> simp [hj]
  obtain ⟨m, hmt, hmin⟩ := t.exists_min_image (fun j ↦ v (g j • e j)) ⟨i, by simp [t, hi, hgi]⟩
  have hval : ∀ j ∈ t, v (g j • e j) = v (e j) := fun j hj ↦
    v.map_smul_of_ne_zero (Finset.mem_filter.mp hj).2 (e j)
  have h := v.map_sum_eq_of_lt (f := fun j ↦ g j • e j) hmt
    (smul_ne_zero (Finset.mem_filter.mp hmt).2 (he m)) fun j hjt hjm ↦
      lt_of_le_of_ne (hmin j hjt) (by rw [hval m hmt, hval j hjt]; exact fun h ↦ hjm (hinj h.symm))
  rw [hsum', v.map_zero, hval m hmt, eq_comm, v.map_eq_top_iff] at h; exact he m h

/-- Pullback of a linear valuation along an injective `k`-linear map `φ : F →ₗ[k] E`. -/
def comap (v : LinearValuation k E Γ) (φ : F →ₗ[k] E) (hφ : Function.Injective φ) :
    LinearValuation k F Γ where
  toFun x := v (φ x); map_zero' := by rw [φ.map_zero, v.map_zero]
  eq_zero_of_map_eq_top' hx := hφ ((v.map_eq_top_iff.mp hx).trans φ.map_zero.symm)
  min_le_map_add' x y := by rw [φ.map_add]; exact v.min_le_map_add (φ x) (φ y)
  map_smul_ne_zero' hc x := by rw [φ.map_smul, v.map_smul_of_ne_zero hc]

/-- Coercion of `v.comap φ hφ` to a function equals `fun x ↦ v (φ x)`. -/
theorem comap_def (v : LinearValuation k E Γ) (φ : F →ₗ[k] E) (hφ : Function.Injective φ) :
    ⇑(v.comap φ hφ) = fun x ↦ v (φ x) := rfl

/-- Evaluating `v.comap φ hφ` at `x` gives `v (φ x)`. -/
@[simp, grind =] theorem comap_apply (v : LinearValuation k E Γ) (φ : F →ₗ[k] E)
    (hφ : Function.Injective φ) (x : F) : v.comap φ hφ x = v (φ x) := rfl

/-- Restriction of a linear valuation to a `k`-submodule `W ≤ E`. -/
def restrict (v : LinearValuation k E Γ) (W : Submodule k E) : LinearValuation k W Γ :=
  v.comap W.subtype W.injective_subtype

/-- Definitional unfolding of `v.restrict W` as `v.comap W.subtype W.injective_subtype`. -/
theorem restrict_def (v : LinearValuation k E Γ) (W : Submodule k E) :
    v.restrict W = v.comap W.subtype W.injective_subtype := rfl

/-- Evaluating `v.restrict W` at `x : W` gives `v x.1`. -/
@[simp, grind =] theorem restrict_apply (v : LinearValuation k E Γ) (W : Submodule k E) (x : W) :
    v.restrict W x = v x.val := rfl

/-- The descending filtration submodule `E_{≥ γ} = {x : E | (γ : WithTop Γ) ≤ v x}`. -/
def filtration (v : LinearValuation k E Γ) (γ : Γ) : Submodule k E where
  carrier := {x : E | (γ : WithTop Γ) ≤ v x}; zero_mem' := by simp
  add_mem' hx hy := v.le_map_add hx hy; smul_mem' c _ hx := le_trans hx (v.le_map_smul c _)

/-- The underlying set of `v.filtration γ` is `{x : E | (γ : WithTop Γ) ≤ v x}`. -/
theorem filtration_def (v : LinearValuation k E Γ) (γ : Γ) :
    (v.filtration γ : Set E) = {x : E | (γ : WithTop Γ) ≤ v x} := rfl

/-- Membership characterization for `v.filtration γ`. -/
@[simp, grind =] theorem mem_filtration_iff (v : LinearValuation k E Γ) {γ : Γ} {x : E} :
    x ∈ v.filtration γ ↔ (γ : WithTop Γ) ≤ v x := Iff.rfl

/-- The filtration `γ ↦ v.filtration γ` is antitone in `γ`. -/
theorem antitone_filtration (v : LinearValuation k E Γ) : Antitone v.filtration :=
  fun _ _ hγ _ hx ↦ le_trans (WithTop.coe_le_coe.mpr hγ) hx

/-- The filtration of `v.comap φ hφ` is the submodule comap of `v.filtration γ` along `φ`. -/
theorem comap_filtration (v : LinearValuation k E Γ) (φ : F →ₗ[k] E) (hφ : Function.Injective φ)
    (γ : Γ) : (v.comap φ hφ).filtration γ = (v.filtration γ).comap φ := rfl

/-- The filtration of `v.restrict W` is the pullback of `v.filtration γ` to `W`. -/
theorem restrict_filtration (v : LinearValuation k E Γ) (W : Submodule k E) (γ : Γ) :
    (v.restrict W).filtration γ = (v.filtration γ).comap W.subtype := rfl

/-- The strict descending filtration submodule `E_{> γ} = {x : E | (γ : WithTop Γ) < v x}`. -/
def strictFiltration (v : LinearValuation k E Γ) (γ : Γ) : Submodule k E where
  carrier := {x : E | (γ : WithTop Γ) < v x}; zero_mem' := by simp [WithTop.coe_lt_top]
  add_mem' hx hy := v.lt_map_add hx hy; smul_mem' c _ hx := lt_of_lt_of_le hx (v.le_map_smul c _)

/-- The underlying set of `v.strictFiltration γ` is `{x : E | (γ : WithTop Γ) < v x}`. -/
theorem strictFiltration_def (v : LinearValuation k E Γ) (γ : Γ) :
    (v.strictFiltration γ : Set E) = {x : E | (γ : WithTop Γ) < v x} := rfl

/-- Membership characterization for `v.strictFiltration γ`. -/
@[simp, grind =] theorem mem_strictFiltration_iff (v : LinearValuation k E Γ) {γ : Γ} {x : E} :
    x ∈ v.strictFiltration γ ↔ (γ : WithTop Γ) < v x := Iff.rfl

/-- The strict filtration `v.strictFiltration γ` is contained in `v.filtration γ`. -/
theorem strictFiltration_le_filtration (v : LinearValuation k E Γ) (γ : Γ) :
    v.strictFiltration γ ≤ v.filtration γ := fun _ hx ↦ le_of_lt (v.mem_strictFiltration_iff.mp hx)

/-- The strict filtration `γ ↦ v.strictFiltration γ` is antitone in `γ`. -/
theorem antitone_strictFiltration (v : LinearValuation k E Γ) : Antitone v.strictFiltration :=
  fun _ _ hγ _ hx ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr hγ) hx

/-- If `γ < δ`, then `v.filtration δ ≤ v.strictFiltration γ`. -/
theorem filtration_le_strictFiltration_of_lt (v : LinearValuation k E Γ) {γ δ : Γ} (h : γ < δ) :
    v.filtration δ ≤ v.strictFiltration γ := fun _ hx ↦ lt_of_lt_of_le (WithTop.coe_lt_coe.mpr h) hx

/-- The strict filtration of `v.comap φ hφ` is the submodule comap along `φ`. -/
theorem comap_strictFiltration (v : LinearValuation k E Γ) (φ : F →ₗ[k] E)
    (hφ : Function.Injective φ) (γ : Γ) :
    (v.comap φ hφ).strictFiltration γ = (v.strictFiltration γ).comap φ := rfl

/-- The strict filtration of `v.restrict W` is the pullback of `v.strictFiltration γ` to `W`. -/
theorem restrict_strictFiltration (v : LinearValuation k E Γ) (W : Submodule k E) (γ : Γ) :
    (v.restrict W).strictFiltration γ = (v.strictFiltration γ).comap W.subtype := rfl

/-- The graded leaf space `E_{≥ γ} / E_{> γ}` of `v` at `γ : Γ`. -/
abbrev leaf (v : LinearValuation k E Γ) (γ : Γ) : Type _ :=
  v.filtration γ ⧸ (v.strictFiltration γ).comap (v.filtration γ).subtype

/-- Canonical quotient projection `E_{≥ γ} →ₗ[k] v.leaf γ`. -/
def leafMk (v : LinearValuation k E Γ) (γ : Γ) : v.filtration γ →ₗ[k] v.leaf γ :=
  Submodule.mkQ ((v.strictFiltration γ).comap (v.filtration γ).subtype)

/-- Definitional unfolding of `v.leafMk γ` as the canonical quotient map `Submodule.mkQ`. -/
theorem leafMk_def (v : LinearValuation k E Γ) (γ : Γ) :
    v.leafMk γ = Submodule.mkQ ((v.strictFiltration γ).comap (v.filtration γ).subtype) := rfl

/-- The quotient projection `v.leafMk γ` is surjective. -/
theorem leafMk_surjective (v : LinearValuation k E Γ) (γ : Γ) :
    Function.Surjective (v.leafMk γ) := Submodule.mkQ_surjective _

/-- `v.leafMk γ x = 0` if and only if `(γ : WithTop Γ) < v x.1`. -/
@[simp, grind =] theorem leafMk_eq_zero_iff (v : LinearValuation k E Γ) {γ : Γ}
    {x : v.filtration γ} : v.leafMk γ x = 0 ↔ (γ : WithTop Γ) < v x.val :=
  Submodule.Quotient.mk_eq_zero _

/-- `v.leafMk γ x ≠ 0` if and only if `v x.1 = (γ : WithTop Γ)`. -/
theorem leafMk_ne_zero_iff (v : LinearValuation k E Γ) {γ : Γ} {x : v.filtration γ} :
    v.leafMk γ x ≠ 0 ↔ v x.val = (γ : WithTop Γ) := by
  rw [Ne, v.leafMk_eq_zero_iff, not_lt]; exact ⟨fun h ↦ le_antisymm h x.property, fun h ↦ h.le⟩

/-- Canonical `k`-linear map on graded leaves induced by an injective linear map `φ : F →ₗ[k] E`. -/
def comapLeafMap (v : LinearValuation k E Γ) (φ : F →ₗ[k] E) (hφ : Function.Injective φ) (γ : Γ) :
    (v.comap φ hφ).leaf γ →ₗ[k] v.leaf γ := Submodule.mapQ _ _
  { toFun := fun x ↦ ⟨φ x.val, x.property⟩, map_add' :=
    fun x y ↦ Subtype.ext (φ.map_add x.val y.val)
    map_smul' := fun c x ↦ Subtype.ext (φ.map_smul c x.val) } fun _ hx ↦ hx

/-- Action of `v.comapLeafMap φ hφ γ` on a quotient class `(v.comap φ hφ).leafMk γ x`. -/
@[simp, grind =] theorem comapLeafMap_leafMk (v : LinearValuation k E Γ) (φ : F →ₗ[k] E)
    (hφ : Function.Injective φ) (γ : Γ) (x : (v.comap φ hφ).filtration γ) :
    v.comapLeafMap φ hφ γ ((v.comap φ hφ).leafMk γ x) = v.leafMk γ ⟨φ x.val, x.property⟩ := rfl

/-- The induced map `(v.comap φ hφ).leaf γ →ₗ[k] v.leaf γ` on graded leaves is injective. -/
theorem comapLeafMap_injective (v : LinearValuation k E Γ) (φ : F →ₗ[k] E)
    (hφ : Function.Injective φ) (γ : Γ) : Function.Injective (v.comapLeafMap φ hφ γ) := by
  intro u w huw; obtain ⟨x, rfl⟩ := (v.comap φ hφ).leafMk_surjective γ u
  obtain ⟨y, rfl⟩ := (v.comap φ hφ).leafMk_surjective γ w; rw [← sub_eq_zero, ← LinearMap.map_sub,
    ← LinearMap.map_sub, v.comapLeafMap_leafMk, v.leafMk_eq_zero_iff] at huw
  rwa [← sub_eq_zero, ← LinearMap.map_sub, (v.comap φ hφ).leafMk_eq_zero_iff]

/-- Canonical `k`-linear map `(v.restrict W).leaf γ →ₗ[k] v.leaf γ` for a submodule `W ≤ E`. -/
def restrictLeafMap (v : LinearValuation k E Γ) (W : Submodule k E) (γ : Γ) :
    (v.restrict W).leaf γ →ₗ[k] v.leaf γ := v.comapLeafMap W.subtype W.injective_subtype γ

/-- Definitional unfolding of `v.restrictLeafMap W γ` via `comapLeafMap`. -/
theorem restrictLeafMap_def (v : LinearValuation k E Γ) (W : Submodule k E) (γ : Γ) :
    v.restrictLeafMap W γ = v.comapLeafMap W.subtype W.injective_subtype γ := rfl

/-- Action of `v.restrictLeafMap W γ` on a quotient class `(v.restrict W).leafMk γ x`. -/
@[simp, grind =] theorem restrictLeafMap_leafMk (v : LinearValuation k E Γ) (W : Submodule k E)
    (γ : Γ) (x : (v.restrict W).filtration γ) :
    v.restrictLeafMap W γ ((v.restrict W).leafMk γ x) = v.leafMk γ ⟨x.val.val, x.property⟩ := rfl

/-- For any submodule `W ≤ E`, `(v.restrict W).leaf γ →ₗ[k] v.leaf γ` is injective. -/
theorem restrictLeafMap_injective (v : LinearValuation k E Γ) (W : Submodule k E) (γ : Γ) :
    Function.Injective (v.restrictLeafMap W γ) := v.comapLeafMap_injective _ W.injective_subtype γ

/-- When `v.filtration γ ≤ W`, `(v.restrict W).leaf γ` is canonically isomorphic to `v.leaf γ`. -/
noncomputable def restrictLeafEquivOfLe (v : LinearValuation k E Γ) {W : Submodule k E} {γ : Γ}
    (hW : v.filtration γ ≤ W) : (v.restrict W).leaf γ ≃ₗ[k] v.leaf γ :=
  LinearEquiv.ofBijective (v.restrictLeafMap W γ) ⟨v.restrictLeafMap_injective W γ, fun q ↦ by
    obtain ⟨x, rfl⟩ := v.leafMk_surjective γ q
    exact ⟨(v.restrict W).leafMk γ ⟨⟨x.val, hW x.property⟩, x.property⟩, rfl⟩⟩

/-- `v.restrictLeafEquivOfLe hW` applies the underlying map `v.restrictLeafMap W γ`. -/
@[simp, grind =] theorem restrictLeafEquivOfLe_apply (v : LinearValuation k E Γ)
    {W : Submodule k E} {γ : Γ} (hW : v.filtration γ ≤ W) (u : (v.restrict W).leaf γ) :
    v.restrictLeafEquivOfLe hW u = v.restrictLeafMap W γ u := rfl

/-- The value set `Φ(E) = {γ : Γ | ∃ x : E, v x = (γ : WithTop Γ)}` of attained finite values. -/
def valueSet (v : LinearValuation k E Γ) : Set Γ := {γ : Γ | ∃ x : E, v x = (γ : WithTop Γ)}

/-- Definitional unfolding of `v.valueSet`. -/
theorem valueSet_def (v : LinearValuation k E Γ) :
    v.valueSet = {γ : Γ | ∃ x : E, v x = (γ : WithTop Γ)} := rfl

/-- Membership characterization for `v.valueSet`. -/
@[simp, grind =] theorem mem_valueSet_iff (v : LinearValuation k E Γ) {γ : Γ} :
    γ ∈ v.valueSet ↔ ∃ x : E, v x = (γ : WithTop Γ) := Iff.rfl

/-- The value set of `v.comap φ hφ` is a subset of `v.valueSet`. -/
theorem comap_valueSet_subset (v : LinearValuation k E Γ) (φ : F →ₗ[k] E)
    (hφ : Function.Injective φ) : (v.comap φ hφ).valueSet ⊆ v.valueSet := fun _ ⟨x, hx⟩ ↦ ⟨φ x, hx⟩

/-- The value set of `v.restrict W` is a subset of `v.valueSet`. -/
theorem restrict_valueSet_subset (v : LinearValuation k E Γ) (W : Submodule k E) :
    (v.restrict W).valueSet ⊆ v.valueSet := v.comap_valueSet_subset W.subtype W.injective_subtype

/-- The graded leaf `v.leaf γ` is nontrivial if and only if `γ` belongs to `v.valueSet`. -/
theorem nontrivial_leaf_iff_mem_valueSet (v : LinearValuation k E Γ) {γ : Γ} :
    Nontrivial (v.leaf γ) ↔ γ ∈ v.valueSet := by
  rw [nontrivial_iff_exists_ne (0 : v.leaf γ), v.mem_valueSet_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨v.leafMk γ ⟨x, hx.ge⟩, v.leafMk_ne_zero_iff.mpr hx⟩⟩
  obtain ⟨x, rfl⟩ := v.leafMk_surjective γ u; exact ⟨x.val, v.leafMk_ne_zero_iff.mp hu⟩

/-- The graded leaf `v.leaf γ` is a subsingleton if and only if `γ ∉ v.valueSet`. -/
theorem subsingleton_leaf_iff_notMem_valueSet (v : LinearValuation k E Γ) {γ : Γ} :
    Subsingleton (v.leaf γ) ↔ γ ∉ v.valueSet := by
  rw [← not_nontrivial_iff_subsingleton, v.nontrivial_leaf_iff_mem_valueSet]

/-- `b` is adapted to `v` if `γ ≤ v x ↔ ∀ i ∈ (b.repr x).support, γ ≤ v (b i)` for all `γ, x`. -/
def IsAdaptedBasis (v : LinearValuation k E Γ) {ι : Type*} (b : Module.Basis ι k E) : Prop :=
  ∀ (γ : Γ) (x : E), (γ : WithTop Γ) ≤ v x ↔ ∀ i ∈ (b.repr x).support, (γ : WithTop Γ) ≤ v (b i)

/-- Definitional unfolding of `v.IsAdaptedBasis b`. -/
theorem isAdaptedBasis_def (v : LinearValuation k E Γ) {ι : Type*} (b : Module.Basis ι k E) :
    v.IsAdaptedBasis b ↔ ∀ (γ : Γ) (x : E),
      (γ : WithTop Γ) ≤ v x ↔ ∀ i ∈ (b.repr x).support, (γ : WithTop Γ) ≤ v (b i) := Iff.rfl

/-- `b` is adapted to `v` iff filtration membership of `x` holds coordinatewise in `b`. -/
@[grind =] theorem isAdaptedBasis_iff (v : LinearValuation k E Γ) {ι : Type*}
    (b : Module.Basis ι k E) : v.IsAdaptedBasis b ↔ ∀ (γ : Γ) (x : E),
      x ∈ v.filtration γ ↔ ∀ i ∈ (b.repr x).support, b i ∈ v.filtration γ := Iff.rfl

/-- `b` is adapted to `v` iff `v x = (b.repr x).support.inf (fun i ↦ v (b i))` for all `x : E`. -/
theorem isAdaptedBasis_iff_map_eq_inf (v : LinearValuation k E Γ) {ι : Type*}
    (b : Module.Basis ι k E) :
    v.IsAdaptedBasis b ↔ ∀ x : E, v x = (b.repr x).support.inf fun i ↦ v (b i) := by
  refine ⟨fun hb x ↦ le_antisymm ?_ ?_, fun h γ x ↦ by rw [h x, Finset.le_inf_iff]⟩
  · cases hvx : v x with
    | top => simp [v.map_eq_top_iff.mp hvx]
    | coe γ => exact Finset.le_inf ((hb γ x).mp hvx.symm.le)
  · have hx : ∑ i ∈ (b.repr x).support, (b.repr x) i • b i = x := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr x
    exact (v.le_map_sum fun i hi ↦ (Finset.inf_le (f := fun j ↦ v (b j)) hi).trans
      (v.le_map_smul _ _)).trans_eq (congrArg v hx)

/-- For an adapted basis `b` and `x ≠ 0`, some `i ∈ (b.repr x).support` attains `v x = v (b i)`. -/
theorem IsAdaptedBasis.exists_mem_support_map_eq {v : LinearValuation k E Γ} {ι : Type*}
    {b : Module.Basis ι k E} (hb : v.IsAdaptedBasis b) {x : E} (hx : x ≠ 0) :
    ∃ i ∈ (b.repr x).support, v x = v (b i) ∧ ∀ j ∈ (b.repr x).support, v (b i) ≤ v (b j) := by
  obtain ⟨i, hi, hmin⟩ := (b.repr x).support.exists_min_image (fun j ↦ v (b j))
    (Finsupp.support_nonempty_iff.mpr (b.repr.map_ne_zero_iff.mpr hx))
  exact ⟨i, hi, ((v.isAdaptedBasis_iff_map_eq_inf b).mp hb x).trans
    (le_antisymm (Finset.inf_le hi) (Finset.le_inf hmin)), hmin⟩

/-- `b` is adapted to `v` iff for every `x ≠ 0`, `v x = min {v (b i) | i ∈ (b.repr x).support}`. -/
theorem isAdaptedBasis_iff_exists_mem_support_map_eq (v : LinearValuation k E Γ) {ι : Type*}
    (b : Module.Basis ι k E) : v.IsAdaptedBasis b ↔ ∀ x : E, x ≠ 0 →
      ∃ i ∈ (b.repr x).support, v x = v (b i) ∧ ∀ j ∈ (b.repr x).support, v (b i) ≤ v (b j) :=
  ⟨fun hb _ ↦ hb.exists_mem_support_map_eq, fun h ↦ (v.isAdaptedBasis_iff_map_eq_inf b).mpr fun x ↦
    (eq_or_ne x 0).elim (fun hx ↦ by simp [hx]) fun hx ↦
      let ⟨i, hi, hvx, hmin⟩ := h x hx
      hvx.trans (le_antisymm (Finset.le_inf hmin) (Finset.inf_le hi))⟩

/-- `b` is adapted to `v` iff every `v.filtration γ` is spanned by `{b i | γ ≤ v (b i)}`. -/
theorem isAdaptedBasis_iff_filtration_eq_span (v : LinearValuation k E Γ) {ι : Type*}
    (b : Module.Basis ι k E) : v.IsAdaptedBasis b ↔
      ∀ γ : Γ, v.filtration γ = Submodule.span k (b '' {i : ι | (γ : WithTop Γ) ≤ v (b i)}) := by
  simp_rw [v.isAdaptedBasis_def, SetLike.ext_iff, v.mem_filtration_iff, b.mem_span_image,
    Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq]

/-- For an adapted basis `b`, strict filtration membership holds coordinatewise in `b`. -/
theorem IsAdaptedBasis.mem_strictFiltration_iff {v : LinearValuation k E Γ} {ι : Type*}
    {b : Module.Basis ι k E} (hb : v.IsAdaptedBasis b) (γ : Γ) (x : E) :
    x ∈ v.strictFiltration γ ↔ ∀ i ∈ (b.repr x).support, (γ : WithTop Γ) < v (b i) := by
  rw [v.mem_strictFiltration_iff, (v.isAdaptedBasis_iff_map_eq_inf b).mp hb x,
    Finset.lt_inf_iff (WithTop.coe_lt_top γ)]

/-- For an adapted basis `b`, `(b i)_{γ ≤ v (b i)}` forms a `k`-basis of `v.filtration γ`. -/
noncomputable def IsAdaptedBasis.filtrationBasis {v : LinearValuation k E Γ} {ι : Type*}
    {b : Module.Basis ι k E} (hb : v.IsAdaptedBasis b) (γ : Γ) :
    Module.Basis {i : ι // (γ : WithTop Γ) ≤ v (b i)} k (v.filtration γ) :=
  (Module.Basis.span (b.linearIndependent.comp Subtype.val Subtype.val_injective)).map <|
    LinearEquiv.ofEq _ (v.filtration γ) <| by
      ext x; simp [Set.range_comp, b.mem_span_image, Set.subset_def, hb γ x]

/-- Coercing `hb.filtrationBasis γ i` into `E` yields `b i.1`. -/
@[simp, grind =] theorem IsAdaptedBasis.coe_filtrationBasis_apply {v : LinearValuation k E Γ}
    {ι : Type*} {b : Module.Basis ι k E} (hb : v.IsAdaptedBasis b) (γ : Γ)
    (i : {i : ι // (γ : WithTop Γ) ≤ v (b i)}) :
    ((hb.filtrationBasis γ i : v.filtration γ) : E) = b i.val := by simp [filtrationBasis]

/-- For an adapted basis `b`, `(b i)_{γ < v (b i)}` forms a `k`-basis of `v.strictFiltration γ`. -/
noncomputable def IsAdaptedBasis.strictFiltrationBasis {v : LinearValuation k E Γ} {ι : Type*}
    {b : Module.Basis ι k E} (hb : v.IsAdaptedBasis b) (γ : Γ) :
    Module.Basis {i : ι // (γ : WithTop Γ) < v (b i)} k (v.strictFiltration γ) :=
  (Module.Basis.span (b.linearIndependent.comp Subtype.val Subtype.val_injective)).map <|
    LinearEquiv.ofEq _ (v.strictFiltration γ) <| by
      ext x; simp [Set.range_comp, b.mem_span_image, Set.subset_def, hb.mem_strictFiltration_iff]

/-- Coercing `hb.strictFiltrationBasis γ i` into `E` yields `b i.1`. -/
@[simp, grind =] theorem IsAdaptedBasis.coe_strictFiltrationBasis_apply {v : LinearValuation k E Γ}
    {ι : Type*} {b : Module.Basis ι k E} (hb : v.IsAdaptedBasis b) (γ : Γ)
    (i : {i : ι // (γ : WithTop Γ) < v (b i)}) :
    ((hb.strictFiltrationBasis γ i : v.strictFiltration γ) : E) = b i.val := by
  simp [strictFiltrationBasis]

/-- `v` has leaves of dimension at most one over `k` if every nonzero leaf vector spans its leaf. -/
def HasOneDimLeaves (v : LinearValuation k E Γ) : Prop :=
  ∀ (γ : Γ) ⦃u w : v.leaf γ⦄, u ≠ 0 → ∃ c : k, w = c • u

/-- Definitional unfolding of `v.HasOneDimLeaves`. -/
@[grind =] theorem hasOneDimLeaves_iff (v : LinearValuation k E Γ) :
    v.HasOneDimLeaves ↔ ∀ (γ : Γ) ⦃u w : v.leaf γ⦄, u ≠ 0 → ∃ c : k, w = c • u := Iff.rfl

/-- Having leaves of dimension at most one transfers along any injective `k`-linear map. -/
theorem HasOneDimLeaves.comap {v : LinearValuation k E Γ} (hv : v.HasOneDimLeaves)
    (φ : F →ₗ[k] E) (hφ : Function.Injective φ) : (v.comap φ hφ).HasOneDimLeaves := fun γ _ w hu ↦
  let hinj := v.comapLeafMap_injective φ hφ γ
  (hv γ (w := v.comapLeafMap φ hφ γ w)
    (fun h0 ↦ hu (hinj (h0.trans (LinearMap.map_zero _).symm)))).imp
    fun _ hc ↦ hinj (by rw [LinearMap.map_smul, ← hc])

/-- Any submodule of a space with leaves of dimension at most one inherits `HasOneDimLeaves`. -/
theorem HasOneDimLeaves.restrict {v : LinearValuation k E Γ} (hv : v.HasOneDimLeaves)
    (W : Submodule k E) : (v.restrict W).HasOneDimLeaves := hv.comap W.subtype W.injective_subtype

/-- Under `HasOneDimLeaves`, `v y = γ` and `γ ≤ v x` imply `γ < v (x - c • y)` for some `c : k`. -/
theorem HasOneDimLeaves.exists_lt_map_sub_smul {v : LinearValuation k E Γ}
    (hv : v.HasOneDimLeaves) {γ : Γ} {x y : E} (hx : (γ : WithTop Γ) ≤ v x)
    (hy : v y = (γ : WithTop Γ)) : ∃ c : k, (γ : WithTop Γ) < v (x - c • y) :=
  (hv γ (w := v.leafMk γ ⟨x, hx⟩) (v.leafMk_ne_zero_iff.mpr hy)).imp fun c hc ↦
    (v.leafMk_eq_zero_iff (x := ⟨x, hx⟩ - c • ⟨y, hy.ge⟩)).mp
      (by rw [LinearMap.map_sub, LinearMap.map_smul, hc, sub_self])
end DivisionRing

section Field
variable {k E Γ : Type*} [Field k] [AddCommGroup E] [Module k E] [LinearOrder Γ]
/-- Over a field `k`, `v.HasOneDimLeaves` iff every leaf is finite-dimensional of `finrank ≤ 1`. -/
theorem hasOneDimLeaves_iff_finite_and_finrank_le_one (v : LinearValuation k E Γ) :
    v.HasOneDimLeaves ↔ ∀ γ : Γ, Module.Finite k (v.leaf γ) ∧ Module.finrank k (v.leaf γ) ≤ 1 := by
  refine ⟨fun hv γ ↦ ?_, fun h γ u w hu ↦ ?_⟩
  · by_cases hnt : Nontrivial (v.leaf γ)
    · obtain ⟨u, hu⟩ := exists_ne (0 : v.leaf γ)
      have hspan : Submodule.span k ({u} : Set (v.leaf γ)) = ⊤ := eq_top_iff.mpr fun w _ ↦
        let ⟨c, hc⟩ := hv γ hu (w := w); hc ▸ Submodule.smul_mem _ c (Submodule.subset_span rfl)
      exact ⟨⟨⟨{u}, by simpa using hspan⟩⟩,
        finrank_le_one u fun w ↦ (hv γ hu (w := w)).imp fun _ h ↦ h.symm⟩
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact ⟨inferInstance, by simp [Module.finrank_eq_zero_of_subsingleton]⟩
  · have _ : Module.Finite k (v.leaf γ) := (h γ).1
    obtain ⟨u₀, hu₀⟩ := (finrank_le_one_iff (K := k) (V := v.leaf γ)).mp (h γ).2
    obtain ⟨a, rfl⟩ := hu₀ u; obtain ⟨b, rfl⟩ := hu₀ w
    exact ⟨b * a⁻¹, by rw [mul_smul, inv_smul_smul₀ (fun ha0 ↦ hu (by simp [ha0]))]⟩

private lemma finrank_leaf_eq_zero_iff (v : LinearValuation k E Γ) [FiniteDimensional k E]
    {γ : Γ} : Module.finrank k (v.leaf γ) = 0 ↔ γ ∉ v.valueSet := by
  rw [Module.finrank_zero_iff, v.subsingleton_leaf_iff_notMem_valueSet]

private lemma one_le_finrank_leaf_iff (v : LinearValuation k E Γ) [FiniteDimensional k E]
    {γ : Γ} : 1 ≤ Module.finrank k (v.leaf γ) ↔ γ ∈ v.valueSet := by
  rw [Nat.one_le_iff_ne_zero, Ne, finrank_leaf_eq_zero_iff v, Classical.not_not]

/-- On a finite-dimensional `k`-vector space `E`, the value set `v.valueSet` is finite. -/
theorem finite_valueSet (v : LinearValuation k E Γ) [FiniteDimensional k E] :
    v.valueSet.Finite := by
  refine Set.finite_coe_iff.mp (v.linearIndependent_of_injective
    (e := fun γ : v.valueSet ↦ γ.property.choose)
    (fun γ ↦ v.map_ne_top_iff.mp (by rw [γ.property.choose_spec]; exact WithTop.coe_ne_top))
    fun γ₁ γ₂ h ↦ Subtype.ext <| by
      dsimp only at h; rwa [γ₁.property.choose_spec, γ₂.property.choose_spec,
        WithTop.coe_eq_coe] at h).finite

private lemma finrank_eq_sum_of_forall_mem_finset (s : Finset Γ) :
    ∀ {G : Type*} [AddCommGroup G] [Module k G] [FiniteDimensional k G]
      (v : LinearValuation k G Γ), (∀ x : G, x ≠ 0 → ∃ γ ∈ s, v x = (γ : WithTop Γ)) →
      Module.finrank k G = ∑ γ ∈ s, Module.finrank k (v.leaf γ) := by classical
  induction s using Finset.strongInduction with | H s ih =>
    intro G _ _ _ v hs; rcases s.eq_empty_or_nonempty with rfl | hne
    · have _ : Subsingleton G := ⟨fun x y ↦ by_contradiction fun hxy ↦
        let ⟨γ, hγ, _⟩ := hs (x - y) (sub_ne_zero.mpr hxy); Finset.notMem_empty γ hγ⟩
      simp [Module.finrank_eq_zero_of_subsingleton]
    · let m := s.min' hne; let W := v.strictFiltration m
      have htop : v.filtration m = ⊤ := eq_top_iff.mpr fun x _ ↦ by
        by_cases hx : x = 0; · simp [hx]
        · obtain ⟨γ, hγs, hvx⟩ := hs x hx
          exact (WithTop.coe_le_coe.mpr (s.min'_le γ hγs)).trans_eq hvx.symm
      have hsW : ∀ x : W, x ≠ 0 → ∃ γ ∈ s.erase m, (v.restrict W) x = (γ : WithTop Γ) :=
        fun x hx ↦ let ⟨γ, hγs, hvx⟩ := hs x.val (fun h ↦ hx (Subtype.ext h))
          ⟨γ, Finset.mem_erase.mpr ⟨(WithTop.coe_lt_coe.mp (hvx ▸ x.property)).ne', hγs⟩, hvx⟩
      let e : (W.comap (v.filtration m).subtype) ≃ₗ[k] W :=
        { toFun := fun x ↦ ⟨x.val.val, x.property⟩, map_add' := fun _ _ ↦ rfl, map_smul' :=
          fun _ _ ↦ rfl
          invFun := fun y ↦ ⟨⟨y.val, v.strictFiltration_le_filtration m y.property⟩, y.property⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have hleaf_m : Module.finrank k (v.leaf m) + Module.finrank k W = Module.finrank k G := by
        have hq := Submodule.finrank_quotient_add_finrank (W.comap (v.filtration m).subtype)
        have htop' : Module.finrank k (v.filtration m) = Module.finrank k G := by
          rw [htop]; exact LinearEquiv.finrank_eq Submodule.topEquiv
        rwa [e.finrank_eq, htop'] at hq
      rw [← Finset.add_sum_erase _ _ (s.min'_mem hne), ← hleaf_m, add_right_inj,
        ih (s.erase m) (Finset.erase_ssubset (s.min'_mem hne)) (v.restrict W) hsW]
      exact Finset.sum_congr rfl fun γ hγ ↦
        (v.restrictLeafEquivOfLe (v.filtration_le_strictFiltration_of_lt
          (lt_of_le_of_ne (s.min'_le γ (Finset.mem_of_mem_erase hγ))
            (Finset.ne_of_mem_erase hγ).symm))).finrank_eq

/-- Filtration dimension formula: `Module.finrank k E` sums `finrank k (v.leaf γ)` over `Φ(E)`. -/
theorem finrank_eq_sum_finrank_leaf (v : LinearValuation k E Γ) [FiniteDimensional k E] :
    Module.finrank k E = ∑ γ ∈ v.finite_valueSet.toFinset, Module.finrank k (v.leaf γ) :=
  finrank_eq_sum_of_forall_mem_finset v.finite_valueSet.toFinset v fun x hx ↦
    (v.exists_coe_eq_of_ne_zero hx).imp fun _ hγ ↦ ⟨v.finite_valueSet.mem_toFinset.mpr ⟨x, hγ⟩, hγ⟩

/-- On a finite-dimensional `k`-vector space `E`, `v.valueSet.ncard ≤ Module.finrank k E`. -/
theorem ncard_valueSet_le_finrank (v : LinearValuation k E Γ) [FiniteDimensional k E] :
    v.valueSet.ncard ≤ Module.finrank k E := by
  rw [Set.ncard_eq_toFinset_card v.valueSet v.finite_valueSet, v.finrank_eq_sum_finrank_leaf,
    Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun γ hγ ↦
    (one_le_finrank_leaf_iff v).mpr (v.finite_valueSet.mem_toFinset.mp hγ)

/-- Under `FiniteDimensional k E` and `v.HasOneDimLeaves`, `v.valueSet.ncard = finrank k E`. -/
theorem ncard_valueSet_eq_finrank_of_hasOneDimLeaves (v : LinearValuation k E Γ)
    [FiniteDimensional k E] (hv : v.HasOneDimLeaves) : v.valueSet.ncard = Module.finrank k E := by
  rw [Set.ncard_eq_toFinset_card v.valueSet v.finite_valueSet, v.finrank_eq_sum_finrank_leaf,
    Finset.card_eq_sum_ones]; refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hle := ((v.hasOneDimLeaves_iff_finite_and_finrank_le_one.mp hv) γ).2
  have hge := (one_le_finrank_leaf_iff v).mpr (v.finite_valueSet.mem_toFinset.mp hγ); omega

/-- On a finite-dimensional `E`, `v.valueSet.ncard = Module.finrank k E ↔ v.HasOneDimLeaves`. -/
theorem ncard_valueSet_eq_finrank_iff_hasOneDimLeaves (v : LinearValuation k E Γ)
    [FiniteDimensional k E] : v.valueSet.ncard = Module.finrank k E ↔ v.HasOneDimLeaves := by
  refine ⟨fun heq ↦ v.hasOneDimLeaves_iff_finite_and_finrank_le_one.mpr ?_,
    v.ncard_valueSet_eq_finrank_of_hasOneDimLeaves⟩
  have hsum : ∑ γ ∈ v.finite_valueSet.toFinset, 1 =
      ∑ γ ∈ v.finite_valueSet.toFinset, Module.finrank k (v.leaf γ) := by
    rw [← Finset.card_eq_sum_ones, ← Set.ncard_eq_toFinset_card v.valueSet v.finite_valueSet,
      heq, v.finrank_eq_sum_finrank_leaf]
  have hall_eq := (Finset.sum_eq_sum_iff_of_le fun γ hγ ↦
    (one_le_finrank_leaf_iff v).mpr (v.finite_valueSet.mem_toFinset.mp hγ)).mp hsum
  refine fun γ ↦ ⟨inferInstance, ?_⟩; by_cases hγ : γ ∈ v.valueSet
  · exact (hall_eq γ (v.finite_valueSet.mem_toFinset.mpr hγ)).symm.le
  · rw [(finrank_leaf_eq_zero_iff v).mpr hγ]; exact Nat.zero_le 1

/-- When `FiniteDimensional k E` and `v.HasOneDimLeaves`, any section of `v` forms a `k`-basis. -/
noncomputable def adaptedBasisOfSection (v : LinearValuation k E Γ) [FiniteDimensional k E]
    (hv : v.HasOneDimLeaves) (b : v.valueSet → E)
    (hb : ∀ γ : v.valueSet, v (b γ) = (γ.val : WithTop Γ)) : Module.Basis v.valueSet k E := by
  have hli : LinearIndependent k b := v.linearIndependent_of_injective
    (fun γ ↦ v.map_ne_top_iff.mp (hb γ ▸ WithTop.coe_ne_top))
    fun γ₁ γ₂ h ↦ Subtype.ext <| by dsimp only at h; rwa [hb γ₁, hb γ₂, WithTop.coe_eq_coe] at h
  refine Module.Basis.mk hli (top_le_iff.mpr ?_)
  let _ : Fintype v.valueSet := v.finite_valueSet.fintype
  have hcard_eq : Fintype.card v.valueSet = Module.finrank k E := by
    rw [← v.ncard_valueSet_eq_finrank_of_hasOneDimLeaves hv,
      Set.ncard_eq_toFinset_card v.valueSet v.finite_valueSet, Set.Finite.card_toFinset]
  exact Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans hcard_eq)

/-- Evaluating `v.adaptedBasisOfSection hv b hb` at `γ` returns `b γ`. -/
@[simp, grind =] theorem adaptedBasisOfSection_apply (v : LinearValuation k E Γ)
    [FiniteDimensional k E] (hv : v.HasOneDimLeaves) (b : v.valueSet → E)
    (hb : ∀ γ : v.valueSet, v (b γ) = (γ.val : WithTop Γ)) (γ : v.valueSet) :
    v.adaptedBasisOfSection hv b hb γ = b γ := by unfold adaptedBasisOfSection; simp

/-- Every basis constructed via `adaptedBasisOfSection` is an adapted basis for `v`. -/
theorem isAdaptedBasis_adaptedBasisOfSection (v : LinearValuation k E Γ) [FiniteDimensional k E]
    (hv : v.HasOneDimLeaves) (b : v.valueSet → E)
    (hb : ∀ γ : v.valueSet, v (b γ) = (γ.val : WithTop Γ)) :
    v.IsAdaptedBasis (v.adaptedBasisOfSection hv b hb) := by classical
  set B := v.adaptedBasisOfSection hv b hb
  refine (v.isAdaptedBasis_iff_map_eq_inf B).mpr fun x ↦ ?_
  rcases (B.repr x).support.eq_empty_or_nonempty with hemp | hne
  · simp [B.repr.map_eq_zero_iff.mp (Finsupp.support_eq_empty.mp hemp)]
  · obtain ⟨m, hms, hmin⟩ := (B.repr x).support.exists_min_image (fun j ↦ v (B j)) hne
    have hvs : ∀ j ∈ (B.repr x).support, v ((B.repr x) j • B j) = v (B j) := fun j hj ↦
      v.map_smul_of_ne_zero (Finsupp.mem_support_iff.mp hj) (B j)
    have hsum : ∑ j ∈ (B.repr x).support, (B.repr x) j • B j = x := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using B.linearCombination_repr x
    have hvx := v.map_sum_eq_of_lt (f := fun j ↦ (B.repr x) j • B j) hms
      (v.map_ne_top_iff.mp (by rw [hvs m hms, v.adaptedBasisOfSection_apply, hb]; simp))
      fun j hj hjm ↦ lt_of_le_of_ne (by rw [hvs m hms, hvs j hj]; exact hmin j hj) fun h ↦ hjm <|
        Subtype.ext <| WithTop.coe_eq_coe.mp <| by
          rw [hvs m hms, hvs j hj] at h; simpa [B, hb] using h.symm
    exact (congrArg v hsum).symm.trans (hvx.trans ((hvs m hms).trans
      (le_antisymm (Finset.le_inf hmin) (Finset.inf_le hms))))
end Field
/-- Witness on `Fin 2 → k`: `Pi.basisFun k (Fin 2)` is adapted while `(![1, 0], ![1, 1])` is not. -/
theorem exists_isAdaptedBasis_and_not (k : Type*) [DivisionRing k] :
    ∃ (v : LinearValuation k (Fin 2 → k) ℤ) (b₀ b₁ : Module.Basis (Fin 2) k (Fin 2 → k)),
      v.IsAdaptedBasis b₀ ∧ ¬ v.IsAdaptedBasis b₁ := by classical
  let b₀ : Module.Basis (Fin 2) k (Fin 2 → k) := Pi.basisFun k (Fin 2)
  let v : LinearValuation k (Fin 2 → k) ℤ :=
    { toFun := fun u ↦ (b₀.repr u).support.inf fun i ↦ ((i : ℕ) : WithTop ℤ), map_zero' := by simp
      eq_zero_of_map_eq_top' hx := b₀.repr.map_eq_zero_iff.mp <| Finsupp.support_eq_empty.mp <|
        Finset.eq_empty_of_forall_notMem fun i hi ↦
          WithTop.coe_ne_top (eq_top_iff.mpr (hx ▸ Finset.inf_le hi))
      min_le_map_add' := fun u w ↦ by simpa only [LinearEquiv.map_add] using
        Finset.inf_union.symm.le.trans (Finset.inf_mono Finsupp.support_add)
      map_smul_ne_zero' := fun hc u ↦ by rw [LinearEquiv.map_smul, Finsupp.support_smul_eq hc] }
  let e : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k) :=
    { toFun := fun u ↦ ![u 0 + u 1, u 1], invFun := fun u ↦ ![u 0 - u 1, u 1]
      map_add' := fun u w ↦ by ext i; fin_cases i <;> simp [add_add_add_comm]
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [mul_add]
      left_inv := fun u ↦ by ext i; fin_cases i <;> simp
      right_inv := fun u ↦ by ext i; fin_cases i <;> simp }
  have hvb₀ : ∀ i : Fin 2, v (b₀ i) = ((i : ℕ) : WithTop ℤ) := fun i ↦ by
    change ((b₀.repr (b₀ i)).support.inf _) = _; simp
  refine ⟨v, b₀, b₀.map e, (v.isAdaptedBasis_iff_map_eq_inf b₀).mpr fun u ↦
    Finset.inf_congr rfl fun i _ ↦ (hvb₀ i).symm, fun hb₁ ↦ ?_⟩
  have hle := (hb₁ 1 (b₀ 1)).mp (by simp [hvb₀ 1]) 0 (by simp [b₀, e])
  rw [show (b₀.map e) 0 = b₀ 0 by ext i; fin_cases i <;> simp [b₀, e], hvb₀ 0] at hle
  exact absurd (WithTop.coe_le_coe.mp hle) (by omega)
end LinearValuation

/-- A `k`-algebra valuation on `A`: a linear valuation satisfying `v 1 = 0` and `map_mul`. -/
structure AlgebraValuation (k A Γ : Type*) [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] extends LinearValuation k A Γ where
  /-- The multiplicative identity has valuation `0`. -/
  map_one' : toFun 1 = 0
  /-- Multiplicativity `v (x * y) = v x + v y`. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x + toFun y

namespace AlgebraValuation
section CommRing
variable {k A Γ : Type*} [Field k] [CommRing A] [Algebra k A]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
/-- `AlgebraValuation k A Γ` coerces to functions `A → WithTop Γ`. -/
instance instFunLike : FunLike (AlgebraValuation k A Γ) A (WithTop Γ) where
  coe v := v.toFun
  coe_injective v₁ v₂ h := by cases v₁; cases v₂; congr; exact LinearValuation.ext (congrFun h)

/-- The coerced function of `v.toLinearValuation` equals the coerced function of `v`. -/
@[grind =] lemma coe_toLinearValuation (v : AlgebraValuation k A Γ) :
    ⇑v.toLinearValuation = ⇑v := rfl

/-- Evaluating `v.toLinearValuation` at `x` gives `v x`. -/
@[simp, grind =] lemma toLinearValuation_apply (v : AlgebraValuation k A Γ) (x : A) :
    v.toLinearValuation x = v x := rfl

/-- Two algebra valuations are equal if they agree pointwise on `A`. -/
@[ext] theorem ext {v₁ v₂ : AlgebraValuation k A Γ} (h : ∀ x, v₁ x = v₂ x) : v₁ = v₂ :=
  DFunLike.ext _ _ h

/-- An algebra valuation maps `0` to `⊤`. -/
@[simp, grind =] theorem map_zero (v : AlgebraValuation k A Γ) : v 0 = ⊤ := v.map_zero'

/-- An element of `A` has valuation `⊤` if and only if it is `0`. -/
@[simp, grind =] theorem map_eq_top_iff (v : AlgebraValuation k A Γ) {x : A} : v x = ⊤ ↔ x = 0 :=
  v.toLinearValuation.map_eq_top_iff

/-- An element of `A` has valuation different from `⊤` if and only if it is nonzero. -/
theorem map_ne_top_iff (v : AlgebraValuation k A Γ) {x : A} : v x ≠ ⊤ ↔ x ≠ 0 :=
  v.toLinearValuation.map_ne_top_iff

/-- An algebra valuation maps `1` to `0`. -/
@[simp, grind =] theorem map_one (v : AlgebraValuation k A Γ) : v 1 = 0 := v.map_one'

/-- An algebra valuation is additive on products: `v (x * y) = v x + v y`. -/
@[simp, grind =] theorem map_mul (v : AlgebraValuation k A Γ) (x y : A) : v (x * y) = v x + v y :=
  v.map_mul' x y

/-- Ultrametric inequality for addition: `min (v x) (v y) ≤ v (x + y)`. -/
theorem min_le_map_add (v : AlgebraValuation k A Γ) (x y : A) : min (v x) (v y) ≤ v (x + y) :=
  v.min_le_map_add' x y

/-- Nonzero scalar multiplication preserves an algebra valuation. -/
@[simp, grind =] theorem map_smul_of_ne_zero (v : AlgebraValuation k A Γ) {c : k} (hc : c ≠ 0)
    (x : A) : v (c • x) = v x := v.map_smul_ne_zero' hc x

/-- Negation preserves an algebra valuation. -/
@[simp, grind =] theorem map_neg (v : AlgebraValuation k A Γ) (x : A) : v (-x) = v x :=
  v.toLinearValuation.map_neg x

/-- Any nonzero scalar embedded via `algebraMap k A` has valuation `0`. -/
@[simp, grind =] theorem map_algebraMap_of_ne_zero (v : AlgebraValuation k A Γ) {c : k}
    (hc : c ≠ 0) : v (algebraMap k A c) = 0 := by
  rw [← mul_one (algebraMap k A c), ← Algebra.smul_def, v.map_smul_of_ne_zero hc, v.map_one]

/-- Underlying Mathlib `AddValuation A (WithTop Γ)` of an `AlgebraValuation`. -/
def toAddValuation (v : AlgebraValuation k A Γ) : AddValuation A (WithTop Γ) :=
  AddValuation.of v v.map_zero v.map_one v.min_le_map_add v.map_mul

/-- Definitional unfolding of `v.toAddValuation`. -/
theorem toAddValuation_def (v : AlgebraValuation k A Γ) :
    v.toAddValuation = AddValuation.of v v.map_zero v.map_one v.min_le_map_add v.map_mul := rfl

/-- Evaluating `v.toAddValuation` at `x` gives `v x`. -/
@[simp, grind =] theorem toAddValuation_apply (v : AlgebraValuation k A Γ) (x : A) :
    v.toAddValuation x = v x := rfl

/-- Build an `AlgebraValuation` from an `AddValuation` separating `0` and trivial on `kˣ`. -/
def ofAddValuation (w : AddValuation A (WithTop Γ)) (heq_zero : ∀ {x : A}, w x = ⊤ → x = 0)
    (halg : ∀ {c : k}, c ≠ 0 → w (algebraMap k A c) = 0) : AlgebraValuation k A Γ where
  toFun := w; map_zero' := w.map_zero; eq_zero_of_map_eq_top' := heq_zero
  min_le_map_add' := w.map_add; map_one' := w.map_one; map_mul' := w.map_mul
  map_smul_ne_zero' hc x := by rw [Algebra.smul_def, w.map_mul, halg hc, zero_add]

/-- Evaluating `ofAddValuation w heq_zero halg` at `x` gives `w x`. -/
@[simp, grind =] theorem ofAddValuation_apply (w : AddValuation A (WithTop Γ))
    (heq_zero : ∀ {x : A}, w x = ⊤ → x = 0)
    (halg : ∀ {c : k}, c ≠ 0 → w (algebraMap k A c) = 0) (x : A) :
    (ofAddValuation w heq_zero halg : AlgebraValuation k A Γ) x = w x := rfl

/-- An algebra valuation maps powers `x ^ n` to `n • v x`. -/
@[simp, grind =] theorem map_pow (v : AlgebraValuation k A Γ) (x : A) (n : ℕ) :
    v (x ^ n) = n • v x := v.toAddValuation.map_pow x n

/-- An algebra valuation maps finite products `∏ i ∈ s, f i` to `∑ i ∈ s, v (f i)`. -/
@[simp, grind =] theorem map_prod (v : AlgebraValuation k A Γ) {ι : Type*} (s : Finset ι)
    (f : ι → A) : v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by classical
  induction s using Finset.cons_induction with | empty => simp | cons a t _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons, v.map_mul, ih]

/-- Any commutative `k`-algebra admitting an `AlgebraValuation` is nontrivial. -/
theorem nontrivial (v : AlgebraValuation k A Γ) : Nontrivial A :=
  ⟨⟨1, 0, fun h10 ↦ WithTop.zero_ne_top (v.map_one.symm.trans (h10 ▸ v.map_zero))⟩⟩

/-- Any commutative `k`-algebra admitting an `AlgebraValuation` is an integral domain. -/
theorem isDomain (v : AlgebraValuation k A Γ) : IsDomain A := by
  have _ : Nontrivial A := v.nontrivial
  have _ : NoZeroDivisors A := ⟨fun {x y} hxy ↦ by_contradiction fun h ↦ by
    push Not at h; obtain ⟨γ₁, hγ₁⟩ := v.toLinearValuation.exists_coe_eq_of_ne_zero h.1
    obtain ⟨γ₂, hγ₂⟩ := v.toLinearValuation.exists_coe_eq_of_ne_zero h.2
    have htop : v (x * y) = ⊤ := hxy ▸ v.map_zero; rw [v.toLinearValuation_apply] at hγ₁ hγ₂
    rw [v.map_mul, hγ₁, hγ₂, ← WithTop.coe_add] at htop; exact WithTop.coe_ne_top htop⟩
  exact NoZeroDivisors.to_isDomain A

/-- The valuation semigroup `S(v, A) = {γ : Γ | ∃ f : A, v f = γ}` as an `AddSubmonoid Γ`. -/
def semigroup (v : AlgebraValuation k A Γ) : AddSubmonoid Γ where
  carrier := v.valueSet; zero_mem' := ⟨1, v.map_one⟩
  add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨x * y, by
    rw [v.toLinearValuation_apply] at hx hy ⊢; rw [v.map_mul, hx, hy, WithTop.coe_add]⟩

/-- The carrier set of `v.semigroup` equals `v.valueSet`. -/
@[simp, grind =] theorem coe_semigroup (v : AlgebraValuation k A Γ) :
    (v.semigroup : Set Γ) = v.valueSet := rfl

/-- Membership characterization for `v.semigroup`. -/
theorem mem_semigroup_iff (v : AlgebraValuation k A Γ) {γ : Γ} :
    γ ∈ v.semigroup ↔ ∃ x : A, v x = (γ : WithTop Γ) := Iff.rfl

/-- Pullback of a `k`-algebra valuation along an injective `k`-algebra homomorphism. -/
def comapAlgHom {B : Type*} [CommRing B] [Algebra k B] (v : AlgebraValuation k A Γ)
    (φ : B →ₐ[k] A) (hφ : Function.Injective φ) : AlgebraValuation k B Γ where
  toLinearValuation := v.toLinearValuation.comap φ.toLinearMap hφ
  map_one' := by change v (φ 1) = 0; rw [_root_.map_one φ, v.map_one]
  map_mul' x y := by change v (φ (x * y)) = v (φ x) + v (φ y); rw [_root_.map_mul φ, v.map_mul]

/-- Evaluating `v.comapAlgHom φ hφ` at `x` gives `v (φ x)`. -/
@[simp, grind =] theorem comapAlgHom_apply {B : Type*} [CommRing B] [Algebra k B]
    (v : AlgebraValuation k A Γ) (φ : B →ₐ[k] A) (hφ : Function.Injective φ) (x : B) :
    v.comapAlgHom φ hφ x = v (φ x) := rfl

/-- Restriction of a `k`-algebra valuation to a `k`-subalgebra `S : Subalgebra k A`. -/
def restrictSubalgebra (v : AlgebraValuation k A Γ) (S : Subalgebra k A) :
    AlgebraValuation k S Γ := v.comapAlgHom S.val Subtype.val_injective

/-- Definitional unfolding of `v.restrictSubalgebra S` via `comapAlgHom`. -/
theorem restrictSubalgebra_def (v : AlgebraValuation k A Γ) (S : Subalgebra k A) :
    v.restrictSubalgebra S = v.comapAlgHom S.val Subtype.val_injective := rfl

/-- Evaluating `v.restrictSubalgebra S` at `x : S` gives `v x.1`. -/
@[simp, grind =] theorem restrictSubalgebra_apply (v : AlgebraValuation k A Γ)
    (S : Subalgebra k A) (x : S) : v.restrictSubalgebra S x = v x.val := rfl

/-- The underlying linear valuation of `v.restrictSubalgebra S` is `v.restrict S.toSubmodule`. -/
@[simp, grind =] theorem restrictSubalgebra_toLinearValuation (v : AlgebraValuation k A Γ)
    (S : Subalgebra k A) : (v.restrictSubalgebra S).toLinearValuation =
      v.toLinearValuation.restrict (Subalgebra.toSubmodule S) := rfl

/-- Restricting an algebra valuation to a subalgebra `S` shrinks its valuation semigroup. -/
theorem semigroup_restrictSubalgebra_le (v : AlgebraValuation k A Γ) (S : Subalgebra k A) :
    (v.restrictSubalgebra S).semigroup ≤ v.semigroup :=
  v.toLinearValuation.restrict_valueSet_subset (Subalgebra.toSubmodule S)

/-- Having leaves of dimension at most one transfers to any `k`-subalgebra `S`. -/
theorem HasOneDimLeaves.restrictSubalgebra {v : AlgebraValuation k A Γ} (hv : v.HasOneDimLeaves)
    (S : Subalgebra k A) : (v.restrictSubalgebra S).HasOneDimLeaves :=
  hv.restrict (Subalgebra.toSubmodule S)
end CommRing

section FieldExtension
variable {k K Γ : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
/-- The multiplicative valuation associated to an `AlgebraValuation k K Γ` is trivial on `k`. -/
instance instIsTrivialOnToValuation (v : AlgebraValuation k K Γ) :
    v.toAddValuation.toValuation.IsTrivialOn k where
  eq_one a ha := by
    change Multiplicative.ofAdd (OrderDual.toDual (v (algebraMap k K a))) = 1
    rw [v.map_algebraMap_of_ne_zero ha]; rfl

/-- Valuation subring `𝒪_v = {x : K | 0 ≤ v x}` of a `k`-algebra valuation on a field `K`. -/
abbrev valuationSubring (v : AlgebraValuation k K Γ) : ValuationSubring K :=
  v.toAddValuation.toValuation.valuationSubring

/-- Definitional unfolding of `v.valuationSubring`. -/
theorem valuationSubring_def (v : AlgebraValuation k K Γ) :
    v.valuationSubring = v.toAddValuation.toValuation.valuationSubring := rfl

/-- An element `x : K` belongs to `v.valuationSubring` if and only if `0 ≤ v x`. -/
theorem mem_valuationSubring_iff (v : AlgebraValuation k K Γ) {x : K} :
    x ∈ v.valuationSubring ↔ 0 ≤ v x := by rw [Valuation.mem_valuationSubring_iff]; rfl

/-- An element of `v.valuationSubring` lies in its maximal ideal if and only if `0 < v x.1`. -/
theorem mem_maximalIdeal_valuationSubring_iff (v : AlgebraValuation k K Γ)
    {x : v.valuationSubring} : x ∈ IsLocalRing.maximalIdeal v.valuationSubring ↔ 0 < v x.val := by
  rw [Valuation.mem_maximalIdeal_iff]; rfl

/-- If `x ≠ 0` and `v x = (γ : WithTop Γ)`, then `v x⁻¹ = ((-γ : Γ) : WithTop Γ)`. -/
theorem map_inv_of_eq (v : AlgebraValuation k K Γ) {x : K} {γ : Γ} (hx : x ≠ 0)
    (hvx : v x = (γ : WithTop Γ)) : v x⁻¹ = ((-γ : Γ) : WithTop Γ) := by
  obtain ⟨δ, hδ⟩ := v.toLinearValuation.exists_coe_eq_of_ne_zero (inv_ne_zero hx)
  rw [v.toLinearValuation_apply] at hδ; have h1 := v.map_mul x⁻¹ x
  rw [inv_mul_cancel₀ hx, v.map_one, hδ, hvx, ← WithTop.coe_add, ← WithTop.coe_zero,
    WithTop.coe_eq_coe] at h1
  exact hδ.trans (WithTop.coe_eq_coe.mpr (eq_neg_of_add_eq_zero_left h1.symm))

/-- For `t ≠ 0` with `v t = γ` and `x ∈ v.filtration γ`, `t⁻¹ * x.1 ∈ v.valuationSubring`. -/
theorem mul_inv_mem_valuationSubring (v : AlgebraValuation k K Γ) {γ : Γ} {t : K}
    (ht : t ≠ 0) (hvt : v t = (γ : WithTop Γ)) (x : v.filtration γ) :
    t⁻¹ * x.val ∈ v.valuationSubring := by
  rw [v.mem_valuationSubring_iff, v.map_mul, v.map_inv_of_eq ht hvt]
  have hx : (γ : WithTop Γ) ≤ v x.val := x.property; cases hvx : v x.val with
  | top => simp
  | coe α => rw [hvx, WithTop.coe_le_coe] at hx; rwa [← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_le_coe, ← sub_eq_neg_add, sub_nonneg]

/-- For `t ≠ 0` with `v t = γ`, division by `t` gives `v.leaf γ ≃ₗ[k] ResidueField 𝒪_v`. -/
noncomputable def leafLinearEquivResidueField (v : AlgebraValuation k K Γ) {γ : Γ} {t : K}
    (ht : t ≠ 0) (hvt : v t = (γ : WithTop Γ)) :
    v.leaf γ ≃ₗ[k] IsLocalRing.ResidueField v.valuationSubring := by
  let φ : v.filtration γ →ₗ[k] IsLocalRing.ResidueField v.valuationSubring :=
    { toFun := fun x ↦ IsLocalRing.residue v.valuationSubring
        ⟨t⁻¹ * x.val, mul_inv_mem_valuationSubring v ht hvt x⟩
      map_add' := fun x y ↦ by rw [← _root_.map_add]; congr 1; ext; exact mul_add t⁻¹ x.val y.val
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply]
        have hcs : c • (⟨t⁻¹ * x.val,
          mul_inv_mem_valuationSubring v ht hvt x⟩ : v.valuationSubring) =
            ⟨t⁻¹ * (c • x.val), mul_inv_mem_valuationSubring v ht hvt (c • x)⟩ := Subtype.ext (by
          change c • (t⁻¹ * x.val) = t⁻¹ * (c • x.val); simp [Algebra.smul_def, mul_left_comm])
        change IsLocalRing.residue v.valuationSubring ⟨t⁻¹ * (c • x.val), _⟩ = _
        rw [← hcs, Algebra.smul_def, _root_.map_mul, ← IsLocalRing.ResidueField.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def] }
  have hsurj : Function.Surjective φ := fun r ↦ by
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective r
    have hty : (γ : WithTop Γ) ≤ v (t * y.val) := by
      rw [v.map_mul, hvt]; have hy : 0 ≤ v y.val := v.mem_valuationSubring_iff.mp y.property
      cases hvy : v y.val with
      | top => simp
      | coe β => rw [hvy, ← WithTop.coe_zero, WithTop.coe_le_coe] at hy
                 exact WithTop.coe_add γ β ▸ WithTop.coe_le_coe.mpr (le_add_of_nonneg_right hy)
    exact ⟨⟨t * y.val, hty⟩, congrArg (IsLocalRing.residue v.valuationSubring)
      (Subtype.ext (inv_mul_cancel_left₀ ht y.val))⟩
  have hker : LinearMap.ker φ = (v.strictFiltration γ).comap (v.filtration γ).subtype := by
    ext x; rw [LinearMap.mem_ker]
    change IsLocalRing.residue v.valuationSubring ⟨t⁻¹ * x.val, _⟩ = 0 ↔ (γ : WithTop Γ) < v x.val
    rw [IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_valuationSubring_iff,
      v.map_mul, v.map_inv_of_eq ht hvt]; cases hvx : v x.val with
    | top => simp [WithTop.coe_lt_top]
    | coe α => rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe, WithTop.coe_lt_coe,
        ← sub_eq_neg_add]; exact sub_pos
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)

/-- Action of `v.leafLinearEquivResidueField ht hvt` on a leaf class `v.leafMk γ x`. -/
@[simp, grind =] theorem leafLinearEquivResidueField_leafMk (v : AlgebraValuation k K Γ)
    {γ : Γ} {t : K} (ht : t ≠ 0) (hvt : v t = (γ : WithTop Γ)) (x : v.filtration γ) :
    v.leafLinearEquivResidueField ht hvt (v.leafMk γ x) = IsLocalRing.residue v.valuationSubring
      ⟨t⁻¹ * x.val, mul_inv_mem_valuationSubring v ht hvt x⟩ := rfl

/-- `v.HasOneDimLeaves` holds iff `algebraMap k (ResidueField v.valuationSubring)` is surjective. -/
theorem hasOneDimLeaves_iff_surjective_algebraMap_residueField (v : AlgebraValuation k K Γ) :
    v.HasOneDimLeaves ↔
      Function.Surjective (algebraMap k (IsLocalRing.ResidueField v.valuationSubring)) := by
  refine ⟨fun hv r ↦ ?_, fun hsurj γ u w hu ↦ ?_⟩
  · let e := v.leafLinearEquivResidueField (γ := 0) one_ne_zero v.map_one
    let u1 : v.leaf 0 := v.leafMk 0 ⟨1, v.toLinearValuation.mem_filtration_iff.mpr v.map_one.ge⟩
    have he1 : e u1 = 1 := (v.leafLinearEquivResidueField_leafMk _ _ _).trans
      ((congrArg (IsLocalRing.residue _) (Subtype.ext (by simp))).trans (_root_.map_one _))
    obtain ⟨c, hc⟩ := hv 0 (u := u1) (w := e.symm r) fun h0 ↦
      one_ne_zero (he1.symm.trans ((congrArg e h0).trans (LinearEquiv.map_zero e)))
    have happ := congrArg e hc; rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul, he1,
      Algebra.smul_def, mul_one] at happ; exact ⟨c, happ.symm⟩
  · by_cases hγ : γ ∈ v.valueSet
    · obtain ⟨t, hvt⟩ := hγ; rw [v.toLinearValuation_apply] at hvt
      let e := v.leafLinearEquivResidueField (v.map_ne_top_iff.mp (hvt ▸ WithTop.coe_ne_top)) hvt
      have heu : e u ≠ 0 := fun h0 ↦ hu (e.injective (h0.trans (LinearEquiv.map_zero e).symm))
      obtain ⟨c, hc⟩ := hsurj (e w * (e u)⁻¹); exact ⟨c, e.injective (by
        rw [LinearEquiv.map_smul, Algebra.smul_def, hc, inv_mul_cancel_right₀ heu])⟩
    · have _ : Subsingleton (v.leaf γ) := v.subsingleton_leaf_iff_notMem_valueSet.mpr hγ
      exact absurd (Subsingleton.elim u 0) hu
end FieldExtension
end AlgebraValuation

module

public import TauCeti.Algebra.Module.Submodule.Subtractive
public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Algebra.Semiring.BourneQuotient
public import Mathlib.Algebra.Module.Congruence.Defs

/-!
# Subtractive (`k`-)Subsemimodules, Bourne Congruence, and Strong Subsemimodules

Reusable infrastructure extending `TauCeti.Algebra.Module.Submodule.Subtractive` with additional
closure properties of subtractive (`k`-)subsemimodules, Bourne module congruences and quotient
semimodules, and strong subsemimodules over general unital semirings.

## Main declarations

* Additional closure properties of `Submodule.IsSubtractive` (from
  `TauCeti.Algebra.Module.Submodule.Subtractive`): left cancellation, equivalence with
  `Ideal.IsSubtractive`, closure under `⊥`, `⊤`, binary/indexed/arbitrary intersections, linear
  preimages, and kernels, plus `Submodule.subtractiveClosure_def`.
* `Submodule.bourneCon`, `Submodule.mkBourne`, `Submodule.liftBourne`: the Bourne module
  congruence on `M` induced by `N`, canonical projection `M →ₗ[R] N.bourneCon.Quotient` with
  kernel `N.subtractiveClosure`, and universal property for maps vanishing on `N`.
* `Submodule.IsStrong`: typeclass predicate for strong subsemimodules
  (`x + y ∈ N → x ∈ N ∧ y ∈ N`), implication to `Submodule.IsSubtractive`, equivalence
  `(⊥ : Submodule R M).IsStrong ↔ IsZeroSumFree M`, and collapse to `⊤` over additive groups.
* Concrete separating witnesses over `ℕ` and `ℤ`: `Submodule.isStrong_bot_nat`,
  `Submodule.isSubtractive_span_two_nat`, `Submodule.not_isStrong_span_two_nat`,
  `Submodule.not_isSubtractive_span_two_three_nat`, and `Submodule.not_isStrong_bot_int`.

## References

* Amartya Goswami, *Some classes of subsemimodule spaces*, arXiv:2303.00267 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Submodule

/-! ### Additional properties of subtractive (`k`-)subsemimodules -/

section SubtractiveSemiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- In a subtractive subsemimodule `N`, `x + y ∈ N` and `x ∈ N` imply `y ∈ N`. -/
theorem IsSubtractive.mem_of_add_mem_left {N : Submodule R M} (hN : N.IsSubtractive)
    {x y : M} (hxy : x + y ∈ N) (hx : x ∈ N) : y ∈ N :=
  (isSubtractive_iff N).mp hN hx (add_comm x y ▸ hxy)

/-- For `y ∈ N` in a subtractive subsemimodule `N`, `x + y ∈ N` holds iff `x ∈ N`. -/
theorem IsSubtractive.add_mem_iff_left {N : Submodule R M} (hN : N.IsSubtractive) {x y : M}
    (hy : y ∈ N) : x + y ∈ N ↔ x ∈ N :=
  ⟨fun h ↦ (isSubtractive_iff N).mp hN hy h, fun h ↦ N.add_mem h hy⟩

/-- For `x ∈ N` in a subtractive subsemimodule `N`, `x + y ∈ N` holds iff `y ∈ N`. -/
theorem IsSubtractive.add_mem_iff_right {N : Submodule R M} (hN : N.IsSubtractive) {x y : M}
    (hx : x ∈ N) : x + y ∈ N ↔ y ∈ N :=
  ⟨fun h ↦ hN.mem_of_add_mem_left h hx, fun h ↦ N.add_mem hx h⟩

/-- Viewing a left ideal `I : Ideal R` as an `R`-submodule of `R`, `Submodule.IsSubtractive`
coincides with `Ideal.IsSubtractive`. -/
theorem isSubtractive_ideal_iff {I : Ideal R} :
    Submodule.IsSubtractive (I : Submodule R R) ↔ Ideal.IsSubtractive I :=
  ⟨fun h ↦ Ideal.isSubtractive_iff.mpr fun _ _ hxy hy ↦ (isSubtractive_iff _).mp h hy hxy,
    fun h ↦ (isSubtractive_iff _).mpr fun _ _ hy hxy ↦ h.mem_of_add_mem hxy hy⟩

/-- The zero subsemimodule `⊥` of any semimodule is subtractive. -/
@[simp]
theorem isSubtractive_bot : (⊥ : Submodule R M).IsSubtractive :=
  (isSubtractive_iff _).mpr fun {x y} hy hxy ↦ by
    rw [mem_bot] at hxy hy ⊢; rw [hy, add_zero] at hxy; exact hxy

/-- The improper subsemimodule `⊤` is subtractive. -/
@[simp]
theorem isSubtractive_top : (⊤ : Submodule R M).IsSubtractive :=
  (isSubtractive_iff _).mpr fun _ _ _ _ ↦ trivial

/-- The intersection of two subtractive subsemimodules is subtractive. -/
theorem IsSubtractive.inf {N₁ N₂ : Submodule R M} (h₁ : N₁.IsSubtractive)
    (h₂ : N₂.IsSubtractive) : (N₁ ⊓ N₂).IsSubtractive :=
  (isSubtractive_iff _).mpr fun _ _ hy hxy ↦
    ⟨(isSubtractive_iff N₁).mp h₁ hy.1 hxy.1, (isSubtractive_iff N₂).mp h₂ hy.2 hxy.2⟩

/-- An indexed intersection of subtractive subsemimodules is subtractive. -/
theorem isSubtractive_iInf {ι : Sort*} {N : ι → Submodule R M}
    (hN : ∀ i, (N i).IsSubtractive) : (⨅ i, N i).IsSubtractive :=
  (isSubtractive_iff _).mpr fun _ _ hy hxy ↦
    (mem_iInf N).mpr fun i ↦
      (isSubtractive_iff (N i)).mp (hN i) ((mem_iInf N).mp hy i) ((mem_iInf N).mp hxy i)

/-- Arbitrary intersections of subtractive subsemimodules are subtractive. -/
theorem isSubtractive_sInf {S : Set (Submodule R M)} (hS : ∀ N ∈ S, N.IsSubtractive) :
    (sInf S).IsSubtractive :=
  (isSubtractive_iff _).mpr fun _ _ hy hxy ↦
    mem_sInf.mpr fun N hN ↦
      (isSubtractive_iff N).mp (hS N hN) (mem_sInf.mp hy N hN) (mem_sInf.mp hxy N hN)

/-- Preimages of subtractive subsemimodules under `R`-linear maps are subtractive. -/
theorem IsSubtractive.comap {M' : Type*} [AddCommMonoid M'] [Module R M']
    (f : M →ₗ[R] M') {N : Submodule R M'} (hN : N.IsSubtractive) : (N.comap f).IsSubtractive :=
  (isSubtractive_iff _).mpr fun {x y} hy hxy ↦ by
    rw [mem_comap] at hxy hy ⊢; rw [map_add] at hxy; exact (isSubtractive_iff N).mp hN hy hxy

/-- The kernel `LinearMap.ker f` of any `R`-linear map is a subtractive subsemimodule. -/
theorem isSubtractive_ker {M' : Type*} [AddCommMonoid M'] [Module R M']
    (f : M →ₗ[R] M') : (LinearMap.ker f).IsSubtractive :=
  isSubtractive_bot.comap f

/-- Carrier characterization of `Submodule.subtractiveClosure`. -/
theorem subtractiveClosure_def (N : Submodule R M) :
    (N.subtractiveClosure : Set M) = {x : M | ∃ y ∈ N, x + y ∈ N} :=
  Set.ext fun _ ↦ mem_subtractiveClosure_iff

end SubtractiveSemiring

/-! ### Bourne module congruence and universal lift -/

section BourneCon

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The Bourne module congruence on `M` induced by a subsemimodule `N ≤ M`, relating `x` and `y`
when `x + u = y + v` for some `u, v ∈ N`. -/
def bourneCon (N : Submodule R M) : ModuleCon R M where
  r x y := ∃ u ∈ N, ∃ v ∈ N, x + u = y + v
  iseqv :=
    { refl x := ⟨0, N.zero_mem, 0, N.zero_mem, rfl⟩
      symm := fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, h.symm⟩
      trans := by
        rintro x y z ⟨u₁, hu₁, v₁, hv₁, h₁⟩ ⟨u₂, hu₂, v₂, hv₂, h₂⟩
        refine ⟨u₁ + u₂, N.add_mem hu₁ hu₂, v₂ + v₁, N.add_mem hv₂ hv₁, ?_⟩
        calc x + (u₁ + u₂) = (x + u₁) + u₂ := (add_assoc x u₁ u₂).symm
          _ = (y + v₁) + u₂ := by rw [h₁]
          _ = (y + u₂) + v₁ := by ac_rfl
          _ = (z + v₂) + v₁ := by rw [h₂]
          _ = z + (v₂ + v₁) := add_assoc z v₂ v₁ }
  add' := by
    rintro x₁ y₁ x₂ y₂ ⟨u₁, hu₁, v₁, hv₁, h₁⟩ ⟨u₂, hu₂, v₂, hv₂, h₂⟩
    refine ⟨u₁ + u₂, N.add_mem hu₁ hu₂, v₁ + v₂, N.add_mem hv₁ hv₂, ?_⟩
    calc (x₁ + x₂) + (u₁ + u₂) = (x₁ + u₁) + (x₂ + u₂) := add_add_add_comm x₁ x₂ u₁ u₂
      _ = (y₁ + v₁) + (y₂ + v₂) := by rw [h₁, h₂]
      _ = (y₁ + y₂) + (v₁ + v₂) := (add_add_add_comm y₁ y₂ v₁ v₂).symm
  smul s {_ _} := fun ⟨u, hu, v, hv, h⟩ ↦
    ⟨s • u, N.smul_mem s hu, s • v, N.smul_mem s hv, by rw [← smul_add, ← smul_add, h]⟩

/-- Underlying relation of `Submodule.bourneCon`. -/
theorem bourneCon_def (N : Submodule R M) :
    N.bourneCon.r = fun x y ↦ ∃ u ∈ N, ∃ v ∈ N, x + u = y + v := (rfl)

/-- Characterization of the Bourne congruence relation `N.bourneCon.r x y`. -/
@[simp]
theorem bourneCon_rel_iff {N : Submodule R M} {x y : M} :
    N.bourneCon.r x y ↔ ∃ u ∈ N, ∃ v ∈ N, x + u = y + v := Iff.rfl

/-- The canonical surjective `R`-linear projection `M →ₗ[R] N.bourneCon.Quotient`. -/
def mkBourne (N : Submodule R M) : M →ₗ[R] N.bourneCon.Quotient where
  toAddHom := N.bourneCon.toAddCon.mk'.toAddHom
  map_smul' _ _ := rfl

/-- Definitional unfolding of `Submodule.mkBourne`. -/
theorem mkBourne_def (N : Submodule R M) :
    mkBourne N = { toAddHom := N.bourneCon.toAddCon.mk'.toAddHom, map_smul' := fun _ _ ↦ rfl } :=
  (rfl)

/-- Two elements have equal images under `mkBourne N` iff they are related by `N.bourneCon`. -/
@[simp, grind =]
theorem mkBourne_eq_iff (N : Submodule R M) {x y : M} :
    mkBourne N x = mkBourne N y ↔ N.bourneCon.r x y := Quotient.eq''

/-- `Submodule.mkBourne N` is surjective. -/
theorem mkBourne_surjective (N : Submodule R M) : Function.Surjective (mkBourne N) :=
  Quotient.mk''_surjective

/-- The kernel of `Submodule.mkBourne N` equals `N.subtractiveClosure`. -/
@[simp]
theorem ker_mkBourne (N : Submodule R M) :
    LinearMap.ker (mkBourne N) = N.subtractiveClosure := by
  ext x
  rw [LinearMap.mem_ker, ← map_zero (mkBourne N), mkBourne_eq_iff, bourneCon_rel_iff,
    mem_subtractiveClosure_iff]
  exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨u, hu, by rwa [h, zero_add]⟩,
    fun ⟨u, hu, hxu⟩ ↦ ⟨u, hu, x + u, hxu, (zero_add (x + u)).symm⟩⟩

/-- An element maps to `0` under `mkBourne N` iff it lies in `N.subtractiveClosure`. -/
theorem mkBourne_eq_zero_iff (N : Submodule R M) {x : M} :
    mkBourne N x = 0 ↔ x ∈ N.subtractiveClosure := by rw [← LinearMap.mem_ker, ker_mkBourne]

/-- The kernel of `mkBourne N` equals `N` if and only if `N` is subtractive. -/
theorem ker_mkBourne_eq_self_iff (N : Submodule R M) :
    LinearMap.ker (mkBourne N) = N ↔ N.IsSubtractive := by
  rw [ker_mkBourne, subtractiveClosure_eq_self_iff]

/-- Universal lift: an `R`-linear map `g : M →ₗ[R] P` vanishing on `N` descends to
`N.bourneCon.Quotient →ₗ[R] P`. -/
def liftBourne {P : Type*} [AddCommMonoid P] [Module R P] (N : Submodule R M) (g : M →ₗ[R] P)
    (hg : N ≤ LinearMap.ker g) : N.bourneCon.Quotient →ₗ[R] P where
  toAddHom := (N.bourneCon.toAddCon.lift g.toAddMonoidHom fun x y ⟨u, hu, v, hv, huv⟩ ↦ by
    have hgu : g u = 0 := LinearMap.mem_ker.mp (hg hu)
    have hgv : g v = 0 := LinearMap.mem_ker.mp (hg hv)
    calc g x = g x + g u := by rw [hgu, add_zero]
      _ = g (x + u) := (map_add g x u).symm
      _ = g (y + v) := by rw [huv]
      _ = g y + g v := map_add g y v
      _ = g y := by rw [hgv, add_zero]).toAddHom
  map_smul' r := by rintro ⟨x⟩; exact g.map_smul r x

/-- Evaluating `Submodule.liftBourne` at `mkBourne N x` yields `g x`. -/
@[simp, grind =]
theorem liftBourne_mkBourne {P : Type*} [AddCommMonoid P] [Module R P] (N : Submodule R M)
    (g : M →ₗ[R] P) (hg : N ≤ LinearMap.ker g) (x : M) :
    liftBourne N g hg (mkBourne N x) = g x := (rfl)

end BourneCon

/-! ### Strong subsemimodules -/

section StrongSemiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A subsemimodule `N ≤ M` is *strong* if `x + y ∈ N` implies `x ∈ N ∧ y ∈ N`. -/
protected class IsStrong (N : Submodule R M) : Prop where
  /-- Both summands belong to `N` whenever their sum does. -/
  mem_and_mem_of_add_mem {x y : M} : x + y ∈ N → x ∈ N ∧ y ∈ N

/-- Characterization of strong subsemimodules. -/
@[simp, grind =]
theorem isStrong_iff {N : Submodule R M} :
    N.IsStrong ↔ ∀ ⦃x y : M⦄, x + y ∈ N → x ∈ N ∧ y ∈ N :=
  ⟨fun h _ _ hxy ↦ h.mem_and_mem_of_add_mem hxy, fun h ↦ ⟨fun hxy ↦ h hxy⟩⟩

/-- Every strong subsemimodule is subtractive. -/
theorem IsStrong.isSubtractive {N : Submodule R M} (hN : N.IsStrong) : N.IsSubtractive :=
  (isSubtractive_iff N).mpr fun _ _ _ hxy ↦ (hN.mem_and_mem_of_add_mem hxy).1

/-- The zero subsemimodule `⊥ ≤ M` is strong if and only if `M` is zero-sum-free. -/
theorem isStrong_bot_iff_isZeroSumFree : (⊥ : Submodule R M).IsStrong ↔ IsZeroSumFree M := by
  simp only [isStrong_iff, isZeroSumFree_iff, mem_bot]

/-- The improper subsemimodule `⊤` is strong. -/
instance instIsStrongTop : (⊤ : Submodule R M).IsStrong where
  mem_and_mem_of_add_mem _ := ⟨trivial, trivial⟩

/-- The intersection of two strong subsemimodules is strong. -/
instance instIsStrongInf (N₁ N₂ : Submodule R M) [N₁.IsStrong] [N₂.IsStrong] :
    (N₁ ⊓ N₂).IsStrong where
  mem_and_mem_of_add_mem hxy :=
    let h₁ := IsStrong.mem_and_mem_of_add_mem hxy.1
    let h₂ := IsStrong.mem_and_mem_of_add_mem hxy.2
    ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩

/-- Arbitrary intersections of strong subsemimodules are strong. -/
theorem isStrong_sInf {S : Set (Submodule R M)} (hS : ∀ N ∈ S, N.IsStrong) :
    (sInf S).IsStrong where
  mem_and_mem_of_add_mem hxy :=
    ⟨mem_sInf.mpr fun N hN ↦ ((hS N hN).mem_and_mem_of_add_mem (mem_sInf.mp hxy N hN)).1,
     mem_sInf.mpr fun N hN ↦ ((hS N hN).mem_and_mem_of_add_mem (mem_sInf.mp hxy N hN)).2⟩

/-- Preimages of strong subsemimodules under `R`-linear maps are strong. -/
instance instIsStrongComap {M' : Type*} [AddCommMonoid M'] [Module R M']
    (f : M →ₗ[R] M') (N : Submodule R M') [N.IsStrong] : (N.comap f).IsStrong where
  mem_and_mem_of_add_mem {x y} hxy := by
    rw [mem_comap, map_add] at hxy
    simpa only [mem_comap] using IsStrong.mem_and_mem_of_add_mem hxy

/-- If `M` is an additive commutative group, the only strong `R`-submodule of `M` is `⊤`. -/
theorem eq_top_of_isStrong_of_addCommGroup {M' : Type*} [AddCommGroup M'] [Module R M']
    {N : Submodule R M'} (hN : N.IsStrong) : N = ⊤ :=
  eq_top_iff'.mpr fun x ↦ (hN.mem_and_mem_of_add_mem (add_neg_cancel x ▸ N.zero_mem)).1

end StrongSemiring

/-! ### Separating witnesses over `ℕ` and `ℤ` -/

section SubtractiveWitnesses

/-- Over `ℕ`, the zero subsemimodule `⊥ ≤ ℕ` is strong (hence subtractive). -/
theorem isStrong_bot_nat : (⊥ : Submodule ℕ ℕ).IsStrong :=
  isStrong_bot_iff_isZeroSumFree.mpr inferInstance

/-- Over `ℕ`, `2ℕ ≤ ℕ` is subtractive. -/
theorem isSubtractive_span_two_nat : (span ℕ {(2 : ℕ)}).IsSubtractive :=
  isSubtractive_ideal_iff.mpr Ideal.isSubtractive_span_singleton_two

/-- Over `ℕ`, `2ℕ ≤ ℕ` is not strong (`1 + 1 = 2 ∈ 2ℕ`, yet `1 ∉ 2ℕ`). -/
theorem not_isStrong_span_two_nat : ¬ (span ℕ {(2 : ℕ)}).IsStrong := fun h ↦
  absurd (Ideal.mem_span_singleton.mp
    (h.mem_and_mem_of_add_mem (show (1 : ℕ) + 1 ∈ span ℕ {(2 : ℕ)} from
      mem_span_singleton_self 2)).1) (by decide)

/-- Over `ℕ`, the subsemimodule generated by `{2, 3}` is not subtractive. -/
theorem not_isSubtractive_span_two_three_nat : ¬ (span ℕ {(2 : ℕ), 3}).IsSubtractive :=
  isSubtractive_ideal_iff.not.mpr Ideal.not_isSubtractive_span_two_three

/-- Over `ℤ`, the zero submodule `⊥ ≤ ℤ` is subtractive but not strong. -/
theorem not_isStrong_bot_int : ¬ (⊥ : Submodule ℤ ℤ).IsStrong :=
  fun h ↦ bot_ne_top (eq_top_of_isStrong_of_addCommGroup h)

end SubtractiveWitnesses

end Submodule

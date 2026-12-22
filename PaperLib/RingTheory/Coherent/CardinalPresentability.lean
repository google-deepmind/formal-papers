module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.RingTheory.Coherent.Basic

import Mathlib.SetTheory.Cardinal.Finsupp

/-!
# Cardinal Generation, Cardinal Presentability, and Cardinal-Coherent Rings

This module develops $\alpha$-generated and $\alpha$-presentable left $R$-modules, bridges
$\alpha$-generation to `Submodule.spanRank`, proves Schanuel's lemma and product/quotient closure
for regular cardinals $\alpha$, establishes the hierarchy and ideal criterion for $\alpha$-coherent,
submodule-$\alpha$-coherent, and ideal-$\alpha$-coherent rings, and bridges the $\aleph_0$
specializations to `Module.Finite`, `Module.FinitePresentation`, `TauCeti.IsCoherentRing`, and
`IsNoetherianRing`.

## Main declarations

- `Module.IsCardinalGenerated`, `Module.IsCardinalPresentable`,
  `Module.isCardinalGenerated_iff_spanRank_lt`, `Submodule.isCardinalGenerated_iff_spanRank_lt`:
  cardinal generation and free presentations on $< \alpha$ generators/relations, and equivalence
  with `Submodule.spanRank` $< \alpha$.
- `Module.isCardinalPresentable_iff_isCardinalGenerated_of_projective`,
  `Module.IsCardinalGenerated.prod`, `Module.IsCardinalPresentable.prod`,
  `Module.IsCardinalPresentable.of_surjective`,
  `Module.IsCardinalPresentable.ker_isCardinalGenerated`: projective equivalence, product and
  quotient closure, and Schanuel's lemma for regular $\alpha$.
- `Ring.IsCardinalCoherent`, `Ring.IsCardinalSubmoduleCoherent`, `Ring.IsCardinalIdealCoherent`,
  `Ring.isCardinalCoherent_iff_forall_ideal`: cardinal coherence hierarchy, small-ring and
  projective-submodule criteria, and the ideal criterion.
- `Module.isCardinalGenerated_aleph0_iff`, `Submodule.isCardinalGenerated_aleph0_iff`,
  `Module.isCardinalPresentable_aleph0_iff`, `Ring.isCardinalIdealCoherent_aleph0_iff`,
  `Ring.isCardinalSubmoduleCoherent_aleph0_iff`, `Ring.isCardinalCoherent_aleph0_iff`: exact
  $\aleph_0$-bridges to `Module.Finite`, `Submodule.FG`, `Module.FinitePresentation`,
  `TauCeti.IsCoherentRing`, and `IsNoetherianRing`.

## References

* Leonid Positselski, *The categories of corings and coalgebras over a ring are locally
  countably presentable*, arXiv:2401.02928 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Cardinal

universe u

/-! ### Cardinal-generated and cardinal-presentable modules -/

section CardinalGeneratedSemiring

private lemma linearCombination_single_one {R : Type*} [Semiring R] {M : Type*} [AddCommMonoid M]
    [Module R M] {I : Type*} (f : (I →₀ R) →ₗ[R] M) :
    Finsupp.linearCombination R (fun i : I ↦ f (Finsupp.single i 1)) = f := by
  ext i
  simp

variable (R : Type*) [Semiring R] (M : Type u) [AddCommMonoid M] [Module R M] (α : Cardinal.{u})

namespace Module

/-- For a semiring $R$, a left $R$-module $M$, and a cardinal $\alpha$ in the universe of $M$, the
module $M$ is $\alpha$-generated if there exists a subset $s \subseteq M$ of cardinality
$\#s < \alpha$ whose $R$-linear span is $\top$. -/
def IsCardinalGenerated : Prop :=
  ∃ s : Set M, #s < α ∧ Submodule.span R s = ⊤

/-- Unfolding characterization of `Module.IsCardinalGenerated`: `M` is $\alpha$-generated over `R`
if and only if there exists a subset $s \subseteq M$ of cardinality $\#s < \alpha$ spanning `M`. -/
@[grind =]
theorem isCardinalGenerated_iff :
    Module.IsCardinalGenerated R M α ↔ ∃ s : Set M, #s < α ∧ Submodule.span R s = ⊤ :=
  Iff.rfl

end Module

variable {R M α}

namespace Module

/-- A left $R$-module $M$ over a semiring $R$ is $\alpha$-generated if and only if there exist an
index type $I$ with $\#I < \alpha$ and a surjective $R$-linear map $(I \to_0 R) \to_R M$. -/
theorem isCardinalGenerated_iff_exists_surjective_finsupp :
    Module.IsCardinalGenerated R M α ↔
      ∃ (I : Type u), #I < α ∧ ∃ f : (I →₀ R) →ₗ[R] M, Function.Surjective f := by
  constructor
  · rintro ⟨s, hs, hspan⟩
    refine ⟨s, hs, Finsupp.linearCombination R ((↑) : s → M), ?_⟩
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, Subtype.range_coe_subtype,
      Set.ofPred_mem_eq, hspan]
  · rintro ⟨I, hI, f, hf⟩
    refine ⟨Set.range (fun i : I ↦ f (Finsupp.single i 1)), Cardinal.mk_range_le.trans_lt hI, ?_⟩
    rw [← Finsupp.range_linearCombination, linearCombination_single_one, LinearMap.range_eq_top]
    exact hf

namespace IsCardinalGenerated

/-- An $R$-linear equivalence $M \simeq_R N$ preserves $\alpha$-generation. -/
theorem congr {N : Type u} [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) :
    Module.IsCardinalGenerated R M α ↔ Module.IsCardinalGenerated R N α := by
  simp only [Module.isCardinalGenerated_iff_exists_surjective_finsupp]
  exact ⟨fun ⟨I, hI, f, hf⟩ ↦ ⟨I, hI, e.toLinearMap.comp f, e.surjective.comp hf⟩,
    fun ⟨I, hI, f, hf⟩ ↦ ⟨I, hI, e.symm.toLinearMap.comp f, e.symm.surjective.comp hf⟩⟩

/-- If $f : M \to_R N$ is a surjective $R$-linear map and $M$ is $\alpha$-generated, then $N$ is
$\alpha$-generated. -/
theorem of_surjective {N : Type u} [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) (hM : Module.IsCardinalGenerated R M α) :
    Module.IsCardinalGenerated R N α := by
  rw [Module.isCardinalGenerated_iff_exists_surjective_finsupp] at hM ⊢
  rcases hM with ⟨I, hI, g, hg⟩
  exact ⟨I, hI, f.comp g, hf.comp hg⟩

/-- Monotonicity of `Module.IsCardinalGenerated` in the cardinal bound: if $\kappa \le \alpha$ and
$M$ is $\kappa$-generated, then $M$ is $\alpha$-generated. -/
theorem mono {κ : Cardinal.{u}} (hκα : κ ≤ α)
    (h : Module.IsCardinalGenerated R M κ) :
    Module.IsCardinalGenerated R M α := by
  rcases h with ⟨s, hs, hspan⟩
  exact ⟨s, hs.trans_le hκα, hspan⟩

/-- The direct product $M_1 \times M_2$ of two $\alpha$-generated left $R$-modules over a semiring
$R$ is $\alpha$-generated whenever $\alpha$ is a regular cardinal. -/
theorem prod {M₁ M₂ : Type u} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] (hreg : α.IsRegular)
    (h₁ : Module.IsCardinalGenerated R M₁ α) (h₂ : Module.IsCardinalGenerated R M₂ α) :
    Module.IsCardinalGenerated R (M₁ × M₂) α := by
  rcases h₁ with ⟨s₁, hs₁, hspan₁⟩
  rcases h₂ with ⟨s₂, hs₂, hspan₂⟩
  refine ⟨(LinearMap.inl R M₁ M₂ '' s₁) ∪ (LinearMap.inr R M₁ M₂ '' s₂), ?_, ?_⟩
  · refine (Cardinal.mk_union_le _ _).trans_lt ?_
    exact Cardinal.add_lt_of_lt hreg.aleph0_le (Cardinal.mk_image_le.trans_lt hs₁)
      (Cardinal.mk_image_le.trans_lt hs₂)
  · rw [Submodule.span_union, ← LinearMap.map_span, ← LinearMap.map_span, hspan₁, hspan₂]
    ext ⟨m₁, m₂⟩
    simp only [Submodule.mem_sup, Submodule.mem_map, Submodule.mem_top, true_and]
    exact ⟨fun _ ↦ trivial,
      fun _ ↦ ⟨LinearMap.inl R M₁ M₂ m₁, ⟨m₁, rfl⟩, LinearMap.inr R M₁ M₂ m₂, ⟨m₂, rfl⟩,
        by ext <;> simp⟩⟩

end IsCardinalGenerated

/-- No module is $0$-generated. -/
@[simp]
theorem not_isCardinalGenerated_zero : ¬ Module.IsCardinalGenerated R M 0 := by
  rintro ⟨s, hs, _⟩
  exact not_lt_zero hs

/-- A subsingleton module is $\alpha$-generated for every positive cardinal $\alpha > 0$. -/
theorem isCardinalGenerated_of_subsingleton [Subsingleton M] (hα : 0 < α) :
    Module.IsCardinalGenerated R M α :=
  ⟨∅, by simpa using hα, Subsingleton.elim _ _⟩

/-- A left $R$-module $M$ over a semiring $R$ is $\alpha$-generated if and only if the span rank of
$(\top : \mathrm{Submodule}\ R\ M)$ is strictly less than $\alpha$. -/
theorem isCardinalGenerated_iff_spanRank_lt :
    Module.IsCardinalGenerated R M α ↔ (⊤ : Submodule R M).spanRank < α := by
  constructor
  · rintro ⟨s, hs, hspan⟩
    rw [← hspan]
    exact (Submodule.spanRank_span_le_card s).trans_lt hs
  · intro h
    obtain ⟨s, hs_card, hs_span⟩ := Submodule.exists_span_set_card_eq_spanRank (⊤ : Submodule R M)
    exact ⟨s, hs_card.trans_lt h, hs_span⟩

/-- A left $R$-module $M$ over a semiring $R$ is $\aleph_0$-generated if and only if it is finitely
generated (`Module.Finite R M`). -/
theorem isCardinalGenerated_aleph0_iff :
    Module.IsCardinalGenerated R M ℵ₀ ↔ Module.Finite R M := by
  rw [Module.isCardinalGenerated_iff_spanRank_lt, Submodule.spanRank_finite_iff_fg,
    ← Module.finite_def]

end Module

namespace Submodule

/-- A submodule $N \le M$ over a semiring $R$ is $\alpha$-generated as an $R$-module if and only if
its span rank satisfies $N.\mathrm{spanRank} < \alpha$. -/
theorem isCardinalGenerated_iff_spanRank_lt {N : Submodule R M} :
    Module.IsCardinalGenerated R N α ↔ N.spanRank < α := by
  rw [Module.isCardinalGenerated_iff_spanRank_lt, Submodule.spanRank_top]

/-- A submodule $N \le M$ over a semiring $R$ is $\aleph_0$-generated if and only if it is finitely
generated (`N.FG`). -/
theorem isCardinalGenerated_aleph0_iff {N : Submodule R M} :
    Module.IsCardinalGenerated R N ℵ₀ ↔ N.FG := by
  rw [Submodule.isCardinalGenerated_iff_spanRank_lt, Submodule.spanRank_finite_iff_fg]

end Submodule

end CardinalGeneratedSemiring

section CardinalPresentableSemiring

variable (R : Type u) [Semiring R] (M : Type u) [AddCommMonoid M] [Module R M] (α : Cardinal.{u})

namespace Module

/-- For a semiring $R$, a left $R$-module $M$ in the same universe, and a cardinal $\alpha$, the
module $M$ is $\alpha$-presentable if there exist index types $I$ and $J$ with $\#I < \alpha$ and
$\#J < \alpha$, a surjective $R$-linear map $f : (I \to_0 R) \to_R M$, and an $R$-linear map
$g : (J \to_0 R) \to_R (I \to_0 R)$ such that $\mathrm{im}(g) = \ker(f)$. -/
def IsCardinalPresentable : Prop :=
  ∃ (I J : Type u), #I < α ∧ #J < α ∧
    ∃ (f : (I →₀ R) →ₗ[R] M) (g : (J →₀ R) →ₗ[R] (I →₀ R)),
      Function.Surjective f ∧ LinearMap.range g = LinearMap.ker f

/-- Unfolding characterization of `Module.IsCardinalPresentable`: `M` is $\alpha$-presentable over
`R` if and only if there exist index types $I, J$ with $\#I, \#J < \alpha$ and an exact
presentation $(J \to_0 R) \to_R (I \to_0 R) \to_R M \to 0$. -/
@[grind =]
theorem isCardinalPresentable_iff :
    Module.IsCardinalPresentable R M α ↔
      ∃ (I J : Type u), #I < α ∧ #J < α ∧
        ∃ (f : (I →₀ R) →ₗ[R] M) (g : (J →₀ R) →ₗ[R] (I →₀ R)),
          Function.Surjective f ∧ LinearMap.range g = LinearMap.ker f :=
  Iff.rfl

end Module

variable {R M α}

namespace Module

/-- A left $R$-module $M$ over a semiring $R$ is $\alpha$-presentable if and only if there exist an
index type $I$ with $\#I < \alpha$ and a surjective $R$-linear map $f : (I \to_0 R) \to_R M$ whose
kernel $\ker(f)$ is $\alpha$-generated. -/
theorem isCardinalPresentable_iff_exists_surjective_finsupp_ker :
    Module.IsCardinalPresentable R M α ↔
      ∃ (I : Type u), #I < α ∧ ∃ f : (I →₀ R) →ₗ[R] M,
        Function.Surjective f ∧ Module.IsCardinalGenerated R (LinearMap.ker f) α := by
  constructor
  · rintro ⟨I, J, hI, hJ, f, g, hf, hker⟩
    refine ⟨I, hI, f, hf, Module.isCardinalGenerated_iff_exists_surjective_finsupp.mpr
      ⟨J, hJ, g.codRestrict (LinearMap.ker f) (fun x ↦ hker ▸ LinearMap.mem_range_self g x), ?_⟩⟩
    rintro ⟨y, hy⟩
    rcases hker ▸ hy with ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨I, hI, f, hf, hker⟩
    rcases Module.isCardinalGenerated_iff_exists_surjective_finsupp.mp hker with ⟨J, hJ, g₀, hg₀⟩
    refine ⟨I, J, hI, hJ, f, (LinearMap.ker f).subtype.comp g₀, hf, ?_⟩
    ext y
    simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (g₀ x).property, fun hy ↦
      let ⟨x, hx⟩ := hg₀ ⟨y, hy⟩
      ⟨x, congr_arg Subtype.val hx⟩⟩

namespace IsCardinalPresentable

/-- Every $\alpha$-presentable left $R$-module over a semiring $R$ is $\alpha$-generated. -/
theorem isCardinalGenerated
    (h : Module.IsCardinalPresentable R M α) :
    Module.IsCardinalGenerated R M α := by
  rcases h with ⟨I, _, hI, _, f, _, hf, _⟩
  exact Module.isCardinalGenerated_iff_exists_surjective_finsupp.mpr ⟨I, hI, f, hf⟩

/-- Monotonicity of `Module.IsCardinalPresentable` in the cardinal bound: if $\kappa \le \alpha$
and $M$ is $\kappa$-presentable, then $M$ is $\alpha$-presentable. -/
theorem mono {κ : Cardinal.{u}} (hκα : κ ≤ α)
    (h : Module.IsCardinalPresentable R M κ) :
    Module.IsCardinalPresentable R M α := by
  rcases h with ⟨I, J, hI, hJ, f, g, hf, hker⟩
  exact ⟨I, J, hI.trans_le hκα, hJ.trans_le hκα, f, g, hf, hker⟩

/-- An $R$-linear equivalence $M \simeq_R N$ preserves $\alpha$-presentability. -/
theorem congr {N : Type u} [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) :
    Module.IsCardinalPresentable R M α ↔ Module.IsCardinalPresentable R N α := by
  constructor
  · rintro ⟨I, J, hI, hJ, f, g, hf, hker⟩
    refine ⟨I, J, hI, hJ, e.toLinearMap.comp f, g, e.surjective.comp hf, ?_⟩
    rw [hker]
    ext x
    simp
  · rintro ⟨I, J, hI, hJ, f, g, hf, hker⟩
    refine ⟨I, J, hI, hJ, e.symm.toLinearMap.comp f, g, e.symm.surjective.comp hf, ?_⟩
    rw [hker]
    ext x
    simp

/-- The direct product $M_1 \times M_2$ of two $\alpha$-presentable left $R$-modules over a semiring
$R$ is $\alpha$-presentable whenever $\alpha$ is a regular cardinal. -/
theorem prod {M₁ M₂ : Type u} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] (hreg : α.IsRegular)
    (h₁ : Module.IsCardinalPresentable R M₁ α) (h₂ : Module.IsCardinalPresentable R M₂ α) :
    Module.IsCardinalPresentable R (M₁ × M₂) α := by
  rcases h₁ with ⟨I₁, J₁, hI₁, hJ₁, f₁, g₁, hf₁, hker₁⟩
  rcases h₂ with ⟨I₂, J₂, hI₂, hJ₂, f₂, g₂, hf₂, hker₂⟩
  let eI : ((I₁ ⊕ I₂) →₀ R) ≃ₗ[R] (I₁ →₀ R) × (I₂ →₀ R) := Finsupp.sumFinsuppLEquivProdFinsupp R
  let eJ : ((J₁ ⊕ J₂) →₀ R) ≃ₗ[R] (J₁ →₀ R) × (J₂ →₀ R) := Finsupp.sumFinsuppLEquivProdFinsupp R
  have hI : #(I₁ ⊕ I₂) < α := by simpa using Cardinal.add_lt_of_lt hreg.aleph0_le hI₁ hI₂
  have hJ : #(J₁ ⊕ J₂) < α := by simpa using Cardinal.add_lt_of_lt hreg.aleph0_le hJ₁ hJ₂
  refine ⟨I₁ ⊕ I₂, J₁ ⊕ J₂, hI, hJ, (f₁.prodMap f₂).comp eI.toLinearMap,
    eI.symm.toLinearMap.comp ((g₁.prodMap g₂).comp eJ.toLinearMap),
    (hf₁.prodMap hf₂).comp eI.surjective, ?_⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      eI.apply_symm_apply,
      LinearMap.prodMap_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    exact ⟨LinearMap.mem_ker.mp (hker₁ ▸ LinearMap.mem_range_self g₁ (eJ z).1),
      LinearMap.mem_ker.mp (hker₂ ▸ LinearMap.mem_range_self g₂ (eJ z).2)⟩
  · intro hx
    have hx' : (eI x).1 ∈ LinearMap.ker f₁ ∧ (eI x).2 ∈ LinearMap.ker f₂ := by
      simpa [Prod.ext_iff] using hx
    rcases hker₁ ▸ hx'.1 with ⟨y₁, hy₁⟩
    rcases hker₂ ▸ hx'.2 with ⟨y₂, hy₂⟩
    exact ⟨eJ.symm (y₁, y₂), by simp [hy₁, hy₂]⟩

end IsCardinalPresentable

/-- No module is $0$-presentable. -/
@[simp]
theorem not_isCardinalPresentable_zero : ¬ Module.IsCardinalPresentable R M 0 :=
  fun h ↦ Module.not_isCardinalGenerated_zero h.isCardinalGenerated

/-- A subsingleton module is $\alpha$-presentable for every positive cardinal $\alpha > 0$. -/
theorem isCardinalPresentable_of_subsingleton [Subsingleton M] (hα : 0 < α) :
    Module.IsCardinalPresentable R M α :=
  ⟨PEmpty.{u + 1}, PEmpty.{u + 1}, by simpa using hα, by simpa using hα,
    (0 : (PEmpty.{u + 1} →₀ R) →ₗ[R] M),
    (0 : (PEmpty.{u + 1} →₀ R) →ₗ[R] (PEmpty.{u + 1} →₀ R)),
    fun m ↦ ⟨0, Subsingleton.elim _ m⟩,
    Subsingleton.elim _ _⟩

/-- A free module $(I \to_0 R)$ over a semiring $R$ with $\#I < \alpha$ is $\alpha$-generated. -/
theorem isCardinalGenerated_finsupp {I : Type u} (hI : #I < α) :
    Module.IsCardinalGenerated R (I →₀ R) α :=
  Module.isCardinalGenerated_iff_exists_surjective_finsupp.mpr
    ⟨I, hI, LinearMap.id, Function.surjective_id⟩

/-- A free module $(I \to_0 R)$ over a semiring $R$ with $\#I < \alpha$ is $\alpha$-presentable. -/
theorem isCardinalPresentable_finsupp {I : Type u} (hI : #I < α) :
    Module.IsCardinalPresentable R (I →₀ R) α := by
  have h0 : (0 : Cardinal.{u}) < α := (zero_le : 0 ≤ #I).trans_lt hI
  refine ⟨I, PEmpty.{u + 1}, hI, by simpa using h0, LinearMap.id, 0, Function.surjective_id, ?_⟩
  rw [LinearMap.range_zero, LinearMap.ker_id]

/-- A semiring $R$ viewed as a left module over itself is $\alpha$-generated for every cardinal
$\alpha > 1$. -/
theorem isCardinalGenerated_self (hα : 1 < α) :
    Module.IsCardinalGenerated R R α := by
  refine ⟨{(1 : R)}, by simpa using hα, eq_top_iff.mpr fun r _ ↦ ?_⟩
  have hr := Submodule.smul_mem (Submodule.span R {(1 : R)}) r (Submodule.subset_span rfl)
  rwa [smul_eq_mul, mul_one] at hr

/-- A semiring $R$ viewed as a left module over itself is $\alpha$-presentable for every cardinal
$\alpha > 1$. -/
theorem isCardinalPresentable_self (hα : 1 < α) :
    Module.IsCardinalPresentable R R α := by
  have h1 : #(PUnit.{u + 1}) < α := by simpa using hα
  let e : (PUnit.{u + 1} →₀ R) ≃ₗ[R] R := Finsupp.uniqueLinearEquiv R R PUnit.unit
  exact (Module.IsCardinalPresentable.congr e).mp (Module.isCardinalPresentable_finsupp h1)

/-- A left $R$-module $M$ over a semiring $R$ is $\aleph_0$-presentable if and only if it is
finitely presented (`Module.FinitePresentation R M`). -/
theorem isCardinalPresentable_aleph0_iff :
    Module.IsCardinalPresentable R M ℵ₀ ↔ Module.FinitePresentation R M := by
  classical
  rw [Module.isCardinalPresentable_iff_exists_surjective_finsupp_ker]
  constructor
  · rintro ⟨I, hI, f, hf, hker⟩
    have : Finite I := Cardinal.mk_lt_aleph0_iff.mp hI
    have : Fintype I := Fintype.ofFinite I
    let s : Finset M := Finset.univ.image (fun i : I ↦ f (Finsupp.single i 1))
    let π : I → s := fun i ↦
      ⟨f (Finsupp.single i 1), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hπ : Function.Surjective π := fun ⟨_, hm⟩ ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      ⟨i, Subtype.ext hi⟩
    choose σ hσ using hπ
    have hspan : Submodule.span R (s : Set M) = ⊤ := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Finsupp.range_linearCombination,
        linearCombination_single_one, LinearMap.range_eq_top]
      exact hf
    refine ⟨⟨s, hspan, ?_⟩⟩
    have hmap_eq : (LinearMap.ker f).map (Finsupp.lmapDomain R R π) =
        LinearMap.ker (Finsupp.linearCombination R ((↑) : s → M)) := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker, Finsupp.lmapDomain_apply]
      refine ⟨?_, fun hx ↦ ⟨Finsupp.mapDomain σ x, ?_, ?_⟩⟩
      · rintro ⟨y, hy, rfl⟩
        rw [Finsupp.linearCombination_mapDomain,
          show ((↑) : s → M) ∘ π = fun i ↦ f (Finsupp.single i 1) from rfl,
          linearCombination_single_one, hy]
      · rw [← linearCombination_single_one f, Finsupp.linearCombination_mapDomain,
          show (fun i ↦ f (Finsupp.single i 1)) ∘ σ = ((↑) : s → M) from
            funext fun a ↦ congrArg Subtype.val (hσ a), hx]
      · rw [← Finsupp.mapDomain_comp, show π ∘ σ = id from funext hσ, Finsupp.mapDomain_id]
    rw [← hmap_eq]
    exact (Submodule.isCardinalGenerated_aleph0_iff.mp hker).map (Finsupp.lmapDomain R R π)
  · rintro ⟨s, hspan, hker_fg⟩
    let f : (s →₀ R) →ₗ[R] M := Finsupp.linearCombination R ((↑) : s → M)
    have hf : Function.Surjective f := by
      rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, Subtype.range_coe_subtype,
        Finset.setOfPred_mem, hspan]
    exact ⟨s, Cardinal.mk_lt_aleph0 s, f, hf,
      Submodule.isCardinalGenerated_aleph0_iff.mpr hker_fg⟩

end Module

end CardinalPresentableSemiring

/-! ### Projective modules, quotients, Schanuel's lemma, and module witnesses -/

section CardinalPresentableRing

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M] {α : Cardinal.{u}}

namespace Module

namespace IsCardinalGenerated

/-- Every $\alpha$-generated projective left $R$-module is $\alpha$-presentable. -/
theorem isCardinalPresentable_of_projective
    [Module.Projective R M] (h : Module.IsCardinalGenerated R M α) :
    Module.IsCardinalPresentable R M α := by
  rcases Module.isCardinalGenerated_iff_exists_surjective_finsupp.mp h with ⟨I, hI, f, hf⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine ⟨I, I, hI, hI, f, LinearMap.id - s.comp f, hf, ?_⟩
  ext x
  simp only [LinearMap.mem_range, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.mem_ker]
  refine ⟨?_, fun hx ↦ ⟨x, by rw [hx, map_zero, sub_zero]⟩⟩
  rintro ⟨y, rfl⟩
  have hfy : f (s (f y)) = f y := LinearMap.congr_fun hs (f y)
  rw [map_sub, hfy, sub_self]

end IsCardinalGenerated

/-- A projective left $R$-module is $\alpha$-presentable if and only if it is $\alpha$-generated. -/
theorem isCardinalPresentable_iff_isCardinalGenerated_of_projective
    [Module.Projective R M] :
    Module.IsCardinalPresentable R M α ↔ Module.IsCardinalGenerated R M α :=
  ⟨Module.IsCardinalPresentable.isCardinalGenerated,
    Module.IsCardinalGenerated.isCardinalPresentable_of_projective⟩

end Module

namespace Submodule

/-- If $\alpha$ is a regular cardinal, $N \le M$ is a submodule, $\varphi : M \to_R M'$ is linear,
and both $\varphi(N) \le M'$ and $N \cap \ker(\varphi)$ are $\alpha$-generated, then $N$ is
$\alpha$-generated. -/
theorem isCardinalGenerated_of_ker_of_map {M' : Type u} [AddCommGroup M'] [Module R M']
    (hreg : α.IsRegular) (N : Submodule R M) (φ : M →ₗ[R] M')
    (hmap : Module.IsCardinalGenerated R (N.map φ) α)
    (hker : Module.IsCardinalGenerated R (N ⊓ LinearMap.ker φ : Submodule R M) α) :
    Module.IsCardinalGenerated R N α := by
  rcases Module.isCardinalGenerated_iff_exists_surjective_finsupp.mp hmap with ⟨J, hJ, g, hg⟩
  let p : N →ₗ[R] N.map φ :=
    (φ.domRestrict N).codRestrict (N.map φ) (fun x ↦ Submodule.mem_map_of_mem x.property)
  have hp : Function.Surjective p := fun ⟨_, x, hx, hφx⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hφx⟩
  obtain ⟨g', hg'⟩ := Module.projective_lifting_property p g hp
  let ι : (N ⊓ LinearMap.ker φ : Submodule R M) →ₗ[R] N := Submodule.inclusion inf_le_left
  let π : ((N ⊓ LinearMap.ker φ : Submodule R M) × (J →₀ R)) →ₗ[R] N :=
    ι.comp (LinearMap.fst R _ _) + g'.comp (LinearMap.snd R _ _)
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨y, hy⟩ := hg (p x)
    have hpy : p (g' y) = p x := by rw [← LinearMap.comp_apply, hg', hy]
    have hker_mem : (x - g' y).val ∈ (N ⊓ LinearMap.ker φ : Submodule R M) := by
      rw [Submodule.mem_inf, LinearMap.mem_ker, Submodule.coe_sub, map_sub, sub_eq_zero]
      exact ⟨(x - g' y).property, (congr_arg Subtype.val hpy).symm⟩
    exact ⟨(⟨(x - g' y).val, hker_mem⟩, y), by ext; simp [π, ι]⟩
  exact (hker.prod hreg (Module.isCardinalGenerated_finsupp hJ)).of_surjective π hπ

end Submodule

namespace Module

namespace IsCardinalPresentable

/-- If $\alpha$ is a regular cardinal, $M$ is an $\alpha$-presentable left $R$-module,
$f : M \to_R N$ is a surjective $R$-linear map, and $\ker(f)$ is $\alpha$-generated, then $N$ is
$\alpha$-presentable. -/
theorem of_surjective {N : Type u} [AddCommGroup N] [Module R N]
    (hreg : α.IsRegular) (hM : Module.IsCardinalPresentable R M α)
    (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (hker : Module.IsCardinalGenerated R (LinearMap.ker f) α) :
    Module.IsCardinalPresentable R N α := by
  rw [Module.isCardinalPresentable_iff_exists_surjective_finsupp_ker] at hM ⊢
  rcases hM with ⟨I, hI, p, hp, hkerp⟩
  refine ⟨I, hI, f.comp p, hf.comp hp,
    Submodule.isCardinalGenerated_of_ker_of_map hreg (LinearMap.ker (f.comp p)) p ?_ ?_⟩
  · rwa [LinearMap.ker_comp, Submodule.map_comap_eq_of_surjective hp]
  · rwa [inf_eq_right.mpr (LinearMap.ker_le_ker_comp p f)]

/-- Schanuel's lemma for $\alpha$-presentable modules: if $\alpha$ is a regular cardinal, $P$ is an
$\alpha$-generated projective left $R$-module, $N$ is an $\alpha$-presentable left $R$-module, and
$q : P \to_R N$ is surjective, then $\ker(q)$ is $\alpha$-generated. -/
theorem ker_isCardinalGenerated {P N : Type u} [AddCommGroup P]
    [Module R P] [Module.Projective R P] [AddCommGroup N] [Module R N] (hreg : α.IsRegular)
    (hP : Module.IsCardinalGenerated R P α) (hN : Module.IsCardinalPresentable R N α)
    (q : P →ₗ[R] N) (hq : Function.Surjective q) :
    Module.IsCardinalGenerated R (LinearMap.ker q) α := by
  rcases Module.isCardinalPresentable_iff_exists_surjective_finsupp_ker.mp hN with
    ⟨I, hI, f, hf, hkerf⟩
  obtain ⟨l, hl⟩ := Module.projective_lifting_property f q hf
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q f hq
  let π : (P × LinearMap.ker f) →ₗ[R] LinearMap.ker q :=
    { toFun := fun p ↦ ⟨p.1 - s (l p.1 + p.2.val), by
        have hqs : ∀ u, q (s u) = f u := LinearMap.congr_fun hs
        have hfl : ∀ u, f (l u) = q u := LinearMap.congr_fun hl
        rw [LinearMap.mem_ker, map_sub, map_add, map_add, hqs, hqs, hfl, p.2.property, add_zero,
          sub_self]⟩
      map_add' := fun p₁ p₂ ↦ by
        ext
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
        abel
      map_smul' := fun r p ↦ by ext; simp [smul_sub] }
  have hπ_surj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    have hflx : f (l x) = 0 := (LinearMap.congr_fun hl x).trans (LinearMap.mem_ker.mp hx)
    exact ⟨(x, ⟨-l x, by simp [hflx]⟩), by ext; simp [π]⟩
  exact (hP.prod hreg hkerf).of_surjective π hπ_surj

end IsCardinalPresentable

/-- Positive module witness: $\mathbb{Z}$ is $\aleph_0$-presentable over $\mathbb{Z}$. -/
theorem isCardinalPresentable_int_aleph0 : Module.IsCardinalPresentable ℤ ℤ ℵ₀ :=
  Module.isCardinalPresentable_self (by simp)

/-- Negative module witness: the countably infinite free $\mathbb{Z}$-module
$\mathbb{N} \to_0 \mathbb{Z}$ is not $\aleph_0$-generated. -/
theorem not_isCardinalGenerated_finsupp_nat_int_aleph0 :
    ¬ Module.IsCardinalGenerated ℤ (ℕ →₀ ℤ) ℵ₀ := by
  let b : Module.Basis ℕ ℤ (ℕ →₀ ℤ) := Finsupp.basisSingleOne
  rw [Module.isCardinalGenerated_iff_spanRank_lt, ← b.mk_eq_spanRank,
    Cardinal.mk_range_eq b b.injective]
  simp

/-- Negative module witness: the countably infinite free $\mathbb{Z}$-module
$\mathbb{N} \to_0 \mathbb{Z}$ is not $\aleph_0$-presentable. -/
theorem not_isCardinalPresentable_finsupp_nat_int_aleph0 :
    ¬ Module.IsCardinalPresentable ℤ (ℕ →₀ ℤ) ℵ₀ :=
  fun h ↦ Module.not_isCardinalGenerated_finsupp_nat_int_aleph0 h.isCardinalGenerated

end Module

end CardinalPresentableRing

/-! ### Cardinality bounds for finitely supported functions and finite subsets -/

section CardinalBounds

namespace Cardinal

/-- If $\alpha$ is a regular cardinal, $\#I < \alpha$, and $\#R < \alpha$ for a type $R$ with zero,
then the type of finitely supported functions $I \to_0 R$ has cardinality $\#(I \to_0 R) < \alpha$.
-/
theorem mk_finsupp_lt_of_isRegular {R : Type u} [Zero R] {α : Cardinal.{u}} {I : Type u}
    (hreg : α.IsRegular) (hI : #I < α) (hR : #R < α) :
    #(I →₀ R) < α := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · exact (mk_lt_aleph0 (I →₀ R)).trans_le hreg.aleph0_le
  · rcases subsingleton_or_nontrivial R with hSubR | hNontrivR
    · exact (mk_lt_aleph0 (I →₀ R)).trans_le hreg.aleph0_le
    · rcases fintypeOrInfinite I with hFinI | hInfI
      · rcases fintypeOrInfinite R with hFinR | hInfR
        · have : Finite (I →₀ R) := Finite.of_equiv (I → R) Finsupp.equivFunOnFinite.symm
          exact (mk_lt_aleph0 (I →₀ R)).trans_le hreg.aleph0_le
        · rw [Cardinal.mk_finsupp_of_infinite']
          exact max_lt hI hR
      · rw [Cardinal.mk_finsupp_of_infinite]
        exact max_lt hI hR

/-- For a regular cardinal $\alpha$ and a type $A$ with $\#A < \alpha$, the type of finite subsets
`Finset A` satisfies $\#(\mathrm{Finset}\ A) < \alpha$. -/
theorem mk_finset_lt_of_isRegular {α : Cardinal.{u}} {A : Type u}
    (hreg : α.IsRegular) (hA : #A < α) : #(Finset A) < α := by
  rcases fintypeOrInfinite A with hFin | hInf
  · exact (mk_lt_aleph0 (Finset A)).trans_le hreg.aleph0_le
  · rw [Cardinal.mk_finset_of_infinite]
    exact hA

end Cardinal

end CardinalBounds

/-! ### Cardinal-coherent rings, hierarchy, projective submodules, and the ideal criterion -/

section CardinalCoherentRings

variable (R : Type u) [Ring R] (α : Cardinal.{u})

namespace Ring

/-- A ring $R$ is $\alpha$-coherent if every $\alpha$-generated left $R$-module in the same universe
is $\alpha$-presentable. -/
def IsCardinalCoherent : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M],
    Module.IsCardinalGenerated R M α → Module.IsCardinalPresentable R M α

/-- Unfolding characterization of `Ring.IsCardinalCoherent`: `R` is $\alpha$-coherent if and only if
every $\alpha$-generated left `R`-module in the same universe is $\alpha$-presentable. -/
@[grind =]
theorem isCardinalCoherent_iff :
    Ring.IsCardinalCoherent R α ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M],
        Module.IsCardinalGenerated R M α → Module.IsCardinalPresentable R M α :=
  Iff.rfl

/-- A ring $R$ is submodule-$\alpha$-coherent if every $\alpha$-generated submodule of an
$\alpha$-presentable left $R$-module is $\alpha$-presentable. -/
def IsCardinalSubmoduleCoherent : Prop :=
  ∀ (P : Type u) [AddCommGroup P] [Module R P],
    Module.IsCardinalPresentable R P α →
      ∀ (K : Submodule R P),
        Module.IsCardinalGenerated R K α → Module.IsCardinalPresentable R K α

/-- Unfolding characterization of `Ring.IsCardinalSubmoduleCoherent`: `R` is
submodule-$\alpha$-coherent if and only if every $\alpha$-generated submodule of an
$\alpha$-presentable left `R`-module is $\alpha$-presentable. -/
@[grind =]
theorem isCardinalSubmoduleCoherent_iff :
    Ring.IsCardinalSubmoduleCoherent R α ↔
      ∀ (P : Type u) [AddCommGroup P] [Module R P],
        Module.IsCardinalPresentable R P α →
          ∀ (K : Submodule R P),
            Module.IsCardinalGenerated R K α → Module.IsCardinalPresentable R K α :=
  Iff.rfl

/-- A ring $R$ is ideal-$\alpha$-coherent if every $\alpha$-generated left ideal $I \le R$ is
$\alpha$-presentable as a left $R$-module. -/
def IsCardinalIdealCoherent : Prop :=
  ∀ (I : Ideal R),
    Module.IsCardinalGenerated R I α → Module.IsCardinalPresentable R I α

/-- Unfolding characterization of `Ring.IsCardinalIdealCoherent`: `R` is ideal-$\alpha$-coherent
if and only if every $\alpha$-generated left ideal of `R` is $\alpha$-presentable. -/
@[grind =]
theorem isCardinalIdealCoherent_iff :
    Ring.IsCardinalIdealCoherent R α ↔
      ∀ (I : Ideal R),
        Module.IsCardinalGenerated R I α → Module.IsCardinalPresentable R I α :=
  Iff.rfl

end Ring

variable {R α}

namespace Ring

namespace IsCardinalCoherent

/-- Every $\alpha$-coherent ring is submodule-$\alpha$-coherent. -/
theorem isCardinalSubmoduleCoherent (h : Ring.IsCardinalCoherent R α) :
    Ring.IsCardinalSubmoduleCoherent R α := fun _ _ _ _ K hK ↦ h K hK

/-- Every $\alpha$-coherent ring is ideal-$\alpha$-coherent. -/
theorem isCardinalIdealCoherent (h : Ring.IsCardinalCoherent R α) :
    Ring.IsCardinalIdealCoherent R α := fun I hI ↦ h I hI

/-- Over an $\alpha$-coherent ring $R$ with $\alpha$ regular, every left ideal $I \le R$ is
$\alpha$-presentable (and in particular $\alpha$-generated). -/
theorem isCardinalPresentable_ideal (hreg : α.IsRegular)
    (h : Ring.IsCardinalCoherent R α) (I : Ideal R) :
    Module.IsCardinalPresentable R I α := by
  have h1 : (1 : Cardinal.{u}) < α := Cardinal.one_lt_aleph0.trans_le hreg.aleph0_le
  have hquotPres : Module.IsCardinalPresentable R (R ⧸ I) α :=
    h (R ⧸ I) ((Module.isCardinalGenerated_self h1).of_surjective (Submodule.mkQ I)
      (Submodule.Quotient.mk_surjective I))
  have hkerGen : Module.IsCardinalGenerated R (LinearMap.ker (Submodule.mkQ I)) α :=
    hquotPres.ker_isCardinalGenerated hreg (Module.isCardinalGenerated_self h1)
      (Submodule.mkQ I) (Submodule.Quotient.mk_surjective I)
  rw [Submodule.ker_mkQ] at hkerGen
  exact h I hkerGen

end IsCardinalCoherent

namespace IsCardinalSubmoduleCoherent

/-- For $\alpha > 1$, every submodule-$\alpha$-coherent ring is ideal-$\alpha$-coherent. -/
theorem isCardinalIdealCoherent
    (h : Ring.IsCardinalSubmoduleCoherent R α) (hα : 1 < α) : Ring.IsCardinalIdealCoherent R α :=
  fun I hI ↦ h R (Module.isCardinalPresentable_self hα) I hI

end IsCardinalSubmoduleCoherent

/-- If $\alpha$ is a regular cardinal and $\#R < \alpha$, then $R$ is $\alpha$-coherent. -/
theorem isCardinalCoherent_of_card_lt (hreg : α.IsRegular) (hR : #R < α) :
    Ring.IsCardinalCoherent R α := by
  intro M _ _ hM
  rcases Module.isCardinalGenerated_iff_exists_surjective_finsupp.mp hM with ⟨I, hI, f, hf⟩
  have hcard : #(LinearMap.ker f) < α :=
    (Cardinal.mk_subtype_le _).trans_lt (Cardinal.mk_finsupp_lt_of_isRegular hreg hI hR)
  exact Module.isCardinalPresentable_iff_exists_surjective_finsupp_ker.mpr
    ⟨I, hI, f, hf, Set.univ, by simpa using hcard, by simp⟩

/-- Every finite ring is $\aleph_0$-coherent. -/
theorem isCardinalCoherent_aleph0_of_finite [Finite R] :
    Ring.IsCardinalCoherent R ℵ₀ :=
  Ring.isCardinalCoherent_of_card_lt Cardinal.isRegular_aleph0 (Cardinal.mk_lt_aleph0 R)

/-- If every $\alpha$-generated left ideal $I \le R$ is projective as a left $R$-module, then $R$ is
ideal-$\alpha$-coherent. -/
theorem isCardinalIdealCoherent_of_forall_ideal_projective
    (hproj : ∀ (I : Ideal R), Module.IsCardinalGenerated R I α → Module.Projective R I) :
    Ring.IsCardinalIdealCoherent R α := by
  intro I hI
  have : Module.Projective R I := hproj I hI
  exact hI.isCardinalPresentable_of_projective

/-- If $\alpha$ is a regular cardinal and every $\alpha$-generated submodule of every projective
left $R$-module is projective, then $R$ is submodule-$\alpha$-coherent. -/
theorem isCardinalSubmoduleCoherent_of_forall_submodule_projective
    (hreg : α.IsRegular)
    (hproj : ∀ (Q : Type u) [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
      (K : Submodule R Q), Module.IsCardinalGenerated R K α → Module.Projective R K) :
    Ring.IsCardinalSubmoduleCoherent R α := by
  intro P _ _ hP K hK
  rw [Module.isCardinalPresentable_iff_exists_surjective_finsupp_ker] at hP ⊢
  rcases hP with ⟨I, hI, f, hf, hkerf⟩
  rcases Module.isCardinalGenerated_iff_exists_surjective_finsupp.mp hK with ⟨J, hJ, g, hg⟩
  obtain ⟨g', hg'⟩ := Module.projective_lifting_property f (K.subtype.comp g) hf
  let G : ((J →₀ R) × LinearMap.ker f) →ₗ[R] (I →₀ R) :=
    g'.comp (LinearMap.fst R (J →₀ R) (LinearMap.ker f)) +
      (LinearMap.ker f).subtype.comp (LinearMap.snd R (J →₀ R) (LinearMap.ker f))
  have hdomGen : Module.IsCardinalGenerated R ((J →₀ R) × LinearMap.ker f) α :=
    (Module.isCardinalGenerated_finsupp hJ).prod hreg hkerf
  have hrangeGen : Module.IsCardinalGenerated R (LinearMap.range G) α :=
    hdomGen.of_surjective G.rangeRestrict (LinearMap.surjective_rangeRestrict G)
  have : Module.Projective R (LinearMap.range G) := hproj (I →₀ R) (LinearMap.range G) hrangeGen
  obtain ⟨s, hs⟩ := Module.projective_lifting_property G.rangeRestrict LinearMap.id
    (LinearMap.surjective_rangeRestrict G)
  let π : ((J →₀ R) × LinearMap.ker f) →ₗ[R] LinearMap.ker g :=
    { toFun := fun p ↦ ⟨p.1 - (s (G.rangeRestrict p)).1, by
        have hG : G (p - s (G.rangeRestrict p)) = 0 := by
          rw [map_sub G, sub_eq_zero]
          exact (congr_arg Subtype.val (LinearMap.congr_fun hs (G.rangeRestrict p))).symm
        have hfG : f (G (p - s (G.rangeRestrict p))) = 0 := by rw [hG, map_zero]
        have h2 : f ((p.2 - (s (G.rangeRestrict p)).2).val) = 0 :=
          (p.2 - (s (G.rangeRestrict p)).2).property
        have hfg' : f (g' (p.1 - (s (G.rangeRestrict p)).1)) = 0 := by simpa [G, h2] using hfG
        exact Subtype.ext ((LinearMap.congr_fun hg' _).symm.trans hfg')⟩
      map_add' := fun p q ↦ by ext; simp [sub_add_sub_comm]
      map_smul' := fun r p ↦ by ext; simp [smul_sub] }
  have hπ_surj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    have h1 : f (g' x) = K.subtype (g x) := LinearMap.congr_fun hg' x
    have hfg'x : f (g' x) = 0 := by rw [h1, LinearMap.mem_ker.mp hx, map_zero]
    let p : (J →₀ R) × LinearMap.ker f := (x, ⟨-g' x, by simp [hfg'x]⟩)
    have hGp : G.rangeRestrict p = 0 := by ext; simp [G, p]
    exact ⟨p, by ext; simp [π, hGp, p]⟩
  exact ⟨J, hJ, g, hg, hdomGen.of_surjective π hπ_surj⟩

end Ring

namespace Submodule

/-- If $\alpha$ is a regular cardinal and every left ideal of $R$ is $\alpha$-generated, then for
any submodule $K \le (A \to_0 R)$ and any finite subset $s \subseteq A$, the intersection of $K$
with the submodule of functions supported on $s$ is $\alpha$-generated. -/
theorem isCardinalGenerated_supported_finset {A : Type u} (hreg : α.IsRegular)
    (hI : ∀ I : Ideal R, Module.IsCardinalGenerated R I α)
    (K : Submodule R (A →₀ R)) (s : Finset A) :
    Module.IsCardinalGenerated R
      (K ⊓ Finsupp.supported R R (s : Set A) : Submodule R (A →₀ R)) α := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨∅, by simpa using hreg.pos, ?_⟩
    rw [Submodule.span_empty, eq_comm, eq_bot_iff]
    rintro ⟨x, hx⟩ -
    rw [Submodule.mem_inf, Finsupp.mem_supported, Finset.coe_empty, Set.subset_empty_iff,
      Finset.coe_eq_empty, Finsupp.support_eq_empty] at hx
    exact Subtype.ext hx.2
  | @insert a s ha ih =>
    let N : Submodule R (A →₀ R) := K ⊓ Finsupp.supported R R ((insert a s : Finset A) : Set A)
    let φ : (A →₀ R) →ₗ[R] R := FunLike.evalLinearMap R (A →₀ R) a
    have hker_eq : (N ⊓ LinearMap.ker φ : Submodule R (A →₀ R)) =
        K ⊓ Finsupp.supported R R (s : Set A) := by
      ext x
      simp only [N, φ, Submodule.mem_inf, Finsupp.mem_supported, Finset.coe_insert,
        LinearMap.mem_ker, FunLike.evalLinearMap_apply]
      refine ⟨fun ⟨⟨hxK, hxs⟩, hxa⟩ ↦ ⟨hxK, fun b hb ↦ ?_⟩,
        fun ⟨hxK, hxs⟩ ↦ ⟨⟨hxK, Set.Subset.trans hxs (Set.subset_insert a s)⟩, ?_⟩⟩
      · rcases Set.mem_insert_iff.mp (hxs hb) with rfl | hbs
        · exact False.elim (Finsupp.mem_support_iff.mp hb hxa)
        · exact hbs
      · by_contra hxa
        exact ha (hxs (Finsupp.mem_support_iff.mpr hxa))
    refine Submodule.isCardinalGenerated_of_ker_of_map hreg N φ (hI (N.map φ)) ?_
    rwa [hker_eq]

/-- If $\alpha$ is a regular cardinal, $\#A < \alpha$, and every left ideal of $R$ is
$\alpha$-generated, then every submodule $K \le (A \to_0 R)$ is $\alpha$-generated. -/
theorem isCardinalGenerated_finsupp_of_forall_ideal {A : Type u} (hreg : α.IsRegular)
    (hA : #A < α) (hI : ∀ I : Ideal R, Module.IsCardinalGenerated R I α)
    (K : Submodule R (A →₀ R)) :
    Module.IsCardinalGenerated R K α := by
  have hfin : ∀ s : Finset A, ∃ J : Type u, #J < α ∧
      ∃ f : (J →₀ R) →ₗ[R] (K ⊓ Finsupp.supported R R (s : Set A) : Submodule R (A →₀ R)),
        Function.Surjective f := fun s ↦
    Module.isCardinalGenerated_iff_exists_surjective_finsupp.mp
      (Submodule.isCardinalGenerated_supported_finset hreg hI K s)
  choose J hJ f hf using hfin
  rw [Module.isCardinalGenerated_iff_exists_surjective_finsupp]
  refine ⟨Σ s : Finset A, J s, ?_,
    Finsupp.linearCombination R (fun p : Σ s : Finset A, J s ↦
      Submodule.inclusion inf_le_left (f p.1 (Finsupp.single p.2 1))), ?_⟩
  · rw [Cardinal.mk_sigma]
    have hFinA : Cardinal.lift.{u} #(Finset A) < α := by
      simpa using Cardinal.mk_finset_lt_of_isRegular hreg hA
    exact Cardinal.sum_lt_lift_of_isRegular hreg hFinA hJ
  · rintro ⟨x, hxK⟩
    let s : Finset A := x.support
    obtain ⟨y, hy⟩ := hf s ⟨x, Submodule.mem_inf.mpr
      ⟨hxK, (Finsupp.mem_supported R x).mpr Set.Subset.rfl⟩⟩
    let emb : J s ↪ Σ t : Finset A, J t :=
      ⟨fun j ↦ ⟨s, j⟩, fun _ _ h ↦ heq_iff_eq.mp (Sigma.mk.inj_iff.mp h).2⟩
    refine ⟨Finsupp.embDomain emb y, ?_⟩
    rw [Finsupp.linearCombination_embDomain,
      show ((fun p : Σ t : Finset A, J t ↦
        Submodule.inclusion inf_le_left (f p.1 (Finsupp.single p.2 1))) ∘ emb) =
          fun j ↦ (Submodule.inclusion inf_le_left).comp (f s) (Finsupp.single j 1) from rfl,
      linearCombination_single_one, LinearMap.comp_apply, hy]
    rfl

end Submodule

namespace Ring

/-- Ideal criterion for $\alpha$-coherence: if $\alpha$ is a regular cardinal and every left ideal
$I \le R$ is $\alpha$-generated, then $R$ is $\alpha$-coherent. -/
theorem isCardinalCoherent_of_forall_ideal (hreg : α.IsRegular)
    (hI : ∀ I : Ideal R, Module.IsCardinalGenerated R I α) :
    Ring.IsCardinalCoherent R α := by
  intro M _ _ hM
  rcases Module.isCardinalGenerated_iff_exists_surjective_finsupp.mp hM with ⟨A, hA, f, hf⟩
  exact Module.isCardinalPresentable_iff_exists_surjective_finsupp_ker.mpr
    ⟨A, hA, f, hf, Submodule.isCardinalGenerated_finsupp_of_forall_ideal hreg hA hI _⟩

/-- If $\alpha$ is a regular cardinal and every left ideal $I \le R$ is $\alpha$-generated, then $R$
is submodule-$\alpha$-coherent. -/
theorem isCardinalSubmoduleCoherent_of_forall_ideal (hreg : α.IsRegular)
    (hI : ∀ I : Ideal R, Module.IsCardinalGenerated R I α) :
    Ring.IsCardinalSubmoduleCoherent R α :=
  (Ring.isCardinalCoherent_of_forall_ideal hreg hI).isCardinalSubmoduleCoherent

/-- Ideal characterization of $\alpha$-coherent rings: for a regular cardinal $\alpha$, $R$ is
$\alpha$-coherent if and only if every left ideal $I \le R$ is $\alpha$-generated. -/
theorem isCardinalCoherent_iff_forall_ideal (hreg : α.IsRegular) :
    Ring.IsCardinalCoherent R α ↔ ∀ I : Ideal R, Module.IsCardinalGenerated R I α :=
  ⟨fun h I ↦ (h.isCardinalPresentable_ideal hreg I).isCardinalGenerated,
    Ring.isCardinalCoherent_of_forall_ideal hreg⟩

/-- For a regular cardinal $\alpha$, every left ideal $I \le R$ is $\alpha$-generated if and only if
for every index type $A$ with $\#A < \alpha$, every submodule of the free module $A \to_0 R$ is
$\alpha$-generated. -/
theorem forall_ideal_isCardinalGenerated_iff_forall_finsupp_submodule
    (hreg : α.IsRegular) :
    (∀ I : Ideal R, Module.IsCardinalGenerated R I α) ↔
      ∀ (A : Type u), #A < α → ∀ (K : Submodule R (A →₀ R)),
        Module.IsCardinalGenerated R K α := by
  refine ⟨fun hI A hA K ↦ Submodule.isCardinalGenerated_finsupp_of_forall_ideal hreg hA hI K,
    fun hF I ↦ ?_⟩
  have h1 : #(PUnit.{u + 1}) < α := by simpa using Cardinal.one_lt_aleph0.trans_le hreg.aleph0_le
  let e : (PUnit.{u + 1} →₀ R) ≃ₗ[R] R := Finsupp.uniqueLinearEquiv R R PUnit.unit
  let K : Submodule R (PUnit.{u + 1} →₀ R) := Submodule.comap e.toLinearMap I
  let eI : K ≃ₗ[R] I :=
    e.submoduleMap K ≪≫ₗ LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_of_surjective e.surjective I)
  exact (Module.IsCardinalGenerated.congr eI).mp (hF PUnit.{u + 1} h1 K)

/-- Every left Noetherian ring $R$ is $\alpha$-coherent for every regular cardinal $\alpha$. -/
theorem isCardinalCoherent_of_isNoetherianRing [IsNoetherianRing R] (hreg : α.IsRegular) :
    Ring.IsCardinalCoherent R α :=
  Ring.isCardinalCoherent_of_forall_ideal hreg fun I ↦
    (Submodule.isCardinalGenerated_aleph0_iff.mpr (IsNoetherian.noetherian I)).mono hreg.aleph0_le

/-- Every left Noetherian ring is submodule-$\alpha$-coherent for every regular $\alpha$. -/
theorem isCardinalSubmoduleCoherent_of_isNoetherianRing [IsNoetherianRing R]
    (hreg : α.IsRegular) : Ring.IsCardinalSubmoduleCoherent R α :=
  (Ring.isCardinalCoherent_of_isNoetherianRing hreg).isCardinalSubmoduleCoherent

/-- Every left Noetherian ring is ideal-$\alpha$-coherent for every regular cardinal $\alpha$. -/
theorem isCardinalIdealCoherent_of_isNoetherianRing [IsNoetherianRing R]
    (hreg : α.IsRegular) : Ring.IsCardinalIdealCoherent R α :=
  (Ring.isCardinalCoherent_of_isNoetherianRing hreg).isCardinalIdealCoherent

/-! ### Exact $\aleph_0$-specialization bridges for rings -/

/-- A ring $R$ is ideal-$\aleph_0$-coherent if and only if it is left coherent
(`TauCeti.IsCoherentRing R`). -/
theorem isCardinalIdealCoherent_aleph0_iff :
    Ring.IsCardinalIdealCoherent R ℵ₀ ↔ TauCeti.IsCoherentRing R := by
  rw [Ring.isCardinalIdealCoherent_iff, TauCeti.isCoherentRing_iff_ideal_finitePresentation]
  exact ⟨fun h I hI ↦ Module.isCardinalPresentable_aleph0_iff.mp
      (h I (Submodule.isCardinalGenerated_aleph0_iff.mpr hI)),
    fun h I hI ↦ Module.isCardinalPresentable_aleph0_iff.mpr
      (h (Submodule.isCardinalGenerated_aleph0_iff.mp hI))⟩

/-- A ring $R$ is submodule-$\aleph_0$-coherent if and only if it is left coherent
(`TauCeti.IsCoherentRing R`). -/
theorem isCardinalSubmoduleCoherent_aleph0_iff :
    Ring.IsCardinalSubmoduleCoherent R ℵ₀ ↔ TauCeti.IsCoherentRing R := by
  refine ⟨fun h ↦ Ring.isCardinalIdealCoherent_aleph0_iff.mp
    (h.isCardinalIdealCoherent Cardinal.one_lt_aleph0), fun hcoh ↦ ?_⟩
  have : TauCeti.IsCoherentRing R := hcoh
  rw [Ring.isCardinalSubmoduleCoherent_iff]
  intro P _ _ hP K hK
  have : Module.FinitePresentation R P := Module.isCardinalPresentable_aleph0_iff.mp hP
  have hPcoh : Module.IsCoherent R P := TauCeti.IsCoherentRing.isCoherent_of_finitePresentation
  exact Module.isCardinalPresentable_aleph0_iff.mpr
    (hPcoh.finitePresentation_of_fg (Submodule.isCardinalGenerated_aleph0_iff.mp hK))

/-- A ring $R$ is $\aleph_0$-coherent if and only if it is left Noetherian
(`IsNoetherianRing R`). -/
theorem isCardinalCoherent_aleph0_iff :
    Ring.IsCardinalCoherent R ℵ₀ ↔ IsNoetherianRing R := by
  rw [Ring.isCardinalCoherent_iff_forall_ideal Cardinal.isRegular_aleph0,
    isNoetherianRing_iff_ideal_fg]
  exact forall_congr' fun _ ↦ Submodule.isCardinalGenerated_aleph0_iff

/-! ### Positive and negative ring witnesses -/

/-- Positive witness: $\mathbb{Z}/2\mathbb{Z}$ is $\aleph_0$-coherent. -/
theorem isCardinalCoherent_zmod_two_aleph0 : Ring.IsCardinalCoherent (ZMod 2) ℵ₀ :=
  Ring.isCardinalCoherent_aleph0_of_finite

/-- Positive witness: $\mathbb{Z}/2\mathbb{Z}$ is submodule-$\aleph_0$-coherent. -/
theorem isCardinalSubmoduleCoherent_zmod_two_aleph0 :
    Ring.IsCardinalSubmoduleCoherent (ZMod 2) ℵ₀ :=
  Ring.isCardinalCoherent_zmod_two_aleph0.isCardinalSubmoduleCoherent

/-- Positive witness: $\mathbb{Z}/2\mathbb{Z}$ is ideal-$\aleph_0$-coherent. -/
theorem isCardinalIdealCoherent_zmod_two_aleph0 : Ring.IsCardinalIdealCoherent (ZMod 2) ℵ₀ :=
  Ring.isCardinalCoherent_zmod_two_aleph0.isCardinalIdealCoherent

/-- Negative witness for `Ring.IsCardinalIdealCoherent`: the trivial square-zero extension
$\mathbb{Z} \ltimes (\mathbb{N} \to_0 \mathbb{Z})$ is not ideal-$\aleph_0$-coherent because its
principal ideal generated by $(0, e_0)$ has non-finitely generated annihilator
$0 \oplus (\mathbb{N} \to_0 \mathbb{Z})$. -/
theorem not_isCardinalIdealCoherent_trivSqZeroExt_aleph0 :
    ¬ Ring.IsCardinalIdealCoherent (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) ℵ₀ := by
  intro hcoh
  let e0 : TrivSqZeroExt ℤ (ℕ →₀ ℤ) := TrivSqZeroExt.inr (Finsupp.single 0 1)
  let d := LinearMap.mulLeft (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) e0
  have hIGen : Module.IsCardinalGenerated (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) (LinearMap.range d) ℵ₀ :=
    (Module.isCardinalGenerated_self Cardinal.one_lt_aleph0).of_surjective d.rangeRestrict
      (LinearMap.surjective_rangeRestrict d)
  have hkerGen :
      Module.IsCardinalGenerated (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) (LinearMap.ker d.rangeRestrict) ℵ₀ :=
    (hcoh (LinearMap.range d) hIGen).ker_isCardinalGenerated Cardinal.isRegular_aleph0
      (Module.isCardinalGenerated_self Cardinal.one_lt_aleph0)
      d.rangeRestrict (LinearMap.surjective_rangeRestrict d)
  rw [LinearMap.ker_rangeRestrict] at hkerGen
  rcases hkerGen with ⟨s, hs, hspan⟩
  let π : LinearMap.ker d → (ℕ →₀ ℤ) := fun x ↦ x.val.snd
  refine Module.not_isCardinalGenerated_finsupp_nat_int_aleph0
    ⟨π '' s, Cardinal.mk_image_le.trans_lt hs, eq_top_iff.mpr fun m _ ↦ ?_⟩
  have hm_ker : (TrivSqZeroExt.inr m : TrivSqZeroExt ℤ (ℕ →₀ ℤ)) ∈ LinearMap.ker d := by
    rw [LinearMap.mem_ker]; ext <;> simp [d, e0]
  have hvan :
      ∀ z ∈ Submodule.span (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) s, π z ∈ Submodule.span ℤ (π '' s) :=
    fun z hz ↦ Submodule.span_induction (fun y hy ↦ Submodule.subset_span ⟨y, hy, rfl⟩)
      (by simp [π]) (fun u v _ _ hu hv ↦ Submodule.add_mem _ hu hv) (fun r u _ hu ↦ by
        have hk : e0 * u.val = 0 := by
          rw [← LinearMap.mulLeft_apply (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) e0]
          exact LinearMap.mem_ker.mp u.property
        have hru : u.val.fst = 0 := by
          simpa [e0] using congr_arg (fun w : TrivSqZeroExt ℤ (ℕ →₀ ℤ) ↦ w.snd (0 : ℕ)) hk
        have hπru : π (r • u) = r.fst • π u := by
          dsimp only [π]
          rw [SetLike.val_smul, smul_eq_mul, TrivSqZeroExt.snd_mul, hru, MulOpposite.op_zero,
            zero_smul, add_zero]
        exact hπru ▸ Submodule.smul_mem _ r.fst hu) hz
  exact hvan ⟨TrivSqZeroExt.inr m, hm_ker⟩ (hspan.symm ▸ Submodule.mem_top)

/-- Negative witness for `Ring.IsCardinalSubmoduleCoherent`: the trivial square-zero extension
$\mathbb{Z} \ltimes (\mathbb{N} \to_0 \mathbb{Z})$ is not submodule-$\aleph_0$-coherent. -/
theorem not_isCardinalSubmoduleCoherent_trivSqZeroExt_aleph0 :
    ¬ Ring.IsCardinalSubmoduleCoherent (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) ℵ₀ :=
  fun h ↦ Ring.not_isCardinalIdealCoherent_trivSqZeroExt_aleph0
    (h.isCardinalIdealCoherent Cardinal.one_lt_aleph0)

/-- Negative witness for `Ring.IsCardinalCoherent`: the product ring $\mathbb{N} \to \mathbb{Z}$ is
not $\aleph_0$-coherent. -/
theorem not_isCardinalCoherent_nat_arrow_int_aleph0 :
    ¬ Ring.IsCardinalCoherent (ℕ → ℤ) ℵ₀ := by
  classical
  intro h
  let I : Ideal (ℕ → ℤ) :=
    { carrier := {x : ℕ → ℤ | (Function.support x).Finite}
      add_mem' := fun {a b} ha hb ↦ (ha.union hb).subset (Function.support_add a b)
      zero_mem' := by simp
      smul_mem' := fun r {a} ha ↦ ha.subset fun i hi ↦ by
        simp only [Function.mem_support, smul_eq_mul] at hi ⊢
        exact right_ne_zero_of_mul hi }
  rcases (h.isCardinalPresentable_ideal Cardinal.isRegular_aleph0 I).isCardinalGenerated with
    ⟨s, hs, hspan⟩
  have hfin : s.Finite := Cardinal.mk_set_lt_aleph0_iff.mp hs
  have hcov : ⋃ y ∈ s, Function.support (y : ℕ → ℤ) ≠ Set.univ := fun huniv ↦
    Set.infinite_univ (huniv ▸ hfin.biUnion fun y _ ↦ y.property)
  obtain ⟨n, hn⟩ := Set.nonempty_compl.mpr hcov
  have hvanish : ∀ x ∈ Submodule.span (ℕ → ℤ) s, (x : ℕ → ℤ) n = 0 := fun x hx ↦
    Submodule.span_induction
      (fun y hy ↦ by_contra fun hyn ↦ hn (Set.mem_iUnion₂.mpr ⟨y, hy, hyn⟩))
      rfl (fun u v _ _ hu hv ↦ by simp [hu, hv])
      (fun r u _ hu ↦ by rw [SetLike.val_smul, smul_eq_mul, Pi.mul_apply, hu, mul_zero]) hx
  let e : I := ⟨Pi.single n 1, (Set.finite_singleton n).subset Pi.support_single_subset⟩
  have he : (e : ℕ → ℤ) n = 0 := hvanish e (hspan.symm ▸ Submodule.mem_top)
  simp [e] at he

end Ring

end CardinalCoherentRings

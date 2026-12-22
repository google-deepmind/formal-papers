module

public import PaperLib.LinearAlgebra.Projectivization.Spread
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Projective Pseudo-Arcs, Desarguesian Spreads, Projections, and Pseudo-Ovals

This module develops the paper-independent theory of projective pseudo-arcs, Desarguesian spreads,
projective projections of subspace families, and pseudo-ovals over arbitrary and finite fields,
built on top of `PaperLib.LinearAlgebra.Projectivization.Spread` and proved strictly under
standard Lean axioms.

1. **Pseudo-arcs and pseudo-ovals (`Projectivization.IsPseudoArc`,
   `Projectivization.IsPseudoOval`)**:
   - A *pseudo-arc* of $(h - 1)$-spaces of parameter $k$ in a $kh$-dimensional $F$-vector space $V$
     is an injective family $\pi : \iota \to \mathrm{Submodule}\ F\ V$ of $h$-dimensional
     subspaces such that every $k$-element subset spans $V$.
   - Over a finite field $F$, a *pseudo-oval* of $(h - 1)$-spaces in $\mathrm{PG}(3h - 1, F)$ is a
     pseudo-arc of parameter $k = 3$ of cardinality $|F|^h + 1$.
2. **Desarguesian spreads (`Projectivization.stdDesarguesianSpread`,
   `Projectivization.IsDesarguesianSpread`)**:
   - For a field extension $E / F$, `stdDesarguesianSpread F E k` is the set of $1$-dimensional
     $E$-subspaces of $E^k$ viewed as $F$-subspaces via restriction of scalars, and
     `IsDesarguesianSpread E k S` asserts that $S$ is the image of `stdDesarguesianSpread F E k`
     under an $F$-linear isomorphism $E^k \simeq_F V$.
   - Both `stdDesarguesianSpread F E k` and every Desarguesian spread are spreads of
     $[E : F]$-dimensional subspaces (`isSpread_stdDesarguesianSpread`,
     `IsDesarguesianSpread.isSpread`).
   - When $[E : F] = 1$, any family of $1$-dimensional subspaces of a $k$-dimensional space $V$
     embeds into a Desarguesian spread (`exists_isDesarguesianSpread_of_finrank_eq_one`).
3. **Projective projections (`Projectivization.projSystemProjSet`,
   `Projectivization.projSystemProj`)**:
   - Projecting a pseudo-arc of parameter $k \ge 3$ (with $|\iota| \ge k$) from one of its elements
     yields a pseudo-arc of parameter $k - 1$ in the quotient space (`IsPseudoArc.proj`).
   - Projecting a Desarguesian spread from one of its members yields a Desarguesian spread of
     parameter $k - 1$ (`IsDesarguesianSpread.proj`).
4. **Sharpness and concrete witnesses**:
   - Non-disjoint distinct members obstruct the pseudo-arc condition
     (`not_isPseudoArc_of_not_disjoint`).
   - Concrete witnesses in $\mathbb{F}_2^3$: a $3$-point pseudo-oval
     (`exists_isPseudoOval_fin_three_zmod_two`), a $4$-point pseudo-arc / hyperoval
     (`exists_isPseudoArc_fin_four_zmod_two`), and a pairwise disjoint collinear triple failing
     the pseudo-arc property (`exists_not_isPseudoArc_collinear_zmod_two`).

## Main declarations

* `Projectivization.IsPseudoArc`, `Projectivization.isPseudoArc_def`,
  `Projectivization.isPseudoArc_iff`
* `Projectivization.stdDesarguesianSpread`, `Projectivization.stdDesarguesianSpread_def`,
  `Projectivization.mem_stdDesarguesianSpread`
* `Projectivization.IsDesarguesianSpread`, `Projectivization.isDesarguesianSpread_def`,
  `Projectivization.isDesarguesianSpread_iff`
* `Projectivization.projSystemProjSet`, `Projectivization.projSystemProjSet_def`,
  `Projectivization.projSystemProjSet_apply`
* `Projectivization.projSystemProj`, `Projectivization.projSystemProj_def`,
  `Projectivization.projSystemProj_apply`
* `Projectivization.IsPseudoOval`, `Projectivization.isPseudoOval_def`,
  `Projectivization.isPseudoOval_iff`
* `Projectivization.isSpread_stdDesarguesianSpread`,
  `Projectivization.IsDesarguesianSpread.isSpread`
* `Projectivization.IsPseudoArc.proj`, `Projectivization.IsDesarguesianSpread.proj`
* `Projectivization.exists_isDesarguesianSpread_of_finrank_eq_one`
* `Projectivization.not_isPseudoArc_of_not_disjoint`,
  `Projectivization.exists_isPseudoOval_fin_three_zmod_two`,
  `Projectivization.exists_isPseudoArc_fin_four_zmod_two`,
  `Projectivization.exists_not_isPseudoArc_collinear_zmod_two`
-/

public section

namespace Projectivization

/-! ### 1. Definitions and Basic API -/

section PseudoArcDefs

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A *pseudo-arc* of `(h - 1)`-spaces in a `k * h`-dimensional `F`-vector space `V` is an
injective family `π : ι → Submodule F V` of `h`-dimensional subspaces such that every
`k`-element subset spans `V`. -/
def IsPseudoArc (h k : ℕ) (π : ι → Submodule F V) : Prop :=
  Module.finrank F V = k * h ∧ (∀ j, Module.finrank F (π j) = h) ∧
    Function.Injective π ∧ ∀ s : Finset ι, s.card = k → (⨆ j ∈ s, π j) = ⊤

/-- Definitional unfolding of `Projectivization.IsPseudoArc`. -/
theorem isPseudoArc_def (h k : ℕ) (π : ι → Submodule F V) :
    IsPseudoArc h k π =
      (Module.finrank F V = k * h ∧ (∀ j, Module.finrank F (π j) = h) ∧
        Function.Injective π ∧ ∀ s : Finset ι, s.card = k → (⨆ j ∈ s, π j) = ⊤) := by
  unfold IsPseudoArc
  rfl

/-- Explicit characterization of `Projectivization.IsPseudoArc`. -/
@[simp, grind =]
theorem isPseudoArc_iff {h k : ℕ} {π : ι → Submodule F V} :
    IsPseudoArc h k π ↔
      Module.finrank F V = k * h ∧ (∀ j, Module.finrank F (π j) = h) ∧
        Function.Injective π ∧ ∀ s : Finset ι, s.card = k → (⨆ j ∈ s, π j) = ⊤ := by
  rw [isPseudoArc_def]

/-- Projection of a subspace family `π : ι → Submodule F V` from a subset `A : Set ι` of indices,
taking images in `V ⧸ (⨆ i ∈ A, π i)`. -/
@[expose]
def projSystemProjSet (π : ι → Submodule F V) (A : Set ι) :
    {j : ι // j ∉ A} → Submodule F (V ⧸ (⨆ i ∈ A, π i)) :=
  fun j ↦ (π j.val).map (⨆ i ∈ A, π i).mkQ

/-- Definitional unfolding of `Projectivization.projSystemProjSet`. -/
theorem projSystemProjSet_def (π : ι → Submodule F V) (A : Set ι) :
    projSystemProjSet π A = fun j : {j : ι // j ∉ A} ↦ (π j.val).map (⨆ i ∈ A, π i).mkQ := rfl

/-- Evaluation of `Projectivization.projSystemProjSet` at an index `j`. -/
@[simp, grind =]
theorem projSystemProjSet_apply (π : ι → Submodule F V) (A : Set ι) (j : {j : ι // j ∉ A}) :
    projSystemProjSet π A j = (π j.val).map (⨆ i ∈ A, π i).mkQ := rfl

/-- Projection of a subspace family `π : ι → Submodule F V` from `π i`, taking images in
`V ⧸ π i`. -/
@[expose]
def projSystemProj (π : ι → Submodule F V) (i : ι) :
    {j : ι // j ≠ i} → Submodule F (V ⧸ π i) :=
  fun j ↦ (π j.val).map (π i).mkQ

/-- Definitional unfolding of `Projectivization.projSystemProj`. -/
theorem projSystemProj_def (π : ι → Submodule F V) (i : ι) :
    projSystemProj π i = fun j : {j : ι // j ≠ i} ↦ (π j.val).map (π i).mkQ := rfl

/-- Evaluation of `Projectivization.projSystemProj` at an index `j`. -/
@[simp, grind =]
theorem projSystemProj_apply (π : ι → Submodule F V) (i : ι) (j : {j : ι // j ≠ i}) :
    projSystemProj π i j = (π j.val).map (π i).mkQ := rfl

/-- A *pseudo-oval* of `(h - 1)`-spaces in a `3 * h`-dimensional space over a finite field `F` is
a pseudo-arc of parameter `3` and cardinality `Nat.card F ^ h + 1`. -/
def IsPseudoOval [Finite F] [Fintype ι] (h : ℕ) (π : ι → Submodule F V) : Prop :=
  IsPseudoArc h 3 π ∧ Fintype.card ι = @Fintype.card F (Fintype.ofFinite F) ^ h + 1

/-- Definitional unfolding of `Projectivization.IsPseudoOval`. -/
theorem isPseudoOval_def [Finite F] [Fintype ι] (h : ℕ) (π : ι → Submodule F V) :
    IsPseudoOval h π = (IsPseudoArc h 3 π ∧ Fintype.card ι = Nat.card F ^ h + 1) := by
  unfold IsPseudoOval
  rw [@Nat.card_eq_fintype_card F (Fintype.ofFinite F)]

/-- Explicit characterization of `Projectivization.IsPseudoOval`. -/
@[simp, grind =]
theorem isPseudoOval_iff [Finite F] [Fintype ι] {h : ℕ} {π : ι → Submodule F V} :
    IsPseudoOval h π ↔ IsPseudoArc h 3 π ∧ Fintype.card ι = Nat.card F ^ h + 1 := by
  rw [isPseudoOval_def]

end PseudoArcDefs

section DesarguesianSpreadDefs

/-- The standard Desarguesian spread in `Fin k → E` viewed over `F`: the set of
`1`-dimensional `E`-subspaces `E ∙ v` (`v ≠ 0`) restricted to `F`-submodules. -/
def stdDesarguesianSpread (F E : Type*) [Field F] [Field E] [Algebra F E] (k : ℕ) :
    Set (Submodule F (Fin k → E)) :=
  {U | ∃ v : Fin k → E, v ≠ 0 ∧ U = (Submodule.span E {v}).restrictScalars F}

/-- Definitional unfolding of `Projectivization.stdDesarguesianSpread`. -/
theorem stdDesarguesianSpread_def (F E : Type*) [Field F] [Field E] [Algebra F E] (k : ℕ) :
    stdDesarguesianSpread F E k =
      {U | ∃ v : Fin k → E, v ≠ 0 ∧ U = (Submodule.span E {v}).restrictScalars F} := by
  unfold stdDesarguesianSpread
  rfl

/-- Membership in `Projectivization.stdDesarguesianSpread`. -/
@[simp, grind =]
theorem mem_stdDesarguesianSpread {F E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}
    {U : Submodule F (Fin k → E)} :
    U ∈ stdDesarguesianSpread F E k ↔
      ∃ v : Fin k → E, v ≠ 0 ∧ U = (Submodule.span E {v}).restrictScalars F := by
  rw [stdDesarguesianSpread_def]
  rfl

/-- A set `S : Set (Submodule F V)` is a *Desarguesian spread* (modeled on `Fin k → E`) if it is
the image of `stdDesarguesianSpread F E k` under an `F`-linear isomorphism
`(Fin k → E) ≃ₗ[F] V`. -/
def IsDesarguesianSpread {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (E : Type*) [Field E] [Algebra F E] (k : ℕ) (S : Set (Submodule F V)) : Prop :=
  ∃ e : (Fin k → E) ≃ₗ[F] V, S = (Submodule.map e.toLinearMap) '' stdDesarguesianSpread F E k

/-- Definitional unfolding of `Projectivization.IsDesarguesianSpread`. -/
theorem isDesarguesianSpread_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (E : Type*) [Field E] [Algebra F E] (k : ℕ) (S : Set (Submodule F V)) :
    IsDesarguesianSpread E k S =
      (∃ e : (Fin k → E) ≃ₗ[F] V,
        S = (Submodule.map e.toLinearMap) '' stdDesarguesianSpread F E k) := by
  unfold IsDesarguesianSpread
  rfl

/-- Explicit characterization of `Projectivization.IsDesarguesianSpread`. -/
@[simp, grind =]
theorem isDesarguesianSpread_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (E : Type*) [Field E] [Algebra F E] {k : ℕ} {S : Set (Submodule F V)} :
    IsDesarguesianSpread E k S ↔
      ∃ e : (Fin k → E) ≃ₗ[F] V,
        S = (Submodule.map e.toLinearMap) '' stdDesarguesianSpread F E k := by
  rw [isDesarguesianSpread_def]

end DesarguesianSpreadDefs

/-! ### 2. Desarguesian Spreads Are Spreads and Degree-One Base Case -/

section DesarguesianSpreadTheorems

/-- The standard Desarguesian spread is a spread of `Module.finrank F E`-dimensional subspaces. -/
theorem isSpread_stdDesarguesianSpread (F E : Type*) [Field F] [Field E] [Algebra F E] (k : ℕ) :
    IsSpread (Module.finrank F E) (stdDesarguesianSpread F E k) := by
  rw [isSpread_iff, isPartialSpread_iff]
  refine ⟨⟨?_, ?_⟩, fun v hv ↦ ⟨(Submodule.span E {v}).restrictScalars F,
    mem_stdDesarguesianSpread.mpr ⟨v, hv, rfl⟩, Submodule.subset_span rfl⟩⟩
  · intro U hU
    obtain ⟨v, hv, rfl⟩ := mem_stdDesarguesianSpread.mp hU
    let f : E →ₗ[F] (Submodule.span E {v}).restrictScalars F :=
      { toFun := fun α ↦ ⟨α • v, Submodule.smul_mem _ α (Submodule.subset_span rfl)⟩
        map_add' := fun α β ↦ Subtype.ext (add_smul α β v)
        map_smul' := fun c α ↦ Subtype.ext (smul_assoc c α v) }
    exact (LinearEquiv.ofBijective f
      ⟨fun α β h ↦ sub_eq_zero.mp ((smul_eq_zero.mp (by
        rw [sub_smul, sub_eq_zero]; exact congr_arg Subtype.val h)).resolve_right hv),
       fun ⟨_, hw⟩ ↦ by
         obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hw
         exact ⟨α, rfl⟩⟩).finrank_eq.symm
  · intro U₁ hU₁ U₂ hU₂ hne
    obtain ⟨v₁, _, rfl⟩ := mem_stdDesarguesianSpread.mp hU₁
    obtain ⟨v₂, _, rfl⟩ := mem_stdDesarguesianSpread.mp hU₂
    rw [Submodule.disjoint_def]
    intro w hw₁ hw₂
    by_contra hw0
    obtain ⟨α₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    obtain ⟨α₂, hα₂⟩ := Submodule.mem_span_singleton.mp hw₂
    have hα₁0 : α₁ ≠ 0 := fun h ↦ hw0 (by simp [h])
    have hα₂0 : α₂ ≠ 0 := fun h ↦ hw0 (by rw [← hα₂, h, zero_smul])
    apply hne
    congr 1
    exact le_antisymm
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by
        rw [show v₁ = (α₁⁻¹ * α₂) • v₂ by rw [mul_smul, hα₂, inv_smul_smul₀ hα₁0]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by
        rw [show v₂ = (α₂⁻¹ * α₁) • v₁ by rw [mul_smul, ← hα₂, inv_smul_smul₀ hα₂0]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))))

/-- Every Desarguesian spread is a spread of `Module.finrank F E`-dimensional subspaces. -/
theorem IsDesarguesianSpread.isSpread {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {E : Type*} [Field E] [Algebra F E] {k : ℕ} {S : Set (Submodule F V)}
    (hS : IsDesarguesianSpread E k S) :
    IsSpread (Module.finrank F E) S := by
  obtain ⟨e, rfl⟩ := (isDesarguesianSpread_iff E).mp hS
  exact (isSpread_stdDesarguesianSpread F E k).map e

/-- If `[E : F] = 1`, every family of `1`-dimensional subspaces of a `k`-dimensional `F`-vector
space `V` is contained in a Desarguesian spread modeled on `Fin k → E`. -/
theorem exists_isDesarguesianSpread_of_finrank_eq_one {F E : Type*} [Field F] [Field E]
    [Algebra F E] (hE : Module.finrank F E = 1) {V ι : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {k : ℕ} {π : ι → Submodule F V}
    (hV : Module.finrank F V = k) (hdim : ∀ j, Module.finrank F (π j) = 1) :
    ∃ S : Set (Submodule F V), IsDesarguesianSpread E k S ∧ Set.range π ⊆ S := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank F E)
  have hEk : Module.finrank F (Fin k → E) = k := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      hE, smul_eq_mul, mul_one]
  let e : (Fin k → E) ≃ₗ[F] V := LinearEquiv.ofFinrankEq _ _ (hEk.trans hV.symm)
  have halg_surj : Function.Surjective (algebraMap F E) := by
    have htop : Submodule.span F ({(1 : E)} : Set E) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton one_ne_zero, hE])
    intro α
    have hmem : α ∈ Submodule.span F ({(1 : E)} : Set E) := by rw [htop]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, by simpa [Algebra.smul_def] using hc⟩
  refine ⟨(Submodule.map e.toLinearMap) '' stdDesarguesianSpread F E k,
    (isDesarguesianSpread_iff E).mpr ⟨e, rfl⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  have hne_bot : π j ≠ ⊥ := fun h ↦ by
    have := hdim j
    rw [h, finrank_bot] at this
    omega
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hspan_v : Submodule.span F {v} = π j :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
      (by rw [finrank_span_singleton hv0, hdim j])
  let w : Fin k → E := e.symm v
  have hw0 : w ≠ 0 := fun hw ↦ hv0 (by
    have := congr_arg e hw
    simpa [w] using this)
  refine ⟨(Submodule.span E {w}).restrictScalars F,
    mem_stdDesarguesianSpread.mpr ⟨w, hw0, rfl⟩, ?_⟩
  have hrestr : (Submodule.span E {w}).restrictScalars F = Submodule.span F {w} := by
    ext x
    simp only [Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨α, rfl⟩
      obtain ⟨c, rfl⟩ := halg_surj α
      exact ⟨c, by rw [algebraMap_smul]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨algebraMap F E c, by rw [algebraMap_smul]⟩
  rw [hrestr, Submodule.map_span, Set.image_singleton]
  simpa [w] using hspan_v

end DesarguesianSpreadTheorems

/-! ### 3. Projections of Pseudo-Arcs and Desarguesian Spreads -/

section Projections

private theorem finrank_iSup_le_sum {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (s : Finset ι) (f : ι → Submodule F V) :
    Module.finrank F (⨆ i ∈ s, f i : Submodule F V) ≤ ∑ i ∈ s, Module.finrank F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (f a) (⨆ i ∈ s, f i)
    omega

private theorem isPseudoArc_disjoint {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype ι] {h k : ℕ} {π : ι → Submodule F V}
    (hπ : IsPseudoArc h k π) (hk : 2 ≤ k) (hkn : k ≤ Fintype.card ι) {i j : ι} (hij : i ≠ j) :
    Disjoint (π i) (π j) := by
  classical
  obtain ⟨hV, hdim, _, hspan⟩ := isPseudoArc_iff.mp hπ
  obtain ⟨s, hs_sub, hsc⟩ := Finset.exists_superset_card_eq
    (s := ({i, j} : Finset ι)) (by rw [Finset.card_pair hij]; exact hk) hkn
  have hi : i ∈ s := hs_sub (by simp)
  have hj : j ∈ s := hs_sub (by simp)
  set t := (s.erase i).erase j
  have hsup : (⨆ l ∈ s, π l) = (π i ⊔ π j) ⊔ (⨆ l ∈ t, π l) :=
    le_antisymm (iSup₂_le fun l hl ↦ by
      by_cases hli : l = i
      · subst hli; exact le_sup_of_le_left le_sup_left
      · by_cases hlj : l = j
        · subst hlj; exact le_sup_of_le_left le_sup_right
        · exact le_sup_of_le_right (le_biSup π (Finset.mem_erase.mpr
            ⟨hlj, Finset.mem_erase.mpr ⟨hli, hl⟩⟩)))
      (sup_le (sup_le (le_biSup π hi) (le_biSup π hj))
        (iSup₂_le fun l hl ↦ le_biSup π (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))))
  have ht_card : t.card = k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
      Finset.card_erase_of_mem hi, hsc]
    omega
  have ht_le : Module.finrank F (⨆ l ∈ t, π l : Submodule F V) ≤ (k - 2) * h :=
    (finrank_iSup_le_sum t π).trans (by simp [hdim, ht_card])
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (π i ⊔ π j) (⨆ l ∈ t, π l)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (π i) (π j)
  rw [← hsup, hspan s hsc, finrank_top, hV] at h1
  rw [hdim i, hdim j] at h2
  have hinf0 : Module.finrank F ↥(π i ⊓ π j) = 0 := by
    have : 2 * h + (k - 2) * h = k * h := by rw [← Nat.add_mul]; congr 1; omega
    omega
  exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hinf0)

/-- Projection of a pseudo-arc of parameter `k ≥ 3` from one of its elements is a pseudo-arc of
parameter `k - 1`. -/
theorem IsPseudoArc.proj {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype ι] {h k : ℕ} {π : ι → Submodule F V}
    (hπ : IsPseudoArc h k π) (hk : 3 ≤ k) (hkn : k ≤ Fintype.card ι) (i : ι) :
    IsPseudoArc h (k - 1) (projSystemProj π i) := by
  classical
  obtain ⟨hV, hdim, hinj, hspan⟩ := isPseudoArc_iff.mp hπ
  have hh_pos : 0 < h := by_contra fun hh0 ↦ by
    have hV0 : Module.finrank F V = 0 := by rw [hV, show h = 0 by omega, mul_zero]
    have : Subsingleton V := (Module.finrank_zero_iff (R := F) (M := V)).mp hV0
    have := Fintype.card_le_one_iff_subsingleton.mpr hinj.subsingleton
    omega
  rw [isPseudoArc_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hq := Submodule.finrank_quotient_add_finrank (π i)
    rw [hdim i, hV] at hq
    have : (k - 1) * h + h = k * h := by
      conv_rhs => rw [show k = k - 1 + 1 by omega, Nat.add_mul, one_mul]
    omega
  · intro j
    have hker : LinearMap.ker ((π i).mkQ.comp (π j.val).subtype) = ⊥ :=
      LinearMap.ker_eq_bot'.mpr fun ⟨v, hv⟩ hv0 ↦ Subtype.ext
        (Submodule.disjoint_def.mp (isPseudoArc_disjoint hπ (by omega) hkn j.property.symm) v
          ((Submodule.Quotient.mk_eq_zero (π i)).mp hv0) hv)
    have hrange : LinearMap.range ((π i).mkQ.comp (π j.val).subtype) = (π j.val).map (π i).mkQ := by
      ext q; simp [Submodule.mem_map]
    rw [projSystemProj_apply, ← hrange,
      LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker), hdim j.val]
  · intro j₁ j₂ hj
    by_contra hne
    have hval_ne : j₁.val ≠ j₂.val := fun h ↦ hne (Subtype.ext h)
    have htri : ({i, j₁.val, j₂.val} : Finset ι).card ≤ k :=
      ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (Finset.card_pair hval_ne).le)).trans hk
    obtain ⟨s, hs_sub, hsc⟩ := Finset.exists_superset_card_eq htri hkn
    have hi : i ∈ s := hs_sub (by simp)
    have hj₁ : j₁.val ∈ s := hs_sub (by simp)
    have hj₂ : j₂.val ∈ s := hs_sub (by simp)
    have hle_sup : π j₂.val ≤ π i ⊔ π j₁.val := fun v hv ↦ by
      have hmem : (π i).mkQ v ∈ (π j₁.val).map (π i).mkQ := by
        rw [← projSystemProj_apply π i j₁, hj, projSystemProj_apply]
        exact Submodule.mem_map_of_mem hv
      obtain ⟨w, hw, hvw⟩ := Submodule.mem_map.mp hmem
      have hsub : v - w ∈ π i :=
        (Submodule.Quotient.mk_eq_zero (π i)).mp (by
          change (π i).mkQ (v - w) = 0
          rw [map_sub, hvw, sub_self])
      rw [show v = (v - w) + w by abel]
      exact Submodule.add_mem_sup hsub hw
    have hsup_eq : (⨆ l ∈ s, π l) = (⨆ l ∈ s.erase j₂.val, π l) :=
      le_antisymm (iSup₂_le fun l hl ↦ by
        by_cases hlj : l = j₂.val
        · rw [hlj]
          exact hle_sup.trans (sup_le (le_biSup π (Finset.mem_erase.mpr ⟨j₂.property.symm, hi⟩))
            (le_biSup π (Finset.mem_erase.mpr ⟨hval_ne, hj₁⟩)))
        · exact le_biSup π (Finset.mem_erase.mpr ⟨hlj, hl⟩))
        (iSup₂_le fun l hl ↦ le_biSup π (Finset.mem_of_mem_erase hl))
    have h1 : k * h = Module.finrank F (⨆ l ∈ s.erase j₂.val, π l : Submodule F V) := by
      rw [← hsup_eq, hspan s hsc, finrank_top, hV]
    have h2 : Module.finrank F (⨆ l ∈ s.erase j₂.val, π l : Submodule F V) ≤ (k - 1) * h :=
      (finrank_iSup_le_sum (s.erase j₂.val) π).trans
        (by simp [hdim, Finset.card_erase_of_mem hj₂, hsc])
    have : (k - 1) * h < k * h := Nat.mul_lt_mul_of_pos_right (by omega) hh_pos
    omega
  · intro t ht
    let s : Finset ι := insert i (t.map (Function.Embedding.subtype _))
    have hsc : s.card = k := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, ht]
      omega
    rw [eq_top_iff]
    intro q _
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (π i) q
    have hv : v ∈ ⨆ l ∈ s, π l := by rw [hspan s hsc]; trivial
    have hsup : (⨆ l ∈ s, π l) = π i ⊔ (⨆ j ∈ t, π j.val) := by
      simp only [s, Finset.iSup_insert]
      congr 1
      exact le_antisymm
        (iSup₂_le fun _ hl ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hl
          exact le_biSup (fun j : {j : ι // j ≠ i} ↦ π j.val) hj)
        (iSup₂_le fun j hj ↦ le_biSup π (Finset.mem_map.mpr ⟨j, hj, rfl⟩))
    rw [hsup] at hv
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
    rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero (π i)).mpr hv₁, zero_add]
    have hmap : ((⨆ j ∈ t, π j.val).map (π i).mkQ) = ⨆ j ∈ t, projSystemProj π i j := by
      simp only [Submodule.map_iSup, projSystemProj_apply]
    rw [← hmap]
    exact Submodule.mem_map_of_mem hv₂

/-- Projection of a Desarguesian spread from one of its elements is a Desarguesian spread of
parameter `k - 1`. -/
theorem IsDesarguesianSpread.proj {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {E : Type*} [Field E] [Algebra F E] {k : ℕ} {S : Set (Submodule F V)}
    (hS : IsDesarguesianSpread E k S) {U : Submodule F V} (hU : U ∈ S) :
    IsDesarguesianSpread E (k - 1) ((Submodule.map U.mkQ) '' (S \ {U})) := by
  rw [isDesarguesianSpread_iff E] at hS ⊢
  obtain ⟨e, rfl⟩ := hS
  obtain ⟨W₀, hW₀, hW₀e⟩ := hU
  obtain ⟨v₀, hv₀, rfl⟩ := mem_stdDesarguesianSpread.mp hW₀
  set L₀ : Submodule E (Fin k → E) := Submodule.span E {v₀}
  have hQ_dim : Module.finrank E ((Fin k → E) ⧸ L₀) = k - 1 := by
    have hq := Submodule.finrank_quotient_add_finrank L₀
    rw [finrank_span_singleton hv₀, Module.finrank_fin_fun] at hq
    omega
  let qE : (Fin (k - 1) → E) ≃ₗ[E] ((Fin k → E) ⧸ L₀) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hQ_dim])
  let qF0 : ((Fin k → E) ⧸ L₀.restrictScalars F) →ₗ[F] (V ⧸ U) :=
    (L₀.restrictScalars F).liftQ (U.mkQ.comp e.toLinearMap) fun x hx ↦
      LinearMap.mem_ker.mpr <| (Submodule.Quotient.mk_eq_zero U).mpr <|
        hW₀e ▸ Submodule.mem_map_of_mem hx
  let qRestr : ((Fin k → E) ⧸ L₀) →ₗ[F] ((Fin k → E) ⧸ L₀.restrictScalars F) :=
    { toFun := Quotient.lift (fun x ↦ (L₀.restrictScalars F).mkQ x) fun _ _ hxy ↦
        Quotient.sound hxy
      map_add' := fun q₁ q₂ ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L₀ q₁
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective L₀ q₂
        rfl
      map_smul' := fun _ q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L₀ q
        rfl }
  let eQ : ((Fin k → E) ⧸ L₀) ≃ₗ[F] (V ⧸ U) :=
    LinearEquiv.ofBijective (qF0.comp qRestr)
      ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L₀ q
        have hmem : e x ∈ U := (Submodule.Quotient.mk_eq_zero U).mp hq
        obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hW₀e.symm ▸ hmem)
        exact (Submodule.Quotient.mk_eq_zero L₀).mpr (e.injective hyx.symm ▸ hy),
       fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U q
        exact ⟨L₀.mkQ (e.symm v), by
          change U.mkQ (e (e.symm v)) = U.mkQ v
          rw [e.apply_symm_apply]⟩⟩
  let e' : (Fin (k - 1) → E) ≃ₗ[F] (V ⧸ U) := (qE.restrictScalars F).trans eQ
  have hspan_eq : ∀ (v : Fin k → E) (w : Fin (k - 1) → E), qE w = L₀.mkQ v →
      (((Submodule.span E {v}).restrictScalars F).map e.toLinearMap).map U.mkQ =
        ((Submodule.span E {w}).restrictScalars F).map e'.toLinearMap := fun v w hvw ↦ by
    ext q
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
    have hact : ∀ α : E, U.mkQ (e (α • v)) = e' (α • w) := fun α ↦ by
      have h1 : L₀.mkQ (α • v) = qE (α • w) := by rw [map_smul, map_smul, hvw]
      exact congr_arg eQ h1
    constructor
    · rintro ⟨_, ⟨_, ⟨α, rfl⟩, rfl⟩, rfl⟩
      exact ⟨α • w, ⟨α, rfl⟩, (hact α).symm⟩
    · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
      exact ⟨e (α • v), ⟨α • v, ⟨α, rfl⟩, rfl⟩, hact α⟩
  refine ⟨e', ?_⟩
  ext T
  simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, mem_stdDesarguesianSpread]
  constructor
  · rintro ⟨_, ⟨⟨_, ⟨v, hv, rfl⟩, rfl⟩, hneU⟩, rfl⟩
    have hvL₀ : v ∉ L₀ := fun hvL₀ ↦ by
      have hspan : Submodule.span E {v} = L₀ := by
        obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hvL₀
        have hα0 : α ≠ 0 := fun h ↦ hv (by simp [h])
        exact le_antisymm
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
            (Submodule.smul_mem _ α (Submodule.subset_span rfl))))
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
            (Submodule.mem_span_singleton.mpr ⟨α⁻¹, inv_smul_smul₀ hα0 v₀⟩)))
      exact hneU (by rw [hspan, hW₀e])
    let w : Fin (k - 1) → E := qE.symm (L₀.mkQ v)
    have hw0 : w ≠ 0 := fun hw0 ↦ hvL₀ <| (Submodule.Quotient.mk_eq_zero L₀).mp <| by
      simpa [w] using congr_arg qE hw0
    exact ⟨(Submodule.span E {w}).restrictScalars F, ⟨w, hw0, rfl⟩,
      (hspan_eq v w (qE.apply_symm_apply _)).symm⟩
  · rintro ⟨_, ⟨w, hw0, rfl⟩, rfl⟩
    obtain ⟨v, hvq⟩ := Submodule.Quotient.mk_surjective L₀ (qE w)
    have hvL₀ : v ∉ L₀ := fun h ↦ hw0 <| qE.injective <| by
      rw [← hvq, map_zero, (Submodule.Quotient.mk_eq_zero L₀).mpr h]
    have hneU : ((Submodule.span E {v}).restrictScalars F).map e.toLinearMap ≠ U := fun heq ↦ by
      have hsub := Submodule.map_injective_of_injective e.injective (heq.trans hW₀e.symm)
      exact hvL₀ (show v ∈ L₀.restrictScalars F from hsub ▸ Submodule.subset_span rfl)
    exact ⟨((Submodule.span E {v}).restrictScalars F).map e.toLinearMap,
      ⟨⟨(Submodule.span E {v}).restrictScalars F, ⟨v, fun h ↦ hvL₀ (h ▸ L₀.zero_mem), rfl⟩, rfl⟩,
        hneU⟩, hspan_eq v w hvq.symm⟩

end Projections

/-! ### 4. Sharpness and Concrete Witnesses -/

section SharpnessAndWitnesses

/-- Two distinct non-disjoint members prevent a family of subspaces from forming a pseudo-arc of
parameter `k ≥ 2` (when `k ≤ Fintype.card ι`). -/
theorem not_isPseudoArc_of_not_disjoint {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype ι] {h k : ℕ} {π : ι → Submodule F V}
    (hk : 2 ≤ k) (hkn : k ≤ Fintype.card ι) {i j : ι} (hij : i ≠ j)
    (hnd : ¬ Disjoint (π i) (π j)) :
    ¬ IsPseudoArc h k π :=
  fun hπ ↦ hnd (isPseudoArc_disjoint hπ hk hkn hij)

private def zmod2Line (v : Fin 3 → ZMod 2) : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
  Submodule.span (ZMod 2) {v}

private theorem mem_zmod2Line_iff (v w : Fin 3 → ZMod 2) :
    w ∈ zmod2Line v ↔ w = 0 ∨ w = v := by
  simp only [zmod2Line, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr (one_smul _ _)
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

private theorem zmod2Line_eq_iff {u v : Fin 3 → ZMod 2} (hu : u ≠ 0) (hv : v ≠ 0) :
    zmod2Line u = zmod2Line v ↔ u = v := by
  constructor
  · intro h
    have hu' : u ∈ zmod2Line v := h ▸ Submodule.subset_span rfl
    exact ((mem_zmod2Line_iff v u).mp hu').resolve_left hu
  · rintro rfl; rfl

/-- Concrete positive witness: the three standard coordinate lines in `(ZMod 2)^3` form a
pseudo-oval (hence a pseudo-arc of parameters `h = 1`, `k = 3`). -/
theorem exists_isPseudoOval_fin_three_zmod_two :
    ∃ π : Fin 3 → Submodule (ZMod 2) (Fin 3 → ZMod 2), IsPseudoOval 1 π := by
  let v : Fin 3 → Fin 3 → ZMod 2 := fun i ↦ Pi.single i 1
  refine ⟨fun i ↦ zmod2Line (v i), isPseudoOval_iff.mpr ⟨isPseudoArc_iff.mpr ?_, ?_⟩⟩
  · have hv0 : ∀ i : Fin 3, v i ≠ 0 := fun i h ↦ by
      have := congr_fun h i
      simp [v] at this
    refine ⟨by simp,
      fun i ↦ finrank_span_singleton (hv0 i), ?_, ?_⟩
    · intro i j hij
      have heq : v i = v j := (zmod2Line_eq_iff (hv0 i) (hv0 j)).mp hij
      by_contra hne
      have := congr_fun heq i
      simp [v, Pi.single_eq_of_ne hne] at this
    · intro s hs
      have hsu : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs)
      subst hsu
      rw [eq_top_iff]
      intro x _
      have hx : x = x 0 • v 0 + x 1 • v 1 + x 2 • v 2 := by
        ext r; fin_cases r <;> simp [v]
      rw [hx]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (Finset.mem_univ 0)
          (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      · exact Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (Finset.mem_univ 1)
          (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      · exact Submodule.mem_iSup_of_mem 2 (Submodule.mem_iSup_of_mem (Finset.mem_univ 2)
          (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  · rw [Fintype.card_fin, Nat.card_eq_fintype_card, ZMod.card]
    rfl

/-- Concrete positive witness with `k < Fintype.card ι`: the four lines spanned by the standard
basis vectors and `(1, 1, 1)` in `(ZMod 2)^3` form a `4`-point pseudo-arc (hyperoval). -/
theorem exists_isPseudoArc_fin_four_zmod_two :
    ∃ π : Fin 4 → Submodule (ZMod 2) (Fin 3 → ZMod 2), IsPseudoArc 1 3 π := by
  let v : Fin 4 → Fin 3 → ZMod 2 := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]]
  have hv0 : ∀ i : Fin 4, v i ≠ 0 := fun i ↦ by fin_cases i <;> decide
  refine ⟨fun i ↦ zmod2Line (v i), isPseudoArc_iff.mpr ⟨by simp,
    fun i ↦ finrank_span_singleton (hv0 i), ?_, ?_⟩⟩
  · intro i j hij
    have heq : v i = v j := (zmod2Line_eq_iff (hv0 i) (hv0 j)).mp hij
    fin_cases i <;> fin_cases j <;> simp_all [v]
  · intro s hs
    have hcomp : sᶜ.card = 1 := by
      have := Finset.card_add_card_compl s
      rw [hs, Fintype.card_fin] at this
      omega
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcomp
    have hmem : ∀ i : Fin 4, i ≠ m → i ∈ s := fun i hi ↦ by
      by_contra hns
      have : i ∈ sᶜ := Finset.mem_compl.mpr hns
      rw [hm, Finset.mem_singleton] at this
      exact hi this
    rw [eq_top_iff]
    intro x _
    have hadd : ∀ i : Fin 4, i ≠ m → ∀ c : ZMod 2, c • v i ∈ ⨆ j ∈ s, zmod2Line (v j) :=
      fun i hi c ↦ Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (hmem i hi)
        (Submodule.smul_mem _ c (Submodule.subset_span rfl)))
    fin_cases m
    · have hx : x = (x 1 - x 0) • v 1 + (x 2 - x 0) • v 2 + x 0 • v 3 := by
        ext r; fin_cases r <;> simp [v]
      rw [hx]
      exact Submodule.add_mem _ (Submodule.add_mem _ (hadd 1 (by decide) _) (hadd 2 (by decide) _))
        (hadd 3 (by decide) _)
    · have hx : x = (x 0 - x 1) • v 0 + (x 2 - x 1) • v 2 + x 1 • v 3 := by
        ext r; fin_cases r <;> simp [v]
      rw [hx]
      exact Submodule.add_mem _ (Submodule.add_mem _ (hadd 0 (by decide) _) (hadd 2 (by decide) _))
        (hadd 3 (by decide) _)
    · have hx : x = (x 0 - x 2) • v 0 + (x 1 - x 2) • v 1 + x 2 • v 3 := by
        ext r; fin_cases r <;> simp [v]
      rw [hx]
      exact Submodule.add_mem _ (Submodule.add_mem _ (hadd 0 (by decide) _) (hadd 1 (by decide) _))
        (hadd 3 (by decide) _)
    · have hx : x = x 0 • v 0 + x 1 • v 1 + x 2 • v 2 := by
        ext r; fin_cases r <;> simp [v]
      rw [hx]
      exact Submodule.add_mem _ (Submodule.add_mem _ (hadd 0 (by decide) _) (hadd 1 (by decide) _))
        (hadd 2 (by decide) _)

/-- Concrete negative sharpness witness: three pairwise disjoint `1`-dimensional subspaces lying
in a common plane of `(ZMod 2)^3` fail to be a pseudo-arc of parameters `h = 1`, `k = 3`. -/
theorem exists_not_isPseudoArc_collinear_zmod_two :
    ∃ π : Fin 3 → Submodule (ZMod 2) (Fin 3 → ZMod 2),
      (∀ j, Module.finrank (ZMod 2) (π j) = 1) ∧ Function.Injective π ∧
        Pairwise (fun i j ↦ Disjoint (π i) (π j)) ∧ ¬ IsPseudoArc 1 3 π := by
  let v : Fin 3 → Fin 3 → ZMod 2 := ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]]
  have hv0 : ∀ i : Fin 3, v i ≠ 0 := fun i ↦ by fin_cases i <;> decide
  have hinj : Function.Injective (fun i ↦ zmod2Line (v i)) := fun i j hij ↦ by
    have heq : v i = v j := (zmod2Line_eq_iff (hv0 i) (hv0 j)).mp hij
    fin_cases i <;> fin_cases j <;> simp_all [v]
  refine ⟨fun i ↦ zmod2Line (v i), fun i ↦ finrank_span_singleton (hv0 i), hinj, ?_, ?_⟩
  · intro i j hij
    rw [Submodule.disjoint_def]
    intro w hwi hwj
    rcases (mem_zmod2Line_iff (v i) w).mp hwi with rfl | rfl
    · rfl
    · rcases (mem_zmod2Line_iff (v j) (v i)).mp hwj with h0 | heq
      · exact False.elim (hv0 i h0)
      · exact False.elim (hij (hinj ((zmod2Line_eq_iff (hv0 i) (hv0 j)).mpr heq)))
  · intro hπ
    have htop := (isPseudoArc_iff.mp hπ).2.2.2 Finset.univ (by simp)
    let H : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
      { carrier := {x | x 2 = 0}
        add_mem' := fun {a b} ha hb ↦ by change a 2 + b 2 = 0; rw [ha, hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun c {a} ha ↦ by change c * a 2 = 0; rw [ha, mul_zero] }
    have hle : (⨆ j ∈ (Finset.univ : Finset (Fin 3)), zmod2Line (v j)) ≤ H :=
      iSup₂_le fun j _ ↦ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by
        fin_cases j <;> rfl))
    rw [htop] at hle
    have hmem : (![0, 0, 1] : Fin 3 → ZMod 2) ∈ H := hle trivial
    exact one_ne_zero hmem

end SharpnessAndWitnesses

end Projectivization

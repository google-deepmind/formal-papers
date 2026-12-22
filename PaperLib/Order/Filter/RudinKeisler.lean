module

public import Mathlib.Order.Filter.Ultrafilter.Basic

import Mathlib.Data.Nat.Nth
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Rudin–Keisler Preorder, Katětov Antisymmetry, and Injectivity Modulo Filters

This module develops injectivity modulo a filter (`Filter.IsInjMod`) together with the
Rudin–Keisler preorder, equivalence, and strict order on ultrafilters, Katětov's functional-graph
$3$-coloring and fixed-point theorem, and the Katětov–Rudin–Keisler antisymmetry theorem.

## Main declarations

- `Filter.IsInjMod`: maps injective on a member of a filter (`∃ X ∈ F, Set.InjOn π X`).
- `Ultrafilter.RudinKeislerLe`, `Ultrafilter.RudinKeislerEquiv`, `Ultrafilter.RudinKeislerLt`: the
  Rudin–Keisler preorder, equivalence, and strict order on ultrafilters.
- `Ultrafilter.rudinKeislerEquiv_nat_iff_exists_equiv`: global permutation characterization of
  Rudin–Keisler equivalence on $\mathbb{N}$.
- `Ultrafilter.exists_three_disjoint_preimage_cover`,
  `Ultrafilter.fixedPoints_mem_iff_map_eq_self`: Katětov's functional-graph $3$-coloring partition
  and fixed-point theorem for ultrafilter pushforwards.
- `Ultrafilter.rudinKeislerLe_and_symm_iff_rudinKeislerEquiv`,
  `Ultrafilter.rudinKeislerEquiv_map_iff_isInjMod`,
  `Ultrafilter.rudinKeislerLt_map_iff_not_isInjMod`: Katětov–Rudin–Keisler antisymmetry and
  pushforward injectivity characterizations.

## Source correspondence

- `def:inj_mod_filter`: `Filter.IsInjMod`.
- `lem:inj_mod_filter_properties`: `Filter.IsInjMod.mono_filter`, `Filter.IsInjMod.congr`,
  `Filter.isInjMod_congr`, `Filter.isInjMod_of_injective`, `Filter.isInjMod_id`,
  `Filter.isInjMod_bot`, `Filter.IsInjMod.comp`, `Filter.IsInjMod.of_comp`,
  `Filter.isInjMod_cofinite_two_mul`, `Filter.not_isInjMod_cofinite_div_two`.
- `def:rudin_keisler_relations`: `Ultrafilter.RudinKeislerLe`,
  `Ultrafilter.RudinKeislerEquiv`, `Ultrafilter.rudinKeislerEquiv_iff_exists_equiv`,
  `Ultrafilter.RudinKeislerLt`.
- `thm:katetov_three_coloring_and_antisymmetry`: `Ultrafilter.rudinKeislerLe_refl`,
  `Ultrafilter.RudinKeislerLe.trans`, `Ultrafilter.rudinKeislerLe_map`,
  `Ultrafilter.RudinKeislerLe.le_cofinite`, `Ultrafilter.rudinKeislerLe_pure`,
  `Ultrafilter.not_rudinKeislerLe_pure_of_le_cofinite`,
  `Ultrafilter.rudinKeislerLe_pure_hyperfilter_nat`,
  `Ultrafilter.not_rudinKeislerLe_hyperfilter_pure_nat`,
  `Ultrafilter.rudinKeislerEquiv_iff_exists_isInjMod`, `Ultrafilter.rudinKeislerEquiv_refl`,
  `Ultrafilter.RudinKeislerEquiv.rudinKeislerLe`, `Ultrafilter.RudinKeislerEquiv.of_equiv`,
  `Ultrafilter.rudinKeislerEquiv_iff_exists_equiv`, `Ultrafilter.RudinKeislerEquiv.symm`,
  `Ultrafilter.RudinKeislerEquiv.rudinKeislerLe_symm`, `Ultrafilter.RudinKeislerEquiv.trans`,
  `Ultrafilter.rudinKeislerEquiv_pure_zero_one`,
  `Ultrafilter.not_rudinKeislerEquiv_hyperfilter_pure_nat`,
  `Ultrafilter.rudinKeislerEquiv_nat_iff_exists_equiv`,
  `Ultrafilter.exists_three_disjoint_preimage_cover`,
  `Ultrafilter.fixedPoints_mem_iff_map_eq_self`,
  `Ultrafilter.rudinKeislerLe_and_symm_iff_rudinKeislerEquiv`,
  `Ultrafilter.RudinKeislerEquiv.rudinKeislerLe_congr_left`,
  `Ultrafilter.RudinKeislerEquiv.rudinKeislerLe_congr_right`,
  `Ultrafilter.rudinKeislerEquiv_map_iff_isInjMod`,
  `Ultrafilter.rudinKeislerLt_iff_le_and_not_equiv`, `Ultrafilter.RudinKeislerLt.rudinKeislerLe`,
  `Ultrafilter.RudinKeislerLt.not_rudinKeislerLe`,
  `Ultrafilter.RudinKeislerLt.not_rudinKeislerEquiv`, `Ultrafilter.rudinKeislerLt_irrefl`,
  `Ultrafilter.RudinKeislerLt.asymm`, `Ultrafilter.RudinKeislerLt.trans_le`,
  `Ultrafilter.RudinKeislerLe.trans_lt`, `Ultrafilter.RudinKeislerLt.trans`,
  `Ultrafilter.RudinKeislerEquiv.rudinKeislerLt_congr_left`,
  `Ultrafilter.RudinKeislerEquiv.rudinKeislerLt_congr_right`,
  `Ultrafilter.rudinKeislerLt_map_iff_not_isInjMod`,
  `Ultrafilter.rudinKeislerLt_pure_hyperfilter_nat`,
  `Ultrafilter.not_rudinKeislerLt_pure_zero_one`.

## References

* David Victor Feldman, Alexander Wilce, *Maximal Filters in the Lattice of Partitions of an
  Infinite Set*, arXiv:2609.26201 (2026) (source licensed under CC BY 4.0).
-/

public section

section InjModFilter

namespace Filter

variable {α β γ : Type*}

/-- A map $\pi : \alpha \to \beta$ is *one-to-one modulo a filter* $F$ (or *injective modulo* $F$)
if there exists a member $X \in F$ on which $\pi$ is injective (`Set.InjOn π X`). -/
@[expose] def IsInjMod (F : Filter α) (π : α → β) : Prop :=
  ∃ X ∈ F, Set.InjOn π X

/-- Definitional unfolding of `Filter.IsInjMod`. -/
lemma isInjMod_def (F : Filter α) (π : α → β) :
    F.IsInjMod π = ∃ X ∈ F, Set.InjOn π X :=
  rfl

/-- Logical equivalence unfolding `Filter.IsInjMod`. -/
@[simp, grind =]
lemma isInjMod_iff {F : Filter α} {π : α → β} :
    F.IsInjMod π ↔ ∃ X ∈ F, Set.InjOn π X :=
  Iff.rfl

/-- Injectivity modulo a filter is preserved when passing to a finer filter $F \le G$. -/
lemma IsInjMod.mono_filter {F G : Filter α} {π : α → β}
    (hFG : F ≤ G) (h : G.IsInjMod π) :
    F.IsInjMod π := by
  rcases h with ⟨X, hXG, hinj⟩
  exact ⟨X, hFG hXG, hinj⟩

/-- Injectivity modulo $F$ is preserved under eventual equality $f =_F g$. -/
lemma IsInjMod.congr {F : Filter α} {f g : α → β}
    (hfg : f =ᶠ[F] g) (hf : F.IsInjMod f) :
    F.IsInjMod g := by
  rcases hf with ⟨X, hXF, hinj⟩
  refine ⟨X ∩ {x : α | f x = g x}, Filter.inter_mem hXF hfg, fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_⟩
  exact hinj hx₁.1 hx₂.1 (hx₁.2.trans (hEq.trans hx₂.2.symm))

/-- Eventual equality $f =_F g$ preserves injectivity modulo $F$ as an equivalence. -/
lemma isInjMod_congr {F : Filter α} {f g : α → β} (hfg : f =ᶠ[F] g) :
    F.IsInjMod f ↔ F.IsInjMod g :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- Every globally injective map $\pi : \alpha \to \beta$ is injective modulo any filter $F$. -/
lemma isInjMod_of_injective (F : Filter α) {π : α → β} (hπ : Function.Injective π) :
    F.IsInjMod π :=
  ⟨Set.univ, Filter.univ_mem, hπ.injOn⟩

/-- The identity map on $\alpha$ is injective modulo every filter $F$ on $\alpha$. -/
lemma isInjMod_id (F : Filter α) : F.IsInjMod (id : α → α) :=
  isInjMod_of_injective F Function.injective_id

/-- Every map $\pi : \alpha \to \beta$ is injective modulo the improper filter $\bot$. -/
lemma isInjMod_bot (π : α → β) : (⊥ : Filter α).IsInjMod π :=
  ⟨∅, Filter.mem_bot, Set.injOn_empty π⟩

/-- Composition closure of `Filter.IsInjMod`: if $f : \alpha \to \beta$ is injective modulo $F$ and
$g : \beta \to \gamma$ is injective modulo `Filter.map f F`, then $g \circ f$ is injective modulo
$F$. -/
theorem IsInjMod.comp {F : Filter α} {f : α → β} {g : β → γ}
    (hg : (Filter.map f F).IsInjMod g) (hf : F.IsInjMod f) :
    F.IsInjMod (g ∘ f) := by
  rcases hf with ⟨X, hXF, hinjf⟩
  rcases hg with ⟨Y, hYF, hinjg⟩
  refine ⟨X ∩ f ⁻¹' Y, Filter.inter_mem hXF (Filter.mem_map.mp hYF), fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_⟩
  exact hinjf hx₁.1 hx₂.1 (hinjg hx₁.2 hx₂.2 hEq)

/-- Left cancellation for `Filter.IsInjMod`: if $g \circ f$ is injective modulo $F$, then $f$ is
injective modulo $F$. -/
lemma IsInjMod.of_comp {F : Filter α} {f : α → β} {g : β → γ}
    (hgf : F.IsInjMod (g ∘ f)) :
    F.IsInjMod f := by
  rcases hgf with ⟨X, hXF, hinj⟩
  exact ⟨X, hXF, fun x₁ hx₁ x₂ hx₂ hEq ↦ hinj hx₁ hx₂ (congrArg g hEq)⟩

/-- Positive non-vacuity witness for `Filter.IsInjMod`: $n \mapsto 2 n$ is injective on
$\mathbb{N}$, hence one-to-one modulo `Filter.cofinite`. -/
theorem isInjMod_cofinite_two_mul :
    (Filter.cofinite : Filter ℕ).IsInjMod (fun n : ℕ ↦ 2 * n) :=
  isInjMod_of_injective Filter.cofinite fun _ _ hij ↦ by omega

/-- Negative non-tautology witness for `Filter.IsInjMod`: $n \mapsto n / 2$ is not injective on any
cofinite subset of $\mathbb{N}$. -/
theorem not_isInjMod_cofinite_div_two :
    ¬ (Filter.cofinite : Filter ℕ).IsInjMod (fun n : ℕ ↦ n / 2) := by
  rintro ⟨X, hX, hinj⟩
  rw [Nat.cofinite_eq_atTop, Filter.mem_atTop_sets] at hX
  obtain ⟨N, hN⟩ := hX
  have heq : (2 * N) / 2 = (2 * N + 1) / 2 := by omega
  have := hinj (hN (2 * N) (by omega)) (hN (2 * N + 1) (by omega)) heq
  omega

end Filter

end InjModFilter

section RudinKeislerPreorderAndKatetov

namespace Ultrafilter

variable {α β γ : Type*}

/-- The Rudin–Keisler preorder $U \le_{\mathrm{RK}} V$ on ultrafilters: there exists a map
$\pi : \beta \to \alpha$ pushing $V$ forward to $U$ (`Ultrafilter.map π V = U`). -/
@[expose] def RudinKeislerLe (U : Ultrafilter α) (V : Ultrafilter β) : Prop :=
  ∃ π : β → α, Ultrafilter.map π V = U

/-- Definitional unfolding of `Ultrafilter.RudinKeislerLe`. -/
lemma rudinKeislerLe_def (U : Ultrafilter α) (V : Ultrafilter β) :
    U.RudinKeislerLe V = ∃ π : β → α, Ultrafilter.map π V = U :=
  rfl

/-- Logical equivalence unfolding `Ultrafilter.RudinKeislerLe`. -/
@[simp, grind =]
lemma rudinKeislerLe_iff {U : Ultrafilter α} {V : Ultrafilter β} :
    U.RudinKeislerLe V ↔ ∃ π : β → α, Ultrafilter.map π V = U :=
  Iff.rfl

/-- Reflexivity of the Rudin–Keisler preorder on ultrafilters. -/
lemma rudinKeislerLe_refl (U : Ultrafilter α) : U.RudinKeislerLe U :=
  ⟨id, Ultrafilter.map_id U⟩

/-- Transitivity of the Rudin–Keisler preorder on ultrafilters. -/
lemma RudinKeislerLe.trans {U : Ultrafilter α} {V : Ultrafilter β} {W : Ultrafilter γ}
    (hUV : U.RudinKeislerLe V) (hVW : V.RudinKeislerLe W) :
    U.RudinKeislerLe W := by
  rcases hUV with ⟨π₁, rfl⟩
  rcases hVW with ⟨π₂, rfl⟩
  exact ⟨π₁ ∘ π₂, (W.map_map π₂ π₁).symm⟩

/-- Every pushforward `Ultrafilter.map π V` is Rudin–Keisler reducible to $V$. -/
lemma rudinKeislerLe_map (π : β → α) (V : Ultrafilter β) :
    (Ultrafilter.map π V).RudinKeislerLe V :=
  ⟨π, rfl⟩

/-- Upward preservation of cofinite refinement along the Rudin–Keisler preorder: if
$U \le_{\mathrm{RK}} V$ and $U$ refines `Filter.cofinite`, then $V$ refines `Filter.cofinite`. -/
lemma RudinKeislerLe.le_cofinite {U : Ultrafilter α} {V : Ultrafilter β}
    (hUV : U.RudinKeislerLe V) (hU : (U : Filter α) ≤ Filter.cofinite) :
    (V : Filter β) ≤ Filter.cofinite := by
  rcases hUV with ⟨π, rfl⟩
  intro S hS
  have hfin : (π '' Sᶜ).Finite := (Filter.mem_cofinite.mp hS).image π
  have hmem : (π '' Sᶜ)ᶜ ∈ Ultrafilter.map π V :=
    hU (Filter.mem_cofinite.mpr (by simpa only [compl_compl] using hfin))
  refine Filter.mem_of_superset (Ultrafilter.mem_map.mp hmem) fun y hy ↦ ?_
  by_contra hyS
  exact hy ⟨y, hyS, rfl⟩

/-- Every principal ultrafilter `pure a` is Rudin–Keisler reducible to every ultrafilter $V$. -/
theorem rudinKeislerLe_pure (a : α) (V : Ultrafilter β) :
    (pure a : Ultrafilter α).RudinKeislerLe V := by
  refine ⟨fun _ ↦ a, ?_⟩
  ext s
  rw [Ultrafilter.mem_map, Ultrafilter.mem_pure]
  by_cases ha : a ∈ s
  · simp only [Set.preimage_const_of_mem ha, ha, iff_true]
    exact Filter.univ_mem
  · simp only [Set.preimage_const_of_notMem ha, ha, iff_false]
    exact Filter.empty_notMem (V : Filter β)

/-- No nonprincipal ultrafilter is Rudin–Keisler reducible to a principal ultrafilter. -/
theorem not_rudinKeislerLe_pure_of_le_cofinite {U : Ultrafilter α}
    (hU : (U : Filter α) ≤ Filter.cofinite) (b : β) :
    ¬ U.RudinKeislerLe (pure b : Ultrafilter β) := by
  rintro ⟨π, hmap⟩
  have hmem : ({π b} : Set α) ∈ U := by rw [← hmap]; simp
  have hcompl : ({π b}ᶜ : Set α) ∈ U := hU (by simp)
  exact U.neBot.ne (Filter.empty_mem_iff_bot.mp
    (Set.inter_compl_self {π b} ▸ Filter.inter_mem hmem hcompl))

/-- Positive non-vacuity witness for `RudinKeislerLe`: `pure 0` is Rudin–Keisler below
`Filter.hyperfilter ℕ`. -/
theorem rudinKeislerLe_pure_hyperfilter_nat :
    (pure 0 : Ultrafilter ℕ).RudinKeislerLe (Filter.hyperfilter ℕ) :=
  rudinKeislerLe_pure 0 (Filter.hyperfilter ℕ)

/-- Negative non-tautology witness for `RudinKeislerLe`: `Filter.hyperfilter ℕ` is not
Rudin–Keisler below `pure 0`. -/
theorem not_rudinKeislerLe_hyperfilter_pure_nat :
    ¬ (Filter.hyperfilter ℕ).RudinKeislerLe (pure 0 : Ultrafilter ℕ) :=
  not_rudinKeislerLe_pure_of_le_cofinite Filter.hyperfilter_le_cofinite 0

/-- Rudin–Keisler equivalence $U \equiv_{\mathrm{RK}} V$ on ultrafilters: there exists a map
$f : \beta \to \alpha$ and a member $Y \in V$ on which $f$ is injective with
`Ultrafilter.map f V = U`. -/
@[expose] def RudinKeislerEquiv (U : Ultrafilter α) (V : Ultrafilter β) : Prop :=
  ∃ f : β → α, ∃ Y ∈ V, Set.InjOn f Y ∧ Ultrafilter.map f V = U

/-- Definitional unfolding of `Ultrafilter.RudinKeislerEquiv`. -/
lemma rudinKeislerEquiv_def (U : Ultrafilter α) (V : Ultrafilter β) :
    U.RudinKeislerEquiv V = ∃ f : β → α, ∃ Y ∈ V, Set.InjOn f Y ∧ Ultrafilter.map f V = U :=
  rfl

/-- Logical equivalence unfolding `Ultrafilter.RudinKeislerEquiv`. -/
@[simp, grind =]
lemma rudinKeislerEquiv_iff {U : Ultrafilter α} {V : Ultrafilter β} :
    U.RudinKeislerEquiv V ↔ ∃ f : β → α, ∃ Y ∈ V, Set.InjOn f Y ∧ Ultrafilter.map f V = U :=
  Iff.rfl

/-- Characterization of Rudin–Keisler equivalence via `Filter.IsInjMod`: $U \equiv_{\mathrm{RK}} V$
holds if and only if there exists $f : \beta \to \alpha$ injective modulo $V$ pushing $V$ to $U$. -/
lemma rudinKeislerEquiv_iff_exists_isInjMod {U : Ultrafilter α} {V : Ultrafilter β} :
    U.RudinKeislerEquiv V ↔ ∃ f : β → α, (V : Filter β).IsInjMod f ∧ Ultrafilter.map f V = U := by
  simp only [rudinKeislerEquiv_iff, Filter.isInjMod_iff, Ultrafilter.mem_coe]
  exact exists_congr fun _ ↦ ⟨fun ⟨Y, hY, hinj, hmap⟩ ↦ ⟨⟨Y, hY, hinj⟩, hmap⟩,
    fun ⟨⟨Y, hY, hinj⟩, hmap⟩ ↦ ⟨Y, hY, hinj, hmap⟩⟩

/-- Reflexivity of Rudin–Keisler equivalence on ultrafilters. -/
lemma rudinKeislerEquiv_refl (U : Ultrafilter α) : U.RudinKeislerEquiv U :=
  ⟨id, Set.univ, Filter.univ_mem, Set.injOn_id _, Ultrafilter.map_id U⟩

/-- Rudin–Keisler equivalence $U \equiv_{\mathrm{RK}} V$ implies $U \le_{\mathrm{RK}} V$. -/
lemma RudinKeislerEquiv.rudinKeislerLe {U : Ultrafilter α} {V : Ultrafilter β}
    (h : U.RudinKeislerEquiv V) :
    U.RudinKeislerLe V := by
  rcases h with ⟨f, _, _, _, hmap⟩
  exact ⟨f, hmap⟩

/-- Every global equivalence $e : \beta \simeq \alpha$ induces a Rudin–Keisler equivalence
between `Ultrafilter.map e V` and $V$. -/
lemma RudinKeislerEquiv.of_equiv (e : β ≃ α) (V : Ultrafilter β) :
    (Ultrafilter.map e V).RudinKeislerEquiv V :=
  ⟨e, Set.univ, Filter.univ_mem, e.injective.injOn, rfl⟩

/-- Symmetric set-bijection characterization of Rudin–Keisler equivalence:
$U \equiv_{\mathrm{RK}} V$ holds if and only if there exist $X \in U$, $Y \in V$, and a bijection
$e : Y \simeq X$ such that $S \in U \iff \{y \in Y \mid e(y) \in S\} \in V$ for every
$S \subseteq \alpha$. -/
theorem rudinKeislerEquiv_iff_exists_equiv {U : Ultrafilter α} {V : Ultrafilter β} :
    U.RudinKeislerEquiv V ↔
      ∃ X ∈ U, ∃ Y ∈ V, ∃ e : Y ≃ X,
        ∀ S : Set α, S ∈ U ↔ {y : β | ∃ hy : y ∈ Y, (e ⟨y, hy⟩ : α) ∈ S} ∈ V := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨f, Y, hYV, hinj, hmap⟩
    let X : Set α := f '' Y
    have hXU : X ∈ U := by
      rw [← hmap, Ultrafilter.mem_map]
      exact Filter.mem_of_superset hYV (Set.subset_preimage_image f Y)
    refine ⟨X, hXU, Y, hYV, hinj.bijOn_image.equiv, fun S ↦ ?_⟩
    rw [← hmap, Ultrafilter.mem_map]
    refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
    · filter_upwards [hYV, hS] with y hyY hyS
      exact ⟨hyY, hyS⟩
    · filter_upwards [hS] with y ⟨_, hyS⟩
      exact hyS
  · rintro ⟨X, hXU, Y, hYV, e, hmem⟩
    obtain ⟨a₀⟩ : Nonempty α := (Filter.nonempty_of_mem hXU).nonempty
    let f : β → α := fun y ↦ if hy : y ∈ Y then (e ⟨y, hy⟩ : α) else a₀
    have hinj : Set.InjOn f Y := by
      intro y₁ hy₁ y₂ hy₂ hEq
      simp only [f, dite_eq_left hy₁, dite_eq_left hy₂] at hEq
      exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
    have hmap : Ultrafilter.map f V = U := by
      ext S
      rw [Ultrafilter.mem_map, hmem S]
      refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
      · filter_upwards [hYV, hS] with y hyY hyS
        have hfy : f y = e ⟨y, hyY⟩ := dite_eq_left hyY
        have hyS' : f y ∈ S := hyS
        exact ⟨hyY, hfy ▸ hyS'⟩
      · filter_upwards [hS] with y ⟨hyY, hyS⟩
        have hfy : f y = e ⟨y, hyY⟩ := dite_eq_left hyY
        have hyS' : f y ∈ S := hfy.symm ▸ hyS
        exact hyS'
    exact ⟨f, Y, hYV, hinj, hmap⟩

/-- Symmetry of Rudin–Keisler equivalence on ultrafilters. -/
lemma RudinKeislerEquiv.symm {U : Ultrafilter α} {V : Ultrafilter β}
    (h : U.RudinKeislerEquiv V) :
    V.RudinKeislerEquiv U := by
  classical
  rcases rudinKeislerEquiv_iff_exists_equiv.mp h with ⟨X, hXU, Y, hYV, e, hmem⟩
  refine rudinKeislerEquiv_iff_exists_equiv.mpr ⟨Y, hYV, X, hXU, e.symm, fun T ↦ ?_⟩
  let S : Set α := {x : α | ∃ hx : x ∈ X, (e.symm ⟨x, hx⟩ : β) ∈ T}
  have hTY : T ∩ Y ∈ V ↔ T ∈ V :=
    ⟨fun h' ↦ Filter.mem_of_superset h' Set.inter_subset_left, fun h' ↦ Filter.inter_mem h' hYV⟩
  rw [← hTY]
  have hEq : {y : β | ∃ hy : y ∈ Y, (e ⟨y, hy⟩ : α) ∈ S} = T ∩ Y := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨hy, hx, hsymm⟩
      have heq_sub : (⟨(e ⟨y, hy⟩ : α), hx⟩ : X) = e ⟨y, hy⟩ := Subtype.ext rfl
      have h' : e.symm ⟨(e ⟨y, hy⟩ : α), hx⟩ = ⟨y, hy⟩ := by rw [heq_sub, e.symm_apply_apply]
      exact ⟨by simpa only [h'] using hsymm, hy⟩
    · rintro ⟨hyT, hyY⟩
      refine ⟨hyY, (e ⟨y, hyY⟩).property, ?_⟩
      simpa only [Subtype.coe_eta, e.symm_apply_apply] using hyT
  rw [← hEq, ← hmem S]

/-- Rudin–Keisler equivalence $U \equiv_{\mathrm{RK}} V$ implies $V \le_{\mathrm{RK}} U$. -/
lemma RudinKeislerEquiv.rudinKeislerLe_symm {U : Ultrafilter α} {V : Ultrafilter β}
    (h : U.RudinKeislerEquiv V) :
    V.RudinKeislerLe U :=
  h.symm.rudinKeislerLe

/-- Transitivity of Rudin–Keisler equivalence on ultrafilters. -/
lemma RudinKeislerEquiv.trans {U : Ultrafilter α} {V : Ultrafilter β} {W : Ultrafilter γ}
    (hUV : U.RudinKeislerEquiv V) (hVW : V.RudinKeislerEquiv W) :
    U.RudinKeislerEquiv W := by
  rcases hUV with ⟨f, Y, hYV, hinjf, rfl⟩
  rcases hVW with ⟨g, Z, hZW, hinjg, rfl⟩
  refine ⟨f ∘ g, Z ∩ g ⁻¹' Y, Filter.inter_mem hZW (Ultrafilter.mem_map.mp hYV),
    fun z₁ hz₁ z₂ hz₂ hEq ↦ hinjg hz₁.1 hz₂.1 (hinjf hz₁.2 hz₂.2 hEq), (W.map_map g f).symm⟩

/-- Positive non-vacuity witness for `RudinKeislerEquiv`: `pure 0` and `pure 1` on $\mathbb{N}$
are Rudin–Keisler equivalent via `Equiv.swap 0 1`. -/
theorem rudinKeislerEquiv_pure_zero_one :
    (pure 0 : Ultrafilter ℕ).RudinKeislerEquiv (pure 1 : Ultrafilter ℕ) := by
  have hmap : Ultrafilter.map (Equiv.swap (0 : ℕ) 1) (pure 1 : Ultrafilter ℕ) = pure 0 := by
    ext s
    simp
  exact hmap ▸ RudinKeislerEquiv.of_equiv (Equiv.swap 0 1) (pure 1)

/-- Negative non-tautology witness for `RudinKeislerEquiv`: `Filter.hyperfilter ℕ` and `pure 0`
are not Rudin–Keisler equivalent. -/
theorem not_rudinKeislerEquiv_hyperfilter_pure_nat :
    ¬ (Filter.hyperfilter ℕ).RudinKeislerEquiv (pure 0 : Ultrafilter ℕ) :=
  fun h ↦ not_rudinKeislerLe_hyperfilter_pure_nat h.rudinKeislerLe

private lemma stitch_nat_equiv {Y S : Set ℕ} {f : ℕ → ℕ}
    (hbij : Set.BijOn f Y S) (hYc : Yᶜ.Infinite) (hSc : Sᶜ.Infinite) :
    ∃ e : ℕ ≃ ℕ, ∀ y ∈ Y, e y = f y := by
  classical
  have : Infinite ↥Yᶜ := hYc.to_subtype
  have : Infinite ↥Sᶜ := hSc.to_subtype
  let e₁ : (Yᶜ : Set ℕ) ≃ (Sᶜ : Set ℕ) :=
    (Nat.Subtype.orderIsoOfNat Yᶜ).toEquiv.symm.trans (Nat.Subtype.orderIsoOfNat Sᶜ).toEquiv
  let epair := (Equiv.Set.compl hbij.equiv).symm e₁
  exact ⟨epair.val, fun y hy ↦ epair.property ⟨y, hy⟩⟩

/-- Global permutation characterization of Rudin–Keisler equivalence on $\mathbb{N}$: for all
ultrafilters $U, V$ on $\mathbb{N}$ (both principal and nonprincipal), $U \equiv_{\mathrm{RK}} V$
holds if and only if there exists a bijection $e : \mathbb{N} \simeq \mathbb{N}$ such that
`Ultrafilter.map e V = U`. -/
theorem rudinKeislerEquiv_nat_iff_exists_equiv {U V : Ultrafilter ℕ} :
    U.RudinKeislerEquiv V ↔ ∃ e : ℕ ≃ ℕ, Ultrafilter.map e V = U := by
  refine ⟨?_, fun ⟨e, hmap⟩ ↦ hmap ▸ RudinKeislerEquiv.of_equiv e V⟩
  rintro ⟨f, Y, hYV, hinj, hmap⟩
  rcases V.le_cofinite_or_eq_pure with hVcof | ⟨b, rfl⟩
  · have hYinf : Y.Infinite := fun hfin ↦ V.neBot.ne (Filter.empty_mem_iff_bot.mp
      (Set.inter_compl_self Y ▸ Filter.inter_mem hYV (hVcof (by simpa using hfin))))
    let X : Set ℕ := f '' Y
    have hXinf : X.Infinite := hYinf.image hinj
    let g : ℕ → ℕ := Nat.nth (· ∈ X)
    have hg_inj : Function.Injective g := Nat.nth_injective hXinf
    let X₀ : Set ℕ := Set.range (fun k : ℕ ↦ g (2 * k))
    let X₁ : Set ℕ := Set.range (fun k : ℕ ↦ g (2 * k + 1))
    have hX₀inf : X₀.Infinite := Set.infinite_range_of_injective fun i j hij ↦ by
      have := hg_inj hij; omega
    have hX₁inf : X₁.Infinite := Set.infinite_range_of_injective fun i j hij ↦ by
      have := hg_inj hij; omega
    have hdisj : Disjoint X₀ X₁ := by
      rw [Set.disjoint_iff_forall_ne]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hEq
      have := hg_inj hEq; omega
    have hunion : X₀ ∪ X₁ = X := by
      ext x
      simp only [X₀, X₁, Set.mem_union, Set.mem_range]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> exact Nat.nth_mem_of_infinite hXinf _
      · obtain ⟨k, rfl⟩ : x ∈ Set.range g := (Nat.range_nth_of_infinite hXinf).symm ▸ hx
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk
        · exact Or.inl ⟨k / 2, by congr; omega⟩
        · exact Or.inr ⟨k / 2, by congr; omega⟩
    have hXmem : X ∈ U := by
      rw [← hmap, Ultrafilter.mem_map]
      exact Filter.mem_of_superset hYV (Set.subset_preimage_image f Y)
    have finish : ∀ S : Set ℕ, S ⊆ X → S ∈ U → (X \ S).Infinite →
        ∃ e : ℕ ≃ ℕ, Ultrafilter.map e V = U := by
      intro S hSX hSU hXSinf
      let Y₀ : Set ℕ := Y ∩ f ⁻¹' S
      have hY₀V : Y₀ ∈ V := Filter.inter_mem hYV (Ultrafilter.mem_map.mp (hmap ▸ hSU))
      have hbij : Set.BijOn f Y₀ S := by
        refine ⟨fun _ hy ↦ hy.2, hinj.mono Set.inter_subset_left, fun x hx ↦ ?_⟩
        obtain ⟨y, hyY, rfl⟩ := hSX hx
        exact ⟨y, ⟨hyY, hx⟩, rfl⟩
      have hY₀c_inf : Y₀ᶜ.Infinite := by
        refine Set.Infinite.mono (Set.sdiff_subset_compl Y Y₀) fun hfin ↦ hXSinf ?_
        refine (hfin.image f).subset ?_
        rintro x ⟨⟨y, hyY, rfl⟩, hxS⟩
        exact ⟨y, ⟨hyY, fun hy0 ↦ hxS hy0.2⟩, rfl⟩
      have hSc_inf : Sᶜ.Infinite := hXSinf.mono (Set.sdiff_subset_compl X S)
      obtain ⟨e, he⟩ := stitch_nat_equiv hbij hY₀c_inf hSc_inf
      refine ⟨e, ?_⟩
      rw [← hmap]
      apply Ultrafilter.coe_injective
      simp only [Ultrafilter.coe_map]
      refine Filter.map_congr ?_
      filter_upwards [hY₀V] with y hy
      exact he y hy
    rcases Ultrafilter.union_mem_iff.mp (hunion ▸ hXmem) with h0 | h1
    · exact finish X₀ (hunion ▸ Set.subset_union_left) h0
        (hX₁inf.mono fun x hx ↦ ⟨hunion ▸ Or.inr hx, Set.disjoint_left.mp hdisj.symm hx⟩)
    · exact finish X₁ (hunion ▸ Set.subset_union_right) h1
        (hX₀inf.mono fun x hx ↦ ⟨hunion ▸ Or.inl hx, Set.disjoint_left.mp hdisj hx⟩)
  · refine ⟨Equiv.swap b (f b), ?_⟩
    rw [← hmap]
    ext s
    simp

private def KatetovOrbitRel (h : α → α) (x y : α) : Prop :=
  ∃ m n : ℕ, h^[m] x = h^[n] y

private lemma KatetovOrbitRel.symm {h : α → α} {x y : α} (hxy : KatetovOrbitRel h x y) :
    KatetovOrbitRel h y x := by
  rcases hxy with ⟨m, n, hmn⟩
  exact ⟨n, m, hmn.symm⟩

private lemma KatetovOrbitRel.trans {h : α → α} {x y z : α}
    (hxy : KatetovOrbitRel h x y) (hyz : KatetovOrbitRel h y z) :
    KatetovOrbitRel h x z := by
  rcases hxy with ⟨m₁, n₁, h₁⟩
  rcases hyz with ⟨m₂, n₂, h₂⟩
  refine ⟨m₂ + m₁, n₁ + n₂, ?_⟩
  rw [Function.iterate_add_apply, h₁, ← Function.iterate_add_apply, add_comm m₂ n₁,
    Function.iterate_add_apply, h₂, ← Function.iterate_add_apply]

private lemma katetovOrbitRel_equivalence (h : α → α) : Equivalence (KatetovOrbitRel h) :=
  ⟨fun _ ↦ ⟨0, 0, rfl⟩, fun hxy ↦ hxy.symm, fun hxy hyz ↦ hxy.trans hyz⟩

private def katetovOrbitSetoid (h : α → α) : Setoid α :=
  ⟨KatetovOrbitRel h, katetovOrbitRel_equivalence h⟩

private noncomputable def katetovQuotRep (h : α → α) (q : Quotient (katetovOrbitSetoid h)) : α := by
  classical
  exact if hp : ∃ z : α, Quotient.mk (katetovOrbitSetoid h) z = q ∧ z ∈ Function.periodicPts h
    then hp.choose
    else q.out

private noncomputable def katetovComponentRep (h : α → α) (x : α) : α :=
  katetovQuotRep h (Quotient.mk (katetovOrbitSetoid h) x)

private lemma katetovComponentRep_eq_of_rel {h : α → α} {x y : α} (hxy : KatetovOrbitRel h x y) :
    katetovComponentRep h x = katetovComponentRep h y :=
  congrArg (katetovQuotRep h) (Quotient.sound hxy)

private lemma katetovOrbitRel_apply (h : α → α) (x : α) : KatetovOrbitRel h (h x) x :=
  ⟨0, 1, rfl⟩

private lemma katetovComponentRep_apply (h : α → α) (x : α) :
    katetovComponentRep h (h x) = katetovComponentRep h x :=
  katetovComponentRep_eq_of_rel (katetovOrbitRel_apply h x)

private lemma katetovOrbitRel_rep (h : α → α) (x : α) :
    KatetovOrbitRel h x (katetovComponentRep h x) := by
  classical
  let q : Quotient (katetovOrbitSetoid h) := Quotient.mk (katetovOrbitSetoid h) x
  suffices Quotient.mk (katetovOrbitSetoid h) (katetovQuotRep h q) = q from
    Quotient.exact this.symm
  dsimp only [katetovQuotRep]
  split_ifs with hp
  · exact hp.choose_spec.1
  · exact Quotient.out_eq q

private lemma katetovComponentRep_periodic_of_periodic {h : α → α} {x z : α}
    (hxz : KatetovOrbitRel h x z) (hz : z ∈ Function.periodicPts h) :
    katetovComponentRep h x ∈ Function.periodicPts h := by
  classical
  let q : Quotient (katetovOrbitSetoid h) := Quotient.mk (katetovOrbitSetoid h) x
  have hex : ∃ w : α, Quotient.mk (katetovOrbitSetoid h) w = q ∧ w ∈ Function.periodicPts h :=
    ⟨z, Quotient.sound hxz.symm, hz⟩
  have hdef : katetovComponentRep h x = hex.choose := dite_eq_left hex
  exact hdef.symm ▸ hex.choose_spec.2

private noncomputable def katetovEntryTime (h : α → α) (x : α) : ℕ := by
  classical
  exact Nat.find (katetovOrbitRel_rep h x)

private lemma katetovEntryTime_spec (h : α → α) (x : α) :
    ∃ n : ℕ, h^[katetovEntryTime h x] x = h^[n] (katetovComponentRep h x) := by
  classical
  exact Nat.find_spec (katetovOrbitRel_rep h x)

private lemma katetovEntryTime_min {h : α → α} {x : α} {m : ℕ}
    (hm : ∃ n : ℕ, h^[m] x = h^[n] (katetovComponentRep h x)) :
    katetovEntryTime h x ≤ m := by
  classical
  exact Nat.find_min' (katetovOrbitRel_rep h x) hm

private noncomputable def katetovTargetIdx (h : α → α) (x : α) : ℕ := by
  classical
  exact Nat.find (katetovEntryTime_spec h x)

private lemma katetovTargetIdx_spec (h : α → α) (x : α) :
    h^[katetovEntryTime h x] x = h^[katetovTargetIdx h x] (katetovComponentRep h x) := by
  classical
  exact Nat.find_spec (katetovEntryTime_spec h x)

private lemma katetovTargetIdx_min {h : α → α} {x : α} {n : ℕ}
    (hn : h^[katetovEntryTime h x] x = h^[n] (katetovComponentRep h x)) :
    katetovTargetIdx h x ≤ n := by
  classical
  exact Nat.find_min' (katetovEntryTime_spec h x) hn

private lemma katetovTargetIdx_lt_minimalPeriod {h : α → α} {x : α}
    (hr : katetovComponentRep h x ∈ Function.periodicPts h) :
    katetovTargetIdx h x < Function.minimalPeriod h (katetovComponentRep h x) := by
  let r := katetovComponentRep h x
  have hpos : 0 < Function.minimalPeriod h r := Function.minimalPeriod_pos_of_mem_periodicPts hr
  have hmod :
      h^[katetovEntryTime h x] x = h^[katetovTargetIdx h x % Function.minimalPeriod h r] r := by
    rw [Function.iterate_mod_minimalPeriod_eq]
    exact katetovTargetIdx_spec h x
  exact lt_of_le_of_lt (katetovTargetIdx_min hmod) (Nat.mod_lt _ hpos)

private noncomputable def katetovColorNat (h : α → α) (x : α) : ℕ := by
  classical
  exact if 0 < katetovEntryTime h x then
    (katetovEntryTime h x + katetovTargetIdx h x) % 2
  else if katetovComponentRep h x ∈ Function.periodicPts h ∧
      katetovTargetIdx h x + 1 = Function.minimalPeriod h (katetovComponentRep h x) ∧
      katetovTargetIdx h x % 2 = 0 then
    2
  else
    katetovTargetIdx h x % 2

private lemma katetovColorNat_lt_three (h : α → α) (x : α) : katetovColorNat h x < 3 := by
  classical
  dsimp only [katetovColorNat]
  split_ifs <;> omega

private lemma katetovColorNat_eq_of_pos {h : α → α} {x : α} (hm : 0 < katetovEntryTime h x) :
    katetovColorNat h x = (katetovEntryTime h x + katetovTargetIdx h x) % 2 := by
  classical
  dsimp only [katetovColorNat]
  exact ite_eq_left hm

private lemma katetovColorNat_eq_two {h : α → α} {x : α}
    (hm : katetovEntryTime h x = 0)
    (hc : katetovComponentRep h x ∈ Function.periodicPts h ∧
      katetovTargetIdx h x + 1 = Function.minimalPeriod h (katetovComponentRep h x) ∧
      katetovTargetIdx h x % 2 = 0) :
    katetovColorNat h x = 2 := by
  classical
  have hnot : ¬ 0 < katetovEntryTime h x := by omega
  dsimp only [katetovColorNat]
  rw [ite_eq_right hnot, ite_eq_left hc]

private lemma katetovColorNat_eq_mod_of_zero {h : α → α} {x : α}
    (hm : katetovEntryTime h x = 0)
    (hc : ¬ (katetovComponentRep h x ∈ Function.periodicPts h ∧
      katetovTargetIdx h x + 1 = Function.minimalPeriod h (katetovComponentRep h x) ∧
      katetovTargetIdx h x % 2 = 0)) :
    katetovColorNat h x = katetovTargetIdx h x % 2 := by
  classical
  have hnot : ¬ 0 < katetovEntryTime h x := by omega
  dsimp only [katetovColorNat]
  rw [ite_eq_right hnot, ite_eq_right hc]

private lemma katetovTargetIdx_eq_of_iterate_eq {h : α → α} {y : α} {n₁ n₂ : ℕ}
    (h₁ : h^[katetovEntryTime h y] y = h^[n₁] (katetovComponentRep h y))
    (h₂ : h^[katetovEntryTime h y] y = h^[n₂] (katetovComponentRep h y))
    (hlt : katetovComponentRep h y ∈ Function.periodicPts h →
      n₁ < Function.minimalPeriod h (katetovComponentRep h y) ∧
      n₂ < Function.minimalPeriod h (katetovComponentRep h y)) :
    n₁ = n₂ := by
  by_contra hne
  let ry := katetovComponentRep h y
  have heq : h^[n₁] ry = h^[n₂] ry := h₁.symm.trans h₂
  have hper : ry ∈ Function.periodicPts h := by
    rcases lt_trichotomy n₁ n₂ with h₁₂ | rfl | h₂₁
    · have hiter : h^[n₂ - n₁] (h^[n₁] ry) = h^[n₁] ry := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel h₁₂.le, heq.symm]
      exact katetovComponentRep_periodic_of_periodic
        ((katetovOrbitRel_rep h y).trans ⟨n₁, 0, rfl⟩)
        (Function.mk_mem_periodicPts (Nat.sub_pos_of_lt h₁₂) hiter)
    · exact (hne rfl).elim
    · have hiter : h^[n₁ - n₂] (h^[n₂] ry) = h^[n₂] ry := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel h₂₁.le, heq]
      exact katetovComponentRep_periodic_of_periodic
        ((katetovOrbitRel_rep h y).trans ⟨n₂, 0, rfl⟩)
        (Function.mk_mem_periodicPts (Nat.sub_pos_of_lt h₂₁) hiter)
  rcases hlt hper with ⟨hn₁, hn₂⟩
  exact hne ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hn₁ hn₂).mp heq)

private lemma katetovColorNat_apply_ne_of_pos {h : α → α} {x : α}
    (hm : 0 < katetovEntryTime h x) :
    katetovColorNat h (h x) ≠ katetovColorNat h x := by
  classical
  let r := katetovComponentRep h x
  have hrep : katetovComponentRep h (h x) = r := katetovComponentRep_apply h x
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  have hk' : katetovEntryTime h x = k + 1 := hk
  have hm_hx_le : katetovEntryTime h (h x) ≤ k := by
    refine katetovEntryTime_min ⟨katetovTargetIdx h x, ?_⟩
    rw [hrep, ← Function.iterate_succ_apply, ← hk]
    exact katetovTargetIdx_spec h x
  have hm_x_le : k + 1 ≤ katetovEntryTime h (h x) + 1 := by
    rw [← hk']
    obtain ⟨n', hn'⟩ := katetovEntryTime_spec h (h x)
    rw [hrep] at hn'
    exact katetovEntryTime_min ⟨n', by rwa [Function.iterate_succ_apply]⟩
  have hm_hx : katetovEntryTime h (h x) = k := by omega
  have hn_hx : katetovTargetIdx h (h x) = katetovTargetIdx h x := by
    refine katetovTargetIdx_eq_of_iterate_eq (katetovTargetIdx_spec h (h x)) ?_ fun hper ↦ ?_
    · rw [hrep, hm_hx, ← Function.iterate_succ_apply, ← hk]
      exact katetovTargetIdx_spec h x
    · have hper_r : r ∈ Function.periodicPts h := hrep ▸ hper
      exact ⟨katetovTargetIdx_lt_minimalPeriod hper,
        hrep.symm ▸ katetovTargetIdx_lt_minimalPeriod hper_r⟩
  have hcx : katetovColorNat h x = (k + 1 + katetovTargetIdx h x) % 2 := by
    rw [katetovColorNat_eq_of_pos hm, hk']
  by_cases hk0 : 0 < k
  · rw [katetovColorNat_eq_of_pos (hm_hx.symm ▸ hk0), hm_hx, hn_hx, hcx]
    omega
  · have hm_hx0 : katetovEntryTime h (h x) = 0 := by omega
    have hk_zero : k = 0 := by omega
    by_cases hcond :
        katetovComponentRep h (h x) ∈ Function.periodicPts h ∧
        katetovTargetIdx h (h x) + 1 =
          Function.minimalPeriod h (katetovComponentRep h (h x)) ∧
        katetovTargetIdx h (h x) % 2 = 0
    · rw [katetovColorNat_eq_two hm_hx0 hcond, hcx]
      omega
    · rw [katetovColorNat_eq_mod_of_zero hm_hx0 hcond, hn_hx, hcx, hk_zero]
      omega

private lemma katetovColorNat_apply_ne {h : α → α} {x : α} (hne : h x ≠ x) :
    katetovColorNat h (h x) ≠ katetovColorNat h x := by
  classical
  by_cases hm : 0 < katetovEntryTime h x
  · exact katetovColorNat_apply_ne_of_pos hm
  let r := katetovComponentRep h x
  have hrep : katetovComponentRep h (h x) = r := katetovComponentRep_apply h x
  have hm0 : katetovEntryTime h x = 0 := by omega
  have hx_eq : x = h^[katetovTargetIdx h x] r := by
    simpa only [hm0, Function.iterate_zero_apply] using katetovTargetIdx_spec h x
  have hhx_eq : h x = h^[katetovTargetIdx h x + 1] r :=
    (congrArg h hx_eq).trans (Function.iterate_succ_apply' h (katetovTargetIdx h x) r).symm
  have hm_hx0 : katetovEntryTime h (h x) = 0 :=
    Nat.eq_zero_of_le_zero (katetovEntryTime_min ⟨katetovTargetIdx h x + 1,
      by simpa only [hrep, Function.iterate_zero_apply] using hhx_eq⟩)
  by_cases hper : r ∈ Function.periodicPts h
  · have hper_hx : katetovComponentRep h (h x) ∈ Function.periodicPts h := hrep ▸ hper
    let L := Function.minimalPeriod h r
    have hL_hx : Function.minimalPeriod h (katetovComponentRep h (h x)) = L := by rw [hrep]
    have hn_lt : katetovTargetIdx h x < L := katetovTargetIdx_lt_minimalPeriod hper
    have hL_ge_2 : 2 ≤ L := by
      have hpos : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts hper
      by_contra! hL1
      have hfix_r : Function.IsFixedPt h r :=
        Function.minimalPeriod_eq_one_iff_isFixedPt.mp (by omega)
      exact hne ((hx_eq.trans (hfix_r.iterate (katetovTargetIdx h x))) ▸ hfix_r.eq)
    by_cases hlast : katetovTargetIdx h x + 1 = L
    · have hhx_r : h x = r := by rw [hhx_eq, hlast]; exact Function.iterate_minimalPeriod
      have hn_hx0 : katetovTargetIdx h (h x) = 0 :=
        Nat.eq_zero_of_le_zero (katetovTargetIdx_min
          (by simpa only [hm_hx0, hrep, Function.iterate_zero_apply] using hhx_r))
      have hnot_last_hx :
          ¬ (katetovComponentRep h (h x) ∈ Function.periodicPts h ∧
            katetovTargetIdx h (h x) + 1 =
              Function.minimalPeriod h (katetovComponentRep h (h x)) ∧
            katetovTargetIdx h (h x) % 2 = 0) := by
        rw [hn_hx0, hL_hx]; rintro ⟨-, h1L, -⟩; omega
      have hchx : katetovColorNat h (h x) = 0 := by
        rw [katetovColorNat_eq_mod_of_zero hm_hx0 hnot_last_hx, hn_hx0]
      by_cases heven : katetovTargetIdx h x % 2 = 0
      · rw [hchx, katetovColorNat_eq_two hm0 ⟨hper, hlast, heven⟩]; omega
      · rw [hchx, katetovColorNat_eq_mod_of_zero hm0 fun hc ↦ heven hc.2.2]; omega
    · have hn_hx : katetovTargetIdx h (h x) = katetovTargetIdx h x + 1 :=
        katetovTargetIdx_eq_of_iterate_eq (katetovTargetIdx_spec h (h x))
          (by simpa only [hm_hx0, hrep, Function.iterate_zero_apply] using hhx_eq) fun _ ↦
          ⟨katetovTargetIdx_lt_minimalPeriod hper_hx, hL_hx.symm ▸ by omega⟩
      have hcx : katetovColorNat h x = katetovTargetIdx h x % 2 :=
        katetovColorNat_eq_mod_of_zero hm0 fun hc ↦ hlast hc.2.1
      by_cases hcond_hx :
          katetovComponentRep h (h x) ∈ Function.periodicPts h ∧
          katetovTargetIdx h (h x) + 1 =
            Function.minimalPeriod h (katetovComponentRep h (h x)) ∧
          katetovTargetIdx h (h x) % 2 = 0
      · rw [katetovColorNat_eq_two hm_hx0 hcond_hx, hcx]; omega
      · rw [katetovColorNat_eq_mod_of_zero hm_hx0 hcond_hx, hn_hx, hcx]; omega
  · have hper_hx : katetovComponentRep h (h x) ∉ Function.periodicPts h := hrep ▸ hper
    have hn_hx : katetovTargetIdx h (h x) = katetovTargetIdx h x + 1 :=
      katetovTargetIdx_eq_of_iterate_eq (katetovTargetIdx_spec h (h x))
        (by simpa only [hm_hx0, hrep, Function.iterate_zero_apply] using hhx_eq)
        fun hp ↦ (hper_hx hp).elim
    rw [katetovColorNat_eq_mod_of_zero hm_hx0 fun hc ↦ hper_hx hc.1,
      katetovColorNat_eq_mod_of_zero hm0 fun hc ↦ hper hc.1, hn_hx]
    omega

private lemma color_slice_inter_preimage_empty (h : α → α) (i : ℕ) :
    {x : α | h x ≠ x ∧ katetovColorNat h x = i} ∩
      h ⁻¹' {x : α | h x ≠ x ∧ katetovColorNat h x = i} = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hne, hc₁⟩, -, hc₂⟩
  exact katetovColorNat_apply_ne hne (hc₂.trans hc₁.symm)

/-- **Katětov's Functional-Graph $3$-Coloring Partition**: for every map $h : \alpha \to \alpha$,
the complement $\{x \in \alpha \mid h(x) \neq x\}$ of the fixed-point set is partitioned into
three pairwise disjoint sets $A_0, A_1, A_2$ satisfying $A_i \cap h^{-1}(A_i) = \emptyset$ for
$i \in \{0, 1, 2\}$. -/
theorem exists_three_disjoint_preimage_cover (h : α → α) :
    ∃ A₀ A₁ A₂ : Set α,
      A₀ ∪ A₁ ∪ A₂ = {x : α | h x ≠ x} ∧
      Disjoint A₀ A₁ ∧ Disjoint A₀ A₂ ∧ Disjoint A₁ A₂ ∧
      A₀ ∩ h ⁻¹' A₀ = ∅ ∧ A₁ ∩ h ⁻¹' A₁ = ∅ ∧ A₂ ∩ h ⁻¹' A₂ = ∅ := by
  let A : ℕ → Set α := fun i ↦ {x : α | h x ≠ x ∧ katetovColorNat h x = i}
  have hdisj : ∀ {i j : ℕ}, i ≠ j → Disjoint (A i) (A j) := fun hij ↦ by
    rw [Set.disjoint_left]
    rintro x ⟨_, hci⟩ ⟨_, hcj⟩
    exact hij (hci.symm.trans hcj)
  refine ⟨A 0, A 1, A 2, Set.Subset.antisymm ?_ fun x hx ↦ ?_,
    hdisj (by omega), hdisj (by omega), hdisj (by omega),
    color_slice_inter_preimage_empty h 0,
    color_slice_inter_preimage_empty h 1,
    color_slice_inter_preimage_empty h 2⟩
  · rintro x ((⟨hx, -⟩ | ⟨hx, -⟩) | ⟨hx, -⟩) <;> exact hx
  · have hlt : katetovColorNat h x < 3 := katetovColorNat_lt_three h x
    have hcases : katetovColorNat h x = 0 ∨ katetovColorNat h x = 1 ∨ katetovColorNat h x = 2 := by
      omega
    rcases hcases with h0 | h1 | h2
    · exact Or.inl (Or.inl ⟨hx, h0⟩)
    · exact Or.inl (Or.inr ⟨hx, h1⟩)
    · exact Or.inr ⟨hx, h2⟩

/-- **Katětov's Fixed-Point Theorem**: for any endomorphism $h : \alpha \to \alpha$ and any
ultrafilter $U$ on $\alpha$, `{x : α | h x = x} ∈ U` holds if and only if
`Ultrafilter.map h U = U`. -/
theorem fixedPoints_mem_iff_map_eq_self (h : α → α) (U : Ultrafilter α) :
    {x : α | h x = x} ∈ U ↔ Ultrafilter.map h U = U := by
  refine ⟨fun hfix ↦ ?_, fun hmap ↦ ?_⟩
  · apply Ultrafilter.coe_injective
    rw [Ultrafilter.coe_map]
    exact (Filter.map_congr hfix).trans Filter.map_id
  · rcases U.mem_or_compl_mem {x : α | h x = x} with hfix | hnofix
    · exact hfix
    · obtain ⟨A₀, A₁, A₂, hcov, -, -, -, h0, h1, h2⟩ := exists_three_disjoint_preimage_cover h
      have hunion : A₀ ∪ A₁ ∪ A₂ ∈ U := by
        refine Filter.mem_of_superset hnofix fun x hx ↦ ?_
        rw [hcov]
        simpa using hx
      have hdisj_notMem : ∀ {S : Set α}, S ∩ h ⁻¹' S = ∅ → S ∉ U := fun hS hSU ↦
        U.neBot.ne (Filter.empty_mem_iff_bot.mp
          (hS ▸ Filter.inter_mem hSU (Ultrafilter.mem_map.mp (hmap.symm ▸ hSU))))
      rcases Ultrafilter.union_mem_iff.mp hunion with h01 | hA2
      · rcases Ultrafilter.union_mem_iff.mp h01 with hA0 | hA1
        · exact (hdisj_notMem h0 hA0).elim
        · exact (hdisj_notMem h1 hA1).elim
      · exact (hdisj_notMem h2 hA2).elim

/-- **Katětov–Rudin–Keisler Antisymmetry Theorem**: for any ultrafilters $U$ on $\alpha$ and $V$
on $\beta$, $U \le_{\mathrm{RK}} V \wedge V \le_{\mathrm{RK}} U$ holds if and only if
$U \equiv_{\mathrm{RK}} V$. -/
theorem rudinKeislerLe_and_symm_iff_rudinKeislerEquiv
    {U : Ultrafilter α} {V : Ultrafilter β} :
    U.RudinKeislerLe V ∧ V.RudinKeislerLe U ↔ U.RudinKeislerEquiv V := by
  refine ⟨?_, fun h ↦ ⟨h.rudinKeislerLe, h.rudinKeislerLe_symm⟩⟩
  rintro ⟨⟨f, hmapf⟩, ⟨g, hmapg⟩⟩
  have hcomp : Ultrafilter.map (g ∘ f) V = V := by rw [← V.map_map f g, hmapf, hmapg]
  refine ⟨f, {y : β | (g ∘ f) y = y}, (fixedPoints_mem_iff_map_eq_self (g ∘ f) V).mpr hcomp,
    fun y₁ hy₁ y₂ hy₂ hEq ↦ hy₁.symm.trans ((congrArg g hEq).trans hy₂), hmapf⟩

/-- Left invariance of the Rudin–Keisler preorder under Rudin–Keisler equivalence. -/
lemma RudinKeislerEquiv.rudinKeislerLe_congr_left {U₁ : Ultrafilter α} {U₂ : Ultrafilter β}
    {V : Ultrafilter γ} (hU : U₁.RudinKeislerEquiv U₂) :
    U₁.RudinKeislerLe V ↔ U₂.RudinKeislerLe V :=
  ⟨fun h ↦ hU.rudinKeislerLe_symm.trans h, fun h ↦ hU.rudinKeislerLe.trans h⟩

/-- Right invariance of the Rudin–Keisler preorder under Rudin–Keisler equivalence. -/
lemma RudinKeislerEquiv.rudinKeislerLe_congr_right {U : Ultrafilter α} {V₁ : Ultrafilter β}
    {V₂ : Ultrafilter γ} (hV : V₁.RudinKeislerEquiv V₂) :
    U.RudinKeislerLe V₁ ↔ U.RudinKeislerLe V₂ :=
  ⟨fun h ↦ h.trans hV.rudinKeislerLe, fun h ↦ h.trans hV.rudinKeislerLe_symm⟩

/-- Pushforward characterization of Rudin–Keisler equivalence: for any map $f : \beta \to \alpha$
and ultrafilter $V$ on $\beta$, `Ultrafilter.map f V` is Rudin–Keisler equivalent to $V$ if and
only if $f$ is injective modulo $V$ (`(V : Filter β).IsInjMod f`). -/
theorem rudinKeislerEquiv_map_iff_isInjMod (f : β → α) (V : Ultrafilter β) :
    (Ultrafilter.map f V).RudinKeislerEquiv V ↔ (V : Filter β).IsInjMod f := by
  refine ⟨fun heq ↦ ?_, fun ⟨Y, hYV, hinj⟩ ↦ ⟨f, Y, hYV, hinj, rfl⟩⟩
  obtain ⟨g, hmapg⟩ := heq.rudinKeislerLe_symm
  have hcomp : Ultrafilter.map (g ∘ f) V = V := by rw [← V.map_map f g, hmapg]
  exact ⟨{y : β | (g ∘ f) y = y}, (fixedPoints_mem_iff_map_eq_self (g ∘ f) V).mpr hcomp,
    fun y₁ hy₁ y₂ hy₂ hEq ↦ hy₁.symm.trans ((congrArg g hEq).trans hy₂)⟩

/-- Strict Rudin–Keisler inequality $U <_{\mathrm{RK}} V$: $U$ is Rudin–Keisler reducible to $V$,
and $V$ is not Rudin–Keisler reducible to $U$. -/
@[expose] def RudinKeislerLt (U : Ultrafilter α) (V : Ultrafilter β) : Prop :=
  U.RudinKeislerLe V ∧ ¬ V.RudinKeislerLe U

/-- Definitional unfolding of `Ultrafilter.RudinKeislerLt`. -/
lemma rudinKeislerLt_def (U : Ultrafilter α) (V : Ultrafilter β) :
    U.RudinKeislerLt V = (U.RudinKeislerLe V ∧ ¬ V.RudinKeislerLe U) :=
  rfl

/-- Logical equivalence unfolding `Ultrafilter.RudinKeislerLt`. -/
@[simp, grind =]
lemma rudinKeislerLt_iff {U : Ultrafilter α} {V : Ultrafilter β} :
    U.RudinKeislerLt V ↔ U.RudinKeislerLe V ∧ ¬ V.RudinKeislerLe U :=
  Iff.rfl

/-- Strict Rudin–Keisler reduction $U <_{\mathrm{RK}} V$ holds if and only if
$U \le_{\mathrm{RK}} V$ and $\neg (U \equiv_{\mathrm{RK}} V)$. -/
theorem rudinKeislerLt_iff_le_and_not_equiv {U : Ultrafilter α} {V : Ultrafilter β} :
    U.RudinKeislerLt V ↔ U.RudinKeislerLe V ∧ ¬ U.RudinKeislerEquiv V := by
  rw [rudinKeislerLt_iff, ← rudinKeislerLe_and_symm_iff_rudinKeislerEquiv]
  tauto

/-- Strict Rudin–Keisler inequality implies Rudin–Keisler reducibility. -/
lemma RudinKeislerLt.rudinKeislerLe {U : Ultrafilter α} {V : Ultrafilter β}
    (h : U.RudinKeislerLt V) :
    U.RudinKeislerLe V :=
  h.1

/-- Strict Rudin–Keisler inequality excludes reverse Rudin–Keisler reducibility. -/
lemma RudinKeislerLt.not_rudinKeislerLe {U : Ultrafilter α} {V : Ultrafilter β}
    (h : U.RudinKeislerLt V) :
    ¬ V.RudinKeislerLe U :=
  h.2

/-- Strict Rudin–Keisler inequality excludes Rudin–Keisler equivalence. -/
lemma RudinKeislerLt.not_rudinKeislerEquiv {U : Ultrafilter α} {V : Ultrafilter β}
    (h : U.RudinKeislerLt V) :
    ¬ U.RudinKeislerEquiv V :=
  (rudinKeislerLt_iff_le_and_not_equiv.mp h).2

/-- Irreflexivity of strict Rudin–Keisler inequality $U <_{\mathrm{RK}} U$. -/
lemma rudinKeislerLt_irrefl (U : Ultrafilter α) : ¬ U.RudinKeislerLt U :=
  fun h ↦ h.2 (rudinKeislerLe_refl U)

/-- Asymmetry of strict Rudin–Keisler inequality: $U <_{\mathrm{RK}} V$ implies
$\neg (V <_{\mathrm{RK}} U)$. -/
lemma RudinKeislerLt.asymm {U : Ultrafilter α} {V : Ultrafilter β}
    (h : U.RudinKeislerLt V) :
    ¬ V.RudinKeislerLt U :=
  fun h' ↦ h.2 h'.1

/-- Mixed transitivity of $<_{\mathrm{RK}}$ and $\le_{\mathrm{RK}}$: if $U <_{\mathrm{RK}} V$ and
$V \le_{\mathrm{RK}} W$, then $U <_{\mathrm{RK}} W$. -/
lemma RudinKeislerLt.trans_le {U : Ultrafilter α} {V : Ultrafilter β} {W : Ultrafilter γ}
    (hUV : U.RudinKeislerLt V) (hVW : V.RudinKeislerLe W) :
    U.RudinKeislerLt W :=
  ⟨hUV.1.trans hVW, fun hWU ↦ hUV.2 (hVW.trans hWU)⟩

/-- Mixed transitivity of $\le_{\mathrm{RK}}$ and $<_{\mathrm{RK}}$: if $U \le_{\mathrm{RK}} V$ and
$V <_{\mathrm{RK}} W$, then $U <_{\mathrm{RK}} W$. -/
lemma RudinKeislerLe.trans_lt {U : Ultrafilter α} {V : Ultrafilter β} {W : Ultrafilter γ}
    (hUV : U.RudinKeislerLe V) (hVW : V.RudinKeislerLt W) :
    U.RudinKeislerLt W :=
  ⟨hUV.trans hVW.1, fun hWU ↦ hVW.2 (hWU.trans hUV)⟩

/-- Transitivity of strict Rudin–Keisler inequality on ultrafilters. -/
lemma RudinKeislerLt.trans {U : Ultrafilter α} {V : Ultrafilter β} {W : Ultrafilter γ}
    (hUV : U.RudinKeislerLt V) (hVW : V.RudinKeislerLt W) :
    U.RudinKeislerLt W :=
  hUV.trans_le hVW.1

/-- Left invariance of strict Rudin–Keisler inequality under Rudin–Keisler equivalence. -/
lemma RudinKeislerEquiv.rudinKeislerLt_congr_left {U₁ : Ultrafilter α} {U₂ : Ultrafilter β}
    {V : Ultrafilter γ} (hU : U₁.RudinKeislerEquiv U₂) :
    U₁.RudinKeislerLt V ↔ U₂.RudinKeislerLt V :=
  ⟨fun h ↦ hU.rudinKeislerLe_symm.trans_lt h, fun h ↦ hU.rudinKeislerLe.trans_lt h⟩

/-- Right invariance of strict Rudin–Keisler inequality under Rudin–Keisler equivalence. -/
lemma RudinKeislerEquiv.rudinKeislerLt_congr_right {U : Ultrafilter α} {V₁ : Ultrafilter β}
    {V₂ : Ultrafilter γ} (hV : V₁.RudinKeislerEquiv V₂) :
    U.RudinKeislerLt V₁ ↔ U.RudinKeislerLt V₂ :=
  ⟨fun h ↦ h.trans_le hV.rudinKeislerLe, fun h ↦ h.trans_le hV.rudinKeislerLe_symm⟩

/-- Pushforward characterization of strict Rudin–Keisler reduction: for $f : \beta \to \alpha$
and ultrafilter $V$ on $\beta$, `Ultrafilter.map f V` is strictly Rudin–Keisler below $V$ if and
only if $f$ is not injective modulo $V$ (`¬ (V : Filter β).IsInjMod f`). -/
theorem rudinKeislerLt_map_iff_not_isInjMod (f : β → α) (V : Ultrafilter β) :
    (Ultrafilter.map f V).RudinKeislerLt V ↔ ¬ (V : Filter β).IsInjMod f := by
  rw [rudinKeislerLt_iff_le_and_not_equiv, rudinKeislerEquiv_map_iff_isInjMod]
  exact and_iff_right (rudinKeislerLe_map f V)

/-- Positive non-vacuity witness for `RudinKeislerLt`: `pure 0` is strictly Rudin–Keisler below
`Filter.hyperfilter ℕ`. -/
theorem rudinKeislerLt_pure_hyperfilter_nat :
    (pure 0 : Ultrafilter ℕ).RudinKeislerLt (Filter.hyperfilter ℕ) :=
  ⟨rudinKeislerLe_pure_hyperfilter_nat, not_rudinKeislerLe_hyperfilter_pure_nat⟩

/-- Negative non-tautology witness for `RudinKeislerLt`: `pure 0` is not strictly Rudin–Keisler
below `pure 1` on $\mathbb{N}$. -/
theorem not_rudinKeislerLt_pure_zero_one :
    ¬ (pure 0 : Ultrafilter ℕ).RudinKeislerLt (pure 1 : Ultrafilter ℕ) :=
  fun h ↦ h.not_rudinKeislerEquiv rudinKeislerEquiv_pure_zero_one

end Ultrafilter

end RudinKeislerPreorderAndKatetov

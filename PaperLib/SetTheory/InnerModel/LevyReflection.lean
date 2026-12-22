module

public import PaperLib.SetTheory.InnerModel.Defs
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Ordinal.Topology

/-!
# Continuous Cumulative Filtrations and the Montague–Lévy Reflection Principle

Continuous cumulative set filtrations of ZFC classes and the Montague–Lévy reflection principle in
full class generality, specialized to $(V_\alpha)_{\alpha \in \mathrm{On}}$ and class rank slices
$M_\alpha = M \cap V_\alpha$:
1. **Order-topological club sets of ordinals (`Ordinal.isClosed_iff_dirSupClosed`,
   `Ordinal.isClub_iff_isClosed_and_not_bddAbove`)**: equivalence of `IsClosed` and `DirSupClosed`
   on `Ordinal.{u}`, characterization of `IsClub` as `IsClosed s ∧ ¬ BddAbove s`, and negative
   witnesses.
2. **Continuous cumulative filtrations (`ZFClass.IsCumulativeFiltration`)**: monotone limit-
   continuous hierarchies exhausting `M : ZFClass.{u}`, finite-set/tuple stage bounds, bounded and
   indexed supremum continuity, and sharpness of limit continuity.
3. **Reflecting stages and Tarski–Vaught witness closure (`ZFClass.ReflectsFormula`,
   `ZFClass.HereditarilyReflects`, `ZFClass.ReflectsFormulas`)**: single-formula, hereditary, and
   finite-list reflection along `W ⊆ M`, quantifier-free and $\Delta_0$ reflection, non-tautology
   witnesses, and exact universal-subformula witness characterizations.
4. **Montague–Lévy reflection and clubness**: limit reflecting stages above any ordinal, reflection
   with parameter tuples and restriction of class-parameterized formulas `Formula (M ⊕ Fin n)`, and
   clubness (`IsClosed`, `¬ BddAbove`, `IsClub`) of reflecting stages.
5. **Canonical filtrations on $V$ and rank slices $M_\alpha = M \cap V_\alpha$**:
   `ZFClass.isCumulativeFiltration_vonNeumann`, `ZFClass.rankSlice`,
   `ZFClass.isCumulativeFiltration_rankSlice`, transitivity of `rankSlice M α` for transitive `M`,
   and club reflection corollaries.

## Main declarations

* `Ordinal.isClosed_iff_dirSupClosed`, `Ordinal.isClub_iff_isClosed_and_not_bddAbove`,
  `Ordinal.not_isClub_singleton`, `Ordinal.exists_nonempty_isClosed_not_isClub`.
* `ZFClass.IsCumulativeFiltration`, `ZFClass.IsCumulativeFiltration.coe_subset`,
  `ZFClass.IsCumulativeFiltration.exists_mem`, `ZFClass.IsCumulativeFiltration.exists_tuple_mem`,
  `ZFClass.IsCumulativeFiltration.coe_csSup_eq_biUnion`,
  `ZFClass.IsCumulativeFiltration.iSup_eq_iUnion`,
  `ZFClass.exists_monotone_iUnion_eq_not_isCumulativeFiltration`.
* `ZFClass.ReflectsFormula`, `ZFClass.HereditarilyReflects`, `ZFClass.ReflectsFormulas`,
  `ZFClass.HereditarilyReflects.reflectsFormula`, `ZFClass.allSubformulas`,
  `ZFClass.hereditarilyReflects_iff_forall_allSubformulas`,
  `ZFClass.reflectsFormulas_iff_forall_allSubformulas`, `ZFClass.exists_not_reflectsFormula`.
* `ZFClass.IsCumulativeFiltration.exists_isSuccLimit_gt_reflectsFormulas`,
  `ZFClass.IsCumulativeFiltration.exists_gt_reflectsFormula`,
  `ZFClass.IsCumulativeFiltration.exists_gt_realize_iff_of_params`,
  `ZFClass.IsCumulativeFiltration.exists_gt_restrict_formula_reflects`,
  `ZFClass.IsCumulativeFiltration.isClosed_reflectsFormulas`,
  `ZFClass.IsCumulativeFiltration.not_bddAbove_reflectsFormulas`,
  `ZFClass.IsCumulativeFiltration.isClub_reflectsFormulas`,
  `ZFClass.IsCumulativeFiltration.csSup_mem_reflectsFormulas`.
* `ZFClass.isCumulativeFiltration_vonNeumann`,
  `ZFClass.exists_isSuccLimit_gt_reflectsFormulas_vonNeumann`,
  `ZFClass.isClub_reflectsFormulas_vonNeumann`, `ZFClass.rankSlice`, `ZFClass.mem_rankSlice_iff`,
  `ZFClass.coe_rankSlice`, `ZFClass.IsTransitiveClass.isTransitive_rankSlice`,
  `ZFClass.isCumulativeFiltration_rankSlice`,
  `ZFClass.exists_isSuccLimit_gt_reflectsFormulas_rankSlice`,
  `ZFClass.isClub_reflectsFormulas_rankSlice`.
-/

@[expose] public section

universe u v

/-! ### Order-topological characterization of club subsets of `Ordinal` -/

namespace Ordinal

/-- On `Ordinal.{u}`, order-topological closure `IsClosed` coincides with `DirSupClosed`. -/
theorem isClosed_iff_dirSupClosed {s : Set Ordinal.{u}} : IsClosed s ↔ DirSupClosed s := by
  refine ⟨fun hs d hds hd_ne _ a ha ↦ ?_, fun hs ↦ isClosed_iff_iSup.mpr fun hι f hf ↦ ?_⟩
  · have : Small.{u} d := bddAbove_iff_small.mp ⟨a, ha.1⟩
    have : Nonempty d := hd_ne.to_subtype
    refine (mem_iff_iSup_of_isClosed hs).mpr ⟨Shrink.{u} d, (equivShrink d).symm.nonempty,
      Subtype.val ∘ (equivShrink d).symm, fun i ↦ hds ((equivShrink d).symm i).property, ?_⟩
    rw [← ha.sSup_eq, sSup_eq_iSup']
    exact (equivShrink d).symm.iSup_comp (g := Subtype.val)
  · exact hs (Set.range_subset_iff.mpr hf) (Set.range_nonempty f)
      (isChain_of_trichotomous _).directedOn (isLUB_ciSup bddAbove_of_small)

/-- A subset of `Ordinal.{u}` satisfies `IsClub` iff it is closed and not bounded above. -/
theorem isClub_iff_isClosed_and_not_bddAbove {s : Set Ordinal.{u}} :
    IsClub s ↔ IsClosed s ∧ ¬ BddAbove s := by
  rw [isClub_iff, isClosed_iff_dirSupClosed, not_bddAbove_iff_isCofinal]

/-- No singleton subset of `Ordinal.{u}` is a club set. -/
theorem not_isClub_singleton (a : Ordinal.{u}) : ¬ IsClub ({a} : Set Ordinal.{u}) := fun h ↦
  (isClub_iff_isClosed_and_not_bddAbove.mp h).2 (bddAbove_singleton (a := a))

/-- Non-tautology witness: `{0}` is a nonempty closed set of ordinals that is not a club. -/
theorem exists_nonempty_isClosed_not_isClub :
    ∃ s : Set Ordinal.{u}, s.Nonempty ∧ IsClosed s ∧ ¬ IsClub s :=
  ⟨{0}, Set.singleton_nonempty 0, isClosed_singleton, not_isClub_singleton 0⟩

end Ordinal

/-! ### Continuous cumulative filtrations of ZFC classes -/

namespace ZFClass

/-- An ordinal-indexed family `W : Ordinal.{u} → ZFSet.{u}` is a *continuous cumulative filtration*
of `M : ZFClass.{u}` if `W` is monotone, continuous at successor-limit ordinals, and exhausts `M`.
-/
def IsCumulativeFiltration (W : Ordinal.{u} → ZFSet.{u}) (M : ZFClass.{u}) : Prop :=
  Monotone W ∧
    (∀ ⦃o : Ordinal.{u}⦄, Order.IsSuccLimit o → W o = ZFSet.iUnion fun a : Set.Iio o ↦ W a.val) ∧
    (⋃ α : Ordinal.{u}, (W α : ZFClass.{u})) = M

theorem isCumulativeFiltration_def (W : Ordinal.{u} → ZFSet.{u}) (M : ZFClass.{u}) :
    IsCumulativeFiltration W M = (Monotone W ∧
      (∀ ⦃o : Ordinal.{u}⦄, Order.IsSuccLimit o → W o = ZFSet.iUnion fun a : Set.Iio o ↦ W a.val) ∧
      (⋃ α : Ordinal.{u}, (W α : ZFClass.{u})) = M) := rfl

@[grind =] theorem isCumulativeFiltration_iff {W : Ordinal.{u} → ZFSet.{u}} {M : ZFClass.{u}} :
    IsCumulativeFiltration W M ↔ Monotone W ∧
      (∀ ⦃o : Ordinal.{u}⦄, Order.IsSuccLimit o → W o = ZFSet.iUnion fun a : Set.Iio o ↦ W a.val) ∧
      (⋃ α : Ordinal.{u}, (W α : ZFClass.{u})) = M := Iff.rfl

section CumulativeFiltrationAPI

variable {W : Ordinal.{u} → ZFSet.{u}} {M : ZFClass.{u}}

/-- Monotonicity projection of `ZFClass.IsCumulativeFiltration`. -/
theorem IsCumulativeFiltration.monotone (hW : IsCumulativeFiltration W M) : Monotone W := hW.1

/-- If `α ≤ β`, then `W α ⊆ W β` along any cumulative filtration. -/
theorem IsCumulativeFiltration.subset_of_le (hW : IsCumulativeFiltration W M)
    {α β : Ordinal.{u}} (hαβ : α ≤ β) : W α ⊆ W β := hW.monotone hαβ

/-- Class-coercion monotonicity of `ZFClass.IsCumulativeFiltration`. -/
theorem IsCumulativeFiltration.coe_subset_coe_of_le (hW : IsCumulativeFiltration W M)
    {α β : Ordinal.{u}} (hαβ : α ≤ β) : (W α : ZFClass.{u}) ⊆ W β := hW.subset_of_le hαβ

/-- Limit-ordinal continuity projection of `ZFClass.IsCumulativeFiltration`. -/
theorem IsCumulativeFiltration.eq_iUnion_of_isSuccLimit (hW : IsCumulativeFiltration W M)
    {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) :
    W o = ZFSet.iUnion fun a : Set.Iio o ↦ W a.val := hW.2.1 ho

/-- Membership in `W o` at a limit ordinal `o` holds iff membership holds at some stage `< o`. -/
theorem IsCumulativeFiltration.mem_of_isSuccLimit_iff (hW : IsCumulativeFiltration W M)
    {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) {x : ZFSet.{u}} :
    x ∈ W o ↔ ∃ a < o, x ∈ W a := by
  rw [hW.eq_iUnion_of_isSuccLimit ho, ZFSet.mem_iUnion]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.val, a.property, ha⟩, fun ⟨a, hao, ha⟩ ↦ ⟨⟨a, hao⟩, ha⟩⟩

/-- Exhaustion projection of `ZFClass.IsCumulativeFiltration`. -/
theorem IsCumulativeFiltration.iUnion_eq (hW : IsCumulativeFiltration W M) :
    (⋃ α : Ordinal.{u}, (W α : ZFClass.{u})) = M := hW.2.2

/-- Every stage `W α` of a cumulative filtration of `M` is a subclass of `M`. -/
theorem IsCumulativeFiltration.coe_subset (hW : IsCumulativeFiltration W M) (α : Ordinal.{u}) :
    (W α : ZFClass.{u}) ⊆ M :=
  hW.iUnion_eq ▸ Set.subset_iUnion (fun β : Ordinal.{u} ↦ (W β : ZFClass.{u})) α

/-- Every element of `W α` belongs to the ambient class `M`. -/
theorem IsCumulativeFiltration.mem_class (hW : IsCumulativeFiltration W M)
    {α : Ordinal.{u}} {x : ZFSet.{u}} (hx : x ∈ W α) : x ∈ M := hW.coe_subset α hx

/-- Every element of `M` appears in `W α` for some ordinal `α`. -/
theorem IsCumulativeFiltration.exists_mem (hW : IsCumulativeFiltration W M)
    {x : ZFSet.{u}} (hx : x ∈ M) : ∃ α : Ordinal.{u}, x ∈ W α := by
  rw [← hW.iUnion_eq, Set.mem_iUnion] at hx; exact hx

/-- Membership in `M` is equivalent to membership in some stage `W α`. -/
theorem IsCumulativeFiltration.mem_iff_exists_mem (hW : IsCumulativeFiltration W M)
    {x : ZFSet.{u}} : x ∈ M ↔ ∃ α : Ordinal.{u}, x ∈ W α :=
  ⟨hW.exists_mem, fun ⟨_, hx⟩ ↦ hW.mem_class hx⟩

/-- Any finite subset `s` of `M` is contained in `W α` for some ordinal `α ≥ β`. -/
theorem IsCumulativeFiltration.exists_finset_subset (hW : IsCumulativeFiltration W M)
    (s : Finset ZFSet.{u}) (hs : (s : Set ZFSet.{u}) ⊆ M) (β : Ordinal.{u}) :
    ∃ α ≥ β, ∀ x ∈ s, x ∈ W α := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨β, le_rfl, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
  | insert y s _ ih =>
    obtain ⟨α₁, hβα₁, hs₁⟩ := ih (Set.Subset.trans (Finset.coe_subset.mpr (s.subset_insert y)) hs)
    obtain ⟨α₂, hy₂⟩ := hW.exists_mem (hs (Finset.mem_insert_self y s))
    refine ⟨max α₁ α₂, hβα₁.trans (le_max_left _ _), fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hW.subset_of_le (le_max_right _ _) hy₂
    · exact hW.subset_of_le (le_max_left _ _) (hs₁ x hxs)

/-- Any finite tuple `ps : Fin m → M` lies in `W α` for some ordinal `α ≥ β`. -/
theorem IsCumulativeFiltration.exists_tuple_mem (hW : IsCumulativeFiltration W M)
    {m : ℕ} (ps : Fin m → M) (β : Ordinal.{u}) :
    ∃ α ≥ β, ∀ i : Fin m, (ps i).val ∈ W α := by
  induction m with
  | zero => exact ⟨β, le_rfl, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨α₁, hβα₁, h₁⟩ := ih (ps ∘ Fin.castSucc)
    obtain ⟨α₂, h₂⟩ := hW.exists_mem (ps (Fin.last m)).property
    refine ⟨max α₁ α₂, hβα₁.trans (le_max_left _ _), Fin.lastCases ?_ fun i ↦ ?_⟩
    · exact hW.subset_of_le (le_max_right _ _) h₂
    · exact hW.subset_of_le (le_max_left _ _) (h₁ i)

private lemma isSuccLimit_csSup_of_notMem {S : Set Ordinal.{u}}
    (hS_ne : S.Nonempty) (hS_bdd : BddAbove S) (hnot : sSup S ∉ S) :
    Order.IsSuccLimit (sSup S) := by
  rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
  refine ⟨fun h0 ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hS_ne
    have ha0 : a = 0 := le_antisymm ((le_csSup hS_bdd ha).trans_eq h0) zero_le
    exact hnot (h0.symm ▸ ha0 ▸ ha)
  · obtain ⟨a, haS, hba⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hb
    exact ⟨a, hba, (le_csSup hS_bdd haS).lt_of_ne fun heq ↦ hnot (heq ▸ haS)⟩

/-- Continuity of a cumulative filtration at `sSup S` for any nonempty bounded `S ⊆ Ordinal.{u}`. -/
theorem IsCumulativeFiltration.coe_csSup_eq_biUnion (hW : IsCumulativeFiltration W M)
    {S : Set Ordinal.{u}} (hS_ne : S.Nonempty) (hS_bdd : BddAbove S) :
    (W (sSup S) : ZFClass.{u}) = ⋃ α ∈ S, (W α : ZFClass.{u}) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun α hα ↦
    hW.coe_subset_coe_of_le (le_csSup hS_bdd hα))
  by_cases hmem : sSup S ∈ S
  · exact Set.mem_iUnion₂.mpr ⟨sSup S, hmem, hx⟩
  · obtain ⟨b, hbo, hxb⟩ :=
      (hW.mem_of_isSuccLimit_iff (isSuccLimit_csSup_of_notMem hS_ne hS_bdd hmem)).mp hx
    obtain ⟨α, hαS, hbα⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hbo
    exact Set.mem_iUnion₂.mpr ⟨α, hαS, hW.subset_of_le hbα.le hxb⟩

/-- Continuity of a cumulative filtration along any nonempty small-indexed supremum of ordinals. -/
theorem IsCumulativeFiltration.iSup_eq_iUnion (hW : IsCumulativeFiltration W M)
    {ι : Type v} [Small.{u} ι] [Nonempty ι] (f : ι → Ordinal.{u}) :
    W (⨆ i, f i) = ZFSet.iUnion fun i : ι ↦ W (f i) := by
  ext x
  have hcsup := Set.ext_iff.mp
    (hW.coe_csSup_eq_biUnion (Set.range_nonempty f) Ordinal.bddAbove_of_small) x
  rw [sSup_range] at hcsup
  simp only [SetLike.mem_coe, Set.mem_iUnion, ZFSet.mem_iUnion] at hcsup ⊢
  exact ⟨fun hx ↦ let ⟨_, ⟨i, rfl⟩, hxi⟩ := hcsup.mp hx; ⟨i, hxi⟩,
    fun ⟨i, hxi⟩ ↦ hcsup.mpr ⟨f i, ⟨i, rfl⟩, hxi⟩⟩

/-- Membership in `W (⨆ i, f i)` for a nonempty small index type `ι`. -/
theorem IsCumulativeFiltration.mem_iSup_iff (hW : IsCumulativeFiltration W M)
    {ι : Type v} [Small.{u} ι] [Nonempty ι] {f : ι → Ordinal.{u}} {x : ZFSet.{u}} :
    x ∈ W (⨆ i, f i) ↔ ∃ i : ι, x ∈ W (f i) := by
  rw [hW.iSup_eq_iUnion f, ZFSet.mem_iUnion]

/-- Every finite tuple in `W (⨆ i, f i)` already lies in `W (f i)` for a single index `i : ι`. -/
theorem IsCumulativeFiltration.exists_index_of_tuple_mem_iSup (hW : IsCumulativeFiltration W M)
    {ι : Type v} [Small.{u} ι] [Nonempty ι] (f : ι → Ordinal.{u})
    {n : ℕ} (xs : Fin n → (W (⨆ i, f i) : ZFClass.{u})) :
    ∃ i : ι, ∀ k : Fin n, (xs k).val ∈ W (f i) := by
  induction n with
  | zero => obtain ⟨i₀⟩ := ‹Nonempty ι›; exact ⟨i₀, fun k ↦ k.elim0⟩
  | succ n ih =>
    obtain ⟨i₁, hi₁⟩ := ih (xs ∘ Fin.castSucc)
    obtain ⟨i₂, hi₂⟩ := (hW.mem_iSup_iff).mp (xs (Fin.last n)).property
    rcases le_total (f i₁) (f i₂) with hle | hle
    · exact ⟨i₂, Fin.lastCases hi₂ fun k ↦ hW.subset_of_le hle (hi₁ k)⟩
    · exact ⟨i₁, Fin.lastCases (hW.subset_of_le hle hi₂) hi₁⟩

/-- Non-tautology witness: the constant empty hierarchy is not a cumulative filtration of `univ`. -/
theorem not_isCumulativeFiltration_const_empty_univ :
    ¬ IsCumulativeFiltration (fun _ : Ordinal.{u} ↦ (∅ : ZFSet.{u})) (Set.univ : ZFClass.{u}) := by
  intro h
  obtain ⟨_, hmem⟩ := h.exists_mem (trivial : (∅ : ZFSet.{u}) ∈ (Set.univ : ZFClass.{u}))
  exact ZFSet.notMem_empty ∅ hmem

/-- Sharpness of limit continuity: there exists a monotone family of sets exhausting `Set.univ` that
fails limit continuity at `ω` and is therefore not a cumulative filtration. -/
theorem exists_monotone_iUnion_eq_not_isCumulativeFiltration :
    ∃ W : Ordinal.{u} → ZFSet.{u},
      Monotone W ∧ (⋃ α : Ordinal.{u}, (W α : ZFClass.{u})) = Set.univ ∧
        ¬ IsCumulativeFiltration W Set.univ := by
  classical
  let W : Ordinal.{u} → ZFSet.{u} :=
    fun α ↦ if α < Ordinal.omega0 then ∅ else ZFSet.vonNeumann α
  refine ⟨W, fun α β hαβ ↦ ?_, Set.eq_univ_of_forall fun x ↦ ?_, fun hW ↦ ?_⟩
  · dsimp only [W]; split_ifs with hα hβ hβ
    · exact ZFSet.empty_subset _
    · exact ZFSet.empty_subset _
    · exact absurd (hαβ.trans_lt hβ) hα
    · exact ZFSet.vonNeumann_subset_of_le hαβ
  · let γ : Ordinal.{u} := max Ordinal.omega0 (Order.succ x.rank)
    refine Set.mem_iUnion.mpr ⟨γ, ?_⟩
    have hnot : ¬ γ < Ordinal.omega0 := not_lt.mpr (le_max_left _ _)
    change x ∈ if γ < Ordinal.omega0 then ∅ else ZFSet.vonNeumann γ
    simp only [hnot, ↓reduceIte, ZFSet.mem_vonNeumann]
    exact (Order.lt_succ x.rank).trans_le (le_max_right _ _)
  · have hlim := hW.eq_iUnion_of_isSuccLimit Ordinal.isSuccLimit_omega0
    have hempty : (∅ : ZFSet.{u}) ∈ W Ordinal.omega0 := by
      change (∅ : ZFSet.{u}) ∈
        if Ordinal.omega0 < Ordinal.omega0 then ∅ else ZFSet.vonNeumann Ordinal.omega0
      simp only [lt_irrefl, ↓reduceIte, ZFSet.mem_vonNeumann, ZFSet.rank_empty, Ordinal.omega0_pos]
    rw [hlim, ZFSet.mem_iUnion] at hempty
    obtain ⟨⟨a, ha⟩, hmem⟩ := hempty
    have ha' : a < Ordinal.omega0 := ha
    change (∅ : ZFSet.{u}) ∈ if a < Ordinal.omega0 then ∅ else ZFSet.vonNeumann a at hmem
    simp only [ha', ↓reduceIte] at hmem
    exact ZFSet.notMem_empty ∅ hmem

end CumulativeFiltrationAPI

/-! ### Reflecting stages and the Tarski–Vaught witness criterion -/

section Reflection

open FirstOrder FirstOrder.Language

/-- Given `hWM : W ⊆ M` and `φ : BoundedFormula Empty n`, `ReflectsFormula φ hWM` asserts that
`(W, ∈)` and `(M, ∈)` agree on `φ` at every `n`-tuple `xs : Fin n → W`. -/
def ReflectsFormula {n : ℕ} (φ : Language.set.BoundedFormula Empty n)
    {W M : ZFClass.{u}} (hWM : W ⊆ M) : Prop :=
  ∀ xs : Fin n → W, φ.Realize default xs ↔ φ.Realize default (Set.inclusion hWM ∘ xs)

theorem reflectsFormula_def {n : ℕ} (φ : Language.set.BoundedFormula Empty n)
    {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    ReflectsFormula φ hWM =
      ∀ xs : Fin n → W, φ.Realize default xs ↔ φ.Realize default (Set.inclusion hWM ∘ xs) := rfl

@[grind =] theorem reflectsFormula_iff {n : ℕ} {φ : Language.set.BoundedFormula Empty n}
    {W M : ZFClass.{u}} {hWM : W ⊆ M} :
    ReflectsFormula φ hWM ↔
      ∀ xs : Fin n → W, φ.Realize default xs ↔ φ.Realize default (Set.inclusion hWM ∘ xs) :=
  Iff.rfl

/-- For parameter-free bounded formulas (`α = Empty`), `ReflectsFormula` coincides with
`ZFClass.IsAbsolute`. -/
theorem reflectsFormula_iff_isAbsolute {n : ℕ} {φ : Language.set.BoundedFormula Empty n}
    {W M : ZFClass.{u}} {hWM : W ⊆ M} : ReflectsFormula φ hWM ↔ IsAbsolute φ hWM := by
  rw [reflectsFormula_iff, isAbsolute_def]
  refine ⟨fun h v xs ↦ ?_, fun h xs ↦ ?_⟩
  · rw [Subsingleton.elim v default, Subsingleton.elim (Set.inclusion hWM ∘ default) default]
    exact h xs
  · simpa [Subsingleton.elim (Set.inclusion hWM ∘ default) default] using h default xs

/-- Pointwise realization equivalence projection of `ZFClass.ReflectsFormula`. -/
theorem ReflectsFormula.realize_iff {n : ℕ} {φ : Language.set.BoundedFormula Empty n}
    {W M : ZFClass.{u}} {hWM : W ⊆ M} (h : ReflectsFormula φ hWM) (xs : Fin n → W) :
    φ.Realize default xs ↔ φ.Realize default (Set.inclusion hWM ∘ xs) := h xs

@[simp] theorem reflectsFormula_refl {n : ℕ} (φ : Language.set.BoundedFormula Empty n)
    (M : ZFClass.{u}) : ReflectsFormula φ (Set.Subset.rfl : M ⊆ M) := fun _ ↦ Iff.rfl

@[simp] theorem reflectsFormula_falsum {n : ℕ} {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    ReflectsFormula (.falsum : Language.set.BoundedFormula Empty n) hWM := fun _ ↦ Iff.rfl

@[simp] theorem reflectsFormula_bot {n : ℕ} {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    ReflectsFormula (⊥ : Language.set.BoundedFormula Empty n) hWM := fun _ ↦ Iff.rfl

@[simp] theorem reflectsFormula_equal {n : ℕ} (t₁ t₂ : Language.set.Term (Empty ⊕ Fin n))
    {W M : ZFClass.{u}} (hWM : W ⊆ M) : ReflectsFormula (.equal t₁ t₂) hWM := fun xs ↦ by
  simp only [BoundedFormula.Realize, ← Subsingleton.elim (Set.inclusion hWM ∘ default) default,
    ← Sum.comp_elim, realize_term_inclusion, (Set.inclusion_injective hWM).eq_iff]

@[simp] theorem reflectsFormula_bdEqual {n : ℕ} (t₁ t₂ : Language.set.Term (Empty ⊕ Fin n))
    {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    ReflectsFormula (t₁.bdEqual t₂) hWM := reflectsFormula_equal t₁ t₂ hWM

@[simp] theorem reflectsFormula_rel {n l : ℕ} (R : Language.set.Relations l)
    (ts : Fin l → Language.set.Term (Empty ⊕ Fin n)) {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    ReflectsFormula (.rel R ts) hWM := fun xs ↦ by
  cases R
  simp only [BoundedFormula.Realize, relMap_memSymb,
    ← Subsingleton.elim (Set.inclusion hWM ∘ default) default, ← Sum.comp_elim,
    realize_term_inclusion]

@[simp] theorem reflectsFormula_bdMem {n : ℕ} (t₁ t₂ : Language.set.Term (Empty ⊕ Fin n))
    {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    ReflectsFormula (t₁.bdMem t₂) hWM := reflectsFormula_rel _ _ hWM

/-- Reflection is preserved under implication when both operands are reflected. -/
theorem ReflectsFormula.imp {n : ℕ} {φ₁ φ₂ : Language.set.BoundedFormula Empty n}
    {W M : ZFClass.{u}} {hWM : W ⊆ M}
    (h₁ : ReflectsFormula φ₁ hWM) (h₂ : ReflectsFormula φ₂ hWM) :
    ReflectsFormula (φ₁.imp φ₂) hWM := fun xs ↦ by
  simp only [BoundedFormula.realize_imp, h₁ xs, h₂ xs]

/-- Reflection is preserved under negation. -/
theorem ReflectsFormula.not {n : ℕ} {φ : Language.set.BoundedFormula Empty n}
    {W M : ZFClass.{u}} {hWM : W ⊆ M} (h : ReflectsFormula φ hWM) :
    ReflectsFormula φ.not hWM := h.imp (reflectsFormula_bot hWM)

@[simp] theorem reflectsFormula_top {n : ℕ} {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    ReflectsFormula (⊤ : Language.set.BoundedFormula Empty n) hWM :=
  (reflectsFormula_bot hWM).not

/-- Reflection is preserved under conjunction `⊓` when both operands are reflected. -/
theorem ReflectsFormula.inf {n : ℕ} {φ₁ φ₂ : Language.set.BoundedFormula Empty n}
    {W M : ZFClass.{u}} {hWM : W ⊆ M}
    (h₁ : ReflectsFormula φ₁ hWM) (h₂ : ReflectsFormula φ₂ hWM) :
    ReflectsFormula (φ₁ ⊓ φ₂) hWM := (h₁.imp h₂.not).not

/-- Reflection is preserved under disjunction `⊔` when both operands are reflected. -/
theorem ReflectsFormula.sup {n : ℕ} {φ₁ φ₂ : Language.set.BoundedFormula Empty n}
    {W M : ZFClass.{u}} {hWM : W ⊆ M}
    (h₁ : ReflectsFormula φ₁ hWM) (h₂ : ReflectsFormula φ₂ hWM) :
    ReflectsFormula (φ₁ ⊔ φ₂) hWM := h₁.not.imp h₂

/-- Reflection is preserved under bi-implication `BoundedFormula.iff`. -/
theorem ReflectsFormula.iff {n : ℕ} {φ₁ φ₂ : Language.set.BoundedFormula Empty n}
    {W M : ZFClass.{u}} {hWM : W ⊆ M}
    (h₁ : ReflectsFormula φ₁ hWM) (h₂ : ReflectsFormula φ₂ hWM) :
    ReflectsFormula (φ₁.iff φ₂) hWM := (h₁.imp h₂).inf (h₂.imp h₁)

/-- Every quantifier-free bounded $\mathcal{L}_{\in}$-formula is reflected along any `W ⊆ M`. -/
theorem _root_.FirstOrder.Language.BoundedFormula.IsQF.reflectsFormula {n : ℕ}
    {φ : Language.set.BoundedFormula Empty n} (hφ : φ.IsQF)
    {W M : ZFClass.{u}} (hWM : W ⊆ M) : ReflectsFormula φ hWM := by
  induction hφ with
  | falsum => exact reflectsFormula_falsum hWM
  | of_isAtomic ha =>
    rcases ha with ⟨t₁, t₂⟩ | ⟨R, ts⟩
    · exact reflectsFormula_equal t₁ t₂ hWM
    · exact reflectsFormula_rel R ts hWM
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

/-- Every $\Delta_0$ bounded $\mathcal{L}_{\in}$-formula is reflected along any end-extension. -/
theorem _root_.FirstOrder.Language.BoundedFormula.IsDelta0.reflectsFormula_of_isEndExtension
    {n : ℕ} {φ : Language.set.BoundedFormula Empty n} (hφ : φ.IsDelta0)
    {W M : ZFClass.{u}} (hend : IsEndExtension W M) : ReflectsFormula φ hend.subset :=
  reflectsFormula_iff_isAbsolute.mpr (hφ.isAbsolute_of_isEndExtension hend)

/-- `HereditarilyReflects φ hWM` asserts recursively on syntax that `W ⊆ M` reflects `φ` together
with all of its syntactic subformulas. -/
def HereditarilyReflects : ∀ {n : ℕ}, Language.set.BoundedFormula Empty n →
    ∀ {W M : ZFClass.{u}}, W ⊆ M → Prop
  | n, .falsum, _, _, hWM => ReflectsFormula (⊥ : Language.set.BoundedFormula Empty n) hWM
  | _, .equal t₁ t₂, _, _, hWM => ReflectsFormula (t₁.bdEqual t₂) hWM
  | _, .rel R ts, _, _, hWM => ReflectsFormula (.rel R ts) hWM
  | _, .imp φ₁ φ₂, _, _, hWM =>
      ReflectsFormula (φ₁.imp φ₂) hWM ∧ HereditarilyReflects φ₁ hWM ∧ HereditarilyReflects φ₂ hWM
  | _, .all ψ, _, _, hWM => ReflectsFormula ψ.all hWM ∧ HereditarilyReflects ψ hWM

theorem hereditarilyReflects_falsum_def {n : ℕ} {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    HereditarilyReflects (.falsum : Language.set.BoundedFormula Empty n) hWM =
      ReflectsFormula (⊥ : Language.set.BoundedFormula Empty n) hWM := rfl

theorem hereditarilyReflects_equal_def {n : ℕ} (t₁ t₂ : Language.set.Term (Empty ⊕ Fin n))
    {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    HereditarilyReflects (.equal t₁ t₂) hWM = ReflectsFormula (t₁.bdEqual t₂) hWM := rfl

theorem hereditarilyReflects_rel_def {n l : ℕ} (R : Language.set.Relations l)
    (ts : Fin l → Language.set.Term (Empty ⊕ Fin n)) {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    HereditarilyReflects (.rel R ts) hWM = ReflectsFormula (.rel R ts) hWM := rfl

theorem hereditarilyReflects_imp_def {n : ℕ} (φ₁ φ₂ : Language.set.BoundedFormula Empty n)
    {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    HereditarilyReflects (φ₁.imp φ₂) hWM = (ReflectsFormula (φ₁.imp φ₂) hWM ∧
      HereditarilyReflects φ₁ hWM ∧ HereditarilyReflects φ₂ hWM) := rfl

theorem hereditarilyReflects_all_def {n : ℕ} (ψ : Language.set.BoundedFormula Empty (n + 1))
    {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    HereditarilyReflects ψ.all hWM = (ReflectsFormula ψ.all hWM ∧ HereditarilyReflects ψ hWM) :=
  rfl

@[simp] theorem hereditarilyReflects_falsum {n : ℕ} {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    HereditarilyReflects (.falsum : Language.set.BoundedFormula Empty n) hWM :=
  reflectsFormula_bot hWM

@[simp] theorem hereditarilyReflects_bot {n : ℕ} {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    HereditarilyReflects (⊥ : Language.set.BoundedFormula Empty n) hWM := reflectsFormula_bot hWM

@[simp] theorem hereditarilyReflects_equal {n : ℕ} (t₁ t₂ : Language.set.Term (Empty ⊕ Fin n))
    {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    HereditarilyReflects (.equal t₁ t₂) hWM := reflectsFormula_bdEqual t₁ t₂ hWM

@[simp] theorem hereditarilyReflects_bdEqual {n : ℕ} (t₁ t₂ : Language.set.Term (Empty ⊕ Fin n))
    {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    HereditarilyReflects (t₁.bdEqual t₂) hWM := reflectsFormula_bdEqual t₁ t₂ hWM

@[simp] theorem hereditarilyReflects_rel {n l : ℕ} (R : Language.set.Relations l)
    (ts : Fin l → Language.set.Term (Empty ⊕ Fin n)) {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    HereditarilyReflects (.rel R ts) hWM := reflectsFormula_rel R ts hWM

@[simp] theorem hereditarilyReflects_bdMem {n : ℕ} (t₁ t₂ : Language.set.Term (Empty ⊕ Fin n))
    {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    HereditarilyReflects (t₁.bdMem t₂) hWM := reflectsFormula_bdMem t₁ t₂ hWM

/-- Hereditary reflection of `φ` implies top-level reflection `ReflectsFormula φ hWM`. -/
theorem HereditarilyReflects.reflectsFormula {n : ℕ} {φ : Language.set.BoundedFormula Empty n}
    {W M : ZFClass.{u}} {hWM : W ⊆ M} (h : HereditarilyReflects φ hWM) : ReflectsFormula φ hWM := by
  cases φ with
  | falsum | equal _ _ | rel _ _ => exact h
  | imp _ _ | all _ => exact h.1

@[simp] theorem hereditarilyReflects_imp_iff {n : ℕ} {φ₁ φ₂ : Language.set.BoundedFormula Empty n}
    {W M : ZFClass.{u}} {hWM : W ⊆ M} :
    HereditarilyReflects (φ₁.imp φ₂) hWM ↔
      HereditarilyReflects φ₁ hWM ∧ HereditarilyReflects φ₂ hWM :=
  ⟨fun h ↦ h.2, fun ⟨h₁, h₂⟩ ↦ ⟨h₁.reflectsFormula.imp h₂.reflectsFormula, h₁, h₂⟩⟩

@[simp] theorem hereditarilyReflects_all_iff {n : ℕ}
    {ψ : Language.set.BoundedFormula Empty (n + 1)} {W M : ZFClass.{u}} {hWM : W ⊆ M} :
    HereditarilyReflects ψ.all hWM ↔ ReflectsFormula ψ.all hWM ∧ HereditarilyReflects ψ hWM :=
  Iff.rfl

@[simp] theorem hereditarilyReflects_refl {n : ℕ} (φ : Language.set.BoundedFormula Empty n)
    (M : ZFClass.{u}) : HereditarilyReflects φ (Set.Subset.rfl : M ⊆ M) := by
  induction φ with
  | falsum | equal _ _ | rel _ _ => simp
  | imp _ _ ih₁ ih₂ => exact hereditarilyReflects_imp_iff.mpr ⟨ih₁, ih₂⟩
  | all ψ ih => exact ⟨reflectsFormula_refl ψ.all M, ih⟩

/-- `ReflectsFormulas Φ hWM` asserts that `W ⊆ M` hereditarily reflects every formula in `Φ`. -/
def ReflectsFormulas (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n))
    {W M : ZFClass.{u}} (hWM : W ⊆ M) : Prop := ∀ p ∈ Φ, HereditarilyReflects p.2 hWM

theorem reflectsFormulas_def (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n))
    {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    ReflectsFormulas Φ hWM = ∀ p ∈ Φ, HereditarilyReflects p.2 hWM := rfl

@[grind =] theorem reflectsFormulas_iff {Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)}
    {W M : ZFClass.{u}} {hWM : W ⊆ M} :
    ReflectsFormulas Φ hWM ↔ ∀ p ∈ Φ, HereditarilyReflects p.2 hWM := Iff.rfl

@[simp] theorem reflectsFormulas_nil {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    ReflectsFormulas [] hWM := fun _ hp ↦ (List.not_mem_nil hp).elim

@[simp] theorem reflectsFormulas_cons (p : Σ n : ℕ, Language.set.BoundedFormula Empty n)
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    ReflectsFormulas (p :: Φ) hWM ↔ HereditarilyReflects p.2 hWM ∧ ReflectsFormulas Φ hWM :=
  List.forall_mem_cons

@[simp] theorem reflectsFormulas_append
    (Φ₁ Φ₂ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n))
    {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    ReflectsFormulas (Φ₁ ++ Φ₂) hWM ↔ ReflectsFormulas Φ₁ hWM ∧ ReflectsFormulas Φ₂ hWM :=
  List.forall_mem_append

/-- Reflecting a singleton formula list `[p]` is equivalent to hereditarily reflecting `p.2`. -/
theorem reflectsFormulas_singleton (p : Σ n : ℕ, Language.set.BoundedFormula Empty n)
    {W M : ZFClass.{u}} (hWM : W ⊆ M) :
    ReflectsFormulas [p] hWM ↔ HereditarilyReflects p.2 hWM := by simp

@[simp] theorem reflectsFormulas_refl (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n))
    (M : ZFClass.{u}) : ReflectsFormulas Φ (Set.Subset.rfl : M ⊆ M) :=
  fun p _ ↦ hereditarilyReflects_refl p.2 M

/-- Universal subformula bodies `⟨k, ψ⟩` (representing `ψ.all`) occurring inside `φ`. -/
def allSubformulas : ∀ {n : ℕ}, Language.set.BoundedFormula Empty n →
    List (Σ k : ℕ, Language.set.BoundedFormula Empty (k + 1))
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => []
  | _, .imp φ₁ φ₂ => allSubformulas φ₁ ++ allSubformulas φ₂
  | k, .all ψ => ⟨k, ψ⟩ :: allSubformulas ψ

@[simp] theorem allSubformulas_falsum {n : ℕ} :
    allSubformulas (.falsum : Language.set.BoundedFormula Empty n) = [] := rfl

@[simp] theorem allSubformulas_bot {n : ℕ} :
    allSubformulas (⊥ : Language.set.BoundedFormula Empty n) = [] := rfl

@[simp] theorem allSubformulas_equal {n : ℕ} (t₁ t₂ : Language.set.Term (Empty ⊕ Fin n)) :
    allSubformulas (.equal t₁ t₂) = [] := rfl

@[simp] theorem allSubformulas_rel {n l : ℕ} (R : Language.set.Relations l)
    (ts : Fin l → Language.set.Term (Empty ⊕ Fin n)) : allSubformulas (.rel R ts) = [] := rfl

@[simp] theorem allSubformulas_imp {n : ℕ} (φ₁ φ₂ : Language.set.BoundedFormula Empty n) :
    allSubformulas (φ₁.imp φ₂) = allSubformulas φ₁ ++ allSubformulas φ₂ := rfl

@[simp] theorem allSubformulas_all {n : ℕ} (ψ : Language.set.BoundedFormula Empty (n + 1)) :
    allSubformulas ψ.all = ⟨n, ψ⟩ :: allSubformulas ψ := rfl

/-- **Tarski–Vaught witness criterion for `HereditarilyReflects`**: `W ⊆ M` hereditarily reflects
`φ` iff counterexamples in `M` to universal subformulas of `φ` have counterexamples in `W`. -/
theorem hereditarilyReflects_iff_forall_allSubformulas {n : ℕ}
    {φ : Language.set.BoundedFormula Empty n} {W M : ZFClass.{u}} {hWM : W ⊆ M} :
    HereditarilyReflects φ hWM ↔
      ∀ q ∈ allSubformulas φ, ∀ xs : Fin q.1 → W,
        (∃ b : M, ¬ q.2.Realize default (Fin.snoc (Set.inclusion hWM ∘ xs) b)) →
          ∃ a : W, ¬ q.2.Realize default
            (Fin.snoc (Set.inclusion hWM ∘ xs) (Set.inclusion hWM a)) := by
  induction φ with
  | falsum | equal _ _ | rel _ _ => simp
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [hereditarilyReflects_imp_iff, allSubformulas_imp, List.forall_mem_append, ih₁, ih₂]
  | @all k ψ ih =>
    rw [hereditarilyReflects_all_iff, allSubformulas_all, List.forall_mem_cons, ← ih]
    refine ⟨fun ⟨hall, hψ⟩ ↦ ⟨fun xs ⟨b, hb⟩ ↦ ?_, hψ⟩, fun ⟨htv, hψ⟩ ↦ ⟨fun xs ↦ ?_, hψ⟩⟩
    · have hnotW : ¬ ψ.all.Realize default xs := mt (hall xs).mp fun h ↦ hb (h b)
      rw [BoundedFormula.realize_all, not_forall] at hnotW; obtain ⟨a, ha⟩ := hnotW
      refine ⟨a, fun haM ↦ ha ((hψ.reflectsFormula (Fin.snoc xs a)).mpr ?_)⟩
      rwa [Fin.comp_snoc]
    · rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
      refine ⟨fun hW_all ↦ ?_, fun hM_all a ↦ ?_⟩
      · by_contra hnotM; rw [not_forall] at hnotM; obtain ⟨a, ha⟩ := htv xs hnotM
        have haM := (hψ.reflectsFormula (Fin.snoc xs a)).mp (hW_all a)
        rw [Fin.comp_snoc] at haM; exact ha haM
      · refine (hψ.reflectsFormula (Fin.snoc xs a)).mpr ?_
        rw [Fin.comp_snoc]; exact hM_all (Set.inclusion hWM a)

/-- **Tarski–Vaught witness criterion for `ReflectsFormulas`**. -/
theorem reflectsFormulas_iff_forall_allSubformulas
    {Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)} {W M : ZFClass.{u}} {hWM : W ⊆ M} :
    ReflectsFormulas Φ hWM ↔
      ∀ p ∈ Φ, ∀ q ∈ allSubformulas p.2, ∀ xs : Fin q.1 → W,
        (∃ b : M, ¬ q.2.Realize default (Fin.snoc (Set.inclusion hWM ∘ xs) b)) →
          ∃ a : W, ¬ q.2.Realize default
            (Fin.snoc (Set.inclusion hWM ∘ xs) (Set.inclusion hWM a)) :=
  forall₂_congr fun _ _ ↦ hereditarilyReflects_iff_forall_allSubformulas

/-- Non-tautology witness: $W = \{\emptyset\} \subseteq V$ does not reflect $\exists v_1,\, v_0
\dot{\in} v_1$ in `Set.univ`. -/
theorem exists_not_reflectsFormula :
    let W : ZFSet.{u} := {∅}
    let φ : Language.set.BoundedFormula Empty 1 := ((&0).bdMem (&1)).ex
    ∃ hWM : (W : ZFClass.{u}) ⊆ Set.univ,
      W.Nonempty ∧ W.IsTransitive ∧ ¬ ReflectsFormula φ hWM ∧ ¬ HereditarilyReflects φ hWM := by
  let W : ZFSet.{u} := {∅}
  let φ : Language.set.BoundedFormula Empty 1 := ((&0).bdMem (&1)).ex
  let hWM : (W : ZFClass.{u}) ⊆ Set.univ := Set.subset_univ _
  let x₀ : (W : ZFClass.{u}) := ⟨∅, ZFSet.mem_singleton.mpr rfl⟩
  have hnot : ¬ ReflectsFormula φ hWM := fun hrefl ↦ by
    have hM : φ.Realize default (Set.inclusion hWM ∘ ![x₀]) := by
      simp only [φ, BoundedFormula.realize_ex, Term.realize_bdMem, relMap_memSymb,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨{∅}, trivial⟩, ZFSet.mem_singleton.mpr rfl⟩
    have hW : φ.Realize default ![x₀] := (hrefl ![x₀]).mpr hM
    simp only [φ, BoundedFormula.realize_ex, Term.realize_bdMem, relMap_memSymb,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hW
    obtain ⟨⟨y, hy⟩, hy_mem⟩ := hW
    rw [SetLike.mem_coe, ZFSet.mem_singleton] at hy; subst hy; exact ZFSet.notMem_empty ∅ hy_mem
  exact ⟨hWM, ZFSet.singleton_nonempty ∅, ZFSet.isTransitive_singleton_empty, hnot,
    fun hh ↦ hnot hh.reflectsFormula⟩

end Reflection

/-! ### The Montague–Lévy reflection theorem and clubness of reflecting stages -/

section LevyReflection

open FirstOrder FirstOrder.Language

variable {W : Ordinal.{u} → ZFSet.{u}} {M : ZFClass.{u}}

private def witnessSet (hW : IsCumulativeFiltration W M) {k : ℕ}
    (ψ : Language.set.BoundedFormula Empty (k + 1)) (xs : Fin k → M) : Set Ordinal.{u} :=
  {γ : Ordinal.{u} | (∃ b : M, ¬ ψ.Realize default (Fin.snoc xs b)) →
    ∃ a : (W γ : ZFClass.{u}),
      ¬ ψ.Realize default (Fin.snoc xs (Set.inclusion (hW.coe_subset γ) a))}

private lemma witnessSet_nonempty (hW : IsCumulativeFiltration W M) {k : ℕ}
    (ψ : Language.set.BoundedFormula Empty (k + 1)) (xs : Fin k → M) :
    (witnessSet hW ψ xs).Nonempty := by
  by_cases h : ∃ b : M, ¬ ψ.Realize default (Fin.snoc xs b)
  · obtain ⟨b, hb⟩ := h; obtain ⟨γ₀, hγ₀⟩ := hW.exists_mem b.property
    exact ⟨γ₀, fun _ ↦ ⟨⟨b.val, hγ₀⟩, hb⟩⟩
  · exact ⟨0, fun h' ↦ (h h').elim⟩

private noncomputable def witnessStage (hW : IsCumulativeFiltration W M) {k : ℕ}
    (ψ : Language.set.BoundedFormula Empty (k + 1)) (xs : Fin k → M) : Ordinal.{u} :=
  sInf (witnessSet hW ψ xs)

private lemma witnessStage_spec (hW : IsCumulativeFiltration W M) {k : ℕ}
    (ψ : Language.set.BoundedFormula Empty (k + 1)) (xs : Fin k → M)
    (hb : ∃ b : M, ¬ ψ.Realize default (Fin.snoc xs b)) :
    ∃ a : (W (witnessStage hW ψ xs) : ZFClass.{u}),
      ¬ ψ.Realize default (Fin.snoc xs (Set.inclusion (hW.coe_subset _) a)) :=
  csInf_mem (witnessSet_nonempty hW ψ xs) hb

private noncomputable def stepOne (hW : IsCumulativeFiltration W M)
    (q : Σ k : ℕ, Language.set.BoundedFormula Empty (k + 1)) (ξ : Ordinal.{u}) : Ordinal.{u} :=
  ⨆ xs : Fin q.1 → (W ξ : ZFClass.{u}), witnessStage hW q.2 (Set.inclusion (hW.coe_subset ξ) ∘ xs)

private lemma witnessStage_le_stepOne (hW : IsCumulativeFiltration W M)
    (q : Σ k : ℕ, Language.set.BoundedFormula Empty (k + 1)) (ξ : Ordinal.{u})
    (xs : Fin q.1 → (W ξ : ZFClass.{u})) :
    witnessStage hW q.2 (Set.inclusion (hW.coe_subset ξ) ∘ xs) ≤ stepOne hW q ξ := by
  have : Small.{u} (W ξ : ZFClass.{u}) := ZFSet.small_coe (W ξ)
  have : Small.{u} (Fin q.1 → (W ξ : ZFClass.{u})) := inferInstance
  exact le_ciSup Ordinal.bddAbove_of_small xs

private noncomputable def stepList (hW : IsCumulativeFiltration W M) :
    List (Σ k : ℕ, Language.set.BoundedFormula Empty (k + 1)) → Ordinal.{u} → Ordinal.{u}
  | [], ξ => ξ + 1
  | q :: qs, ξ => max (stepOne hW q ξ) (stepList hW qs ξ)

private lemma lt_stepList (hW : IsCumulativeFiltration W M)
    (Ψ : List (Σ k : ℕ, Language.set.BoundedFormula Empty (k + 1))) (ξ : Ordinal.{u}) :
    ξ < stepList hW Ψ ξ := by
  induction Ψ with
  | nil => exact Order.lt_succ ξ
  | cons _ _ ih => exact ih.trans_le (le_max_right _ _)

private lemma stepOne_le_stepList_of_mem (hW : IsCumulativeFiltration W M)
    {q : Σ k : ℕ, Language.set.BoundedFormula Empty (k + 1)}
    {Ψ : List (Σ k : ℕ, Language.set.BoundedFormula Empty (k + 1))}
    (hq : q ∈ Ψ) (ξ : Ordinal.{u}) : stepOne hW q ξ ≤ stepList hW Ψ ξ := by
  induction Ψ with
  | nil => exact (List.not_mem_nil hq).elim
  | cons _ _ ih =>
    exact (List.mem_cons.mp hq).elim (fun h ↦ h ▸ le_max_left _ _)
      fun h ↦ (ih h).trans (le_max_right _ _)

private lemma isSuccLimit_iSup_nat_of_strictMono {ξ : ℕ → Ordinal.{u}} (hξ : StrictMono ξ) :
    Order.IsSuccLimit (⨆ m : ℕ, ξ m) := by
  have hbdd : BddAbove (Set.range ξ) := Ordinal.bddAbove_of_small
  rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
  refine ⟨(zero_le.trans_lt ((hξ Nat.zero_lt_one).trans_le (le_ciSup hbdd 1))).ne', fun b hb ↦ ?_⟩
  obtain ⟨m, hm⟩ := (lt_ciSup_iff hbdd).mp hb
  exact ⟨ξ m, hm, (hξ (Nat.lt_succ_self m)).trans_le (le_ciSup hbdd (m + 1))⟩

/-- **Montague–Lévy Reflection Theorem (Finite-List Limit Form)**: for any continuous cumulative
filtration `W` of `M`, finite list `Φ` of bounded $\mathcal{L}_{\in}$-formulas, and `β : Ordinal`,
there exists a successor-limit ordinal `α > β` such that `W α` reflects `Φ` in `M`. -/
theorem IsCumulativeFiltration.exists_isSuccLimit_gt_reflectsFormulas
    (hW : IsCumulativeFiltration W M)
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) (β : Ordinal.{u}) :
    ∃ α > β, Order.IsSuccLimit α ∧ ReflectsFormulas Φ (hW.coe_subset α) := by
  let Ψ := Φ.flatMap fun p ↦ allSubformulas p.2
  let ξ : ℕ → Ordinal.{u} := fun m ↦ (stepList hW Ψ)^[m] (β + 1)
  have hξ_strict : StrictMono ξ := strictMono_nat_of_lt_succ fun m ↦ by
    simpa only [ξ, Function.iterate_succ_apply'] using lt_stepList hW Ψ (ξ m)
  have hbdd : BddAbove (Set.range ξ) := Ordinal.bddAbove_of_small
  let α : Ordinal.{u} := ⨆ m : ℕ, ξ m
  refine ⟨α, (Order.lt_succ β).trans_le (le_ciSup hbdd 0),
    isSuccLimit_iSup_nat_of_strictMono hξ_strict,
    reflectsFormulas_iff_forall_allSubformulas.mpr fun p hp q hq xs hb ↦ ?_⟩
  obtain ⟨m, hm⟩ := hW.exists_index_of_tuple_mem_iSup ξ xs
  let xs_m : Fin q.1 → (W (ξ m) : ZFClass.{u}) := fun i ↦ ⟨(xs i).val, hm i⟩
  have hxs_eq : Set.inclusion (hW.coe_subset (ξ m)) ∘ xs_m =
      Set.inclusion (hW.coe_subset α) ∘ xs := funext fun _ ↦ rfl
  obtain ⟨a_γ, ha_γ⟩ := witnessStage_spec hW q.2 (Set.inclusion (hW.coe_subset (ξ m)) ∘ xs_m)
    (hxs_eq.symm ▸ hb)
  have hγ_le_next :
      witnessStage hW q.2 (Set.inclusion (hW.coe_subset (ξ m)) ∘ xs_m) ≤ ξ (m + 1) := by
    simpa only [ξ, Function.iterate_succ_apply'] using (witnessStage_le_stepOne hW q (ξ m)
      xs_m).trans (stepOne_le_stepList_of_mem hW (List.mem_flatMap.mpr ⟨p, hp, hq⟩) (ξ m))
  refine ⟨⟨a_γ.val, hW.subset_of_le (hγ_le_next.trans (le_ciSup hbdd (m + 1))) a_γ.property⟩, ?_⟩
  simpa only [← hxs_eq] using ha_γ

/-- **Montague–Lévy Reflection (Single-Formula Hereditary Limit Form)**. -/
theorem IsCumulativeFiltration.exists_isSuccLimit_gt_hereditarilyReflects
    (hW : IsCumulativeFiltration W M) {n : ℕ}
    (φ : Language.set.BoundedFormula Empty n) (β : Ordinal.{u}) :
    ∃ α > β, Order.IsSuccLimit α ∧ HereditarilyReflects φ (hW.coe_subset α) := by
  obtain ⟨α, hβα, hlim, hrefl⟩ := hW.exists_isSuccLimit_gt_reflectsFormulas [⟨n, φ⟩] β
  exact ⟨α, hβα, hlim, (reflectsFormulas_singleton ⟨n, φ⟩ (hW.coe_subset α)).mp hrefl⟩

/-- **Montague–Lévy Reflection (Single-Formula Form)**. -/
theorem IsCumulativeFiltration.exists_gt_reflectsFormula (hW : IsCumulativeFiltration W M) {n : ℕ}
    (φ : Language.set.BoundedFormula Empty n) (β : Ordinal.{u}) :
    ∃ α > β, Order.IsSuccLimit α ∧ ReflectsFormula φ (hW.coe_subset α) := by
  obtain ⟨α, hβα, hlim, hh⟩ := hW.exists_isSuccLimit_gt_hereditarilyReflects φ β
  exact ⟨α, hβα, hlim, hh.reflectsFormula⟩

private lemma realize_relabel_inr_append {m n : ℕ} {N : Type*} [Language.set.Structure N]
    (φ : Language.set.BoundedFormula (Fin m) n) (ps : Fin m → N) (xs : Fin n → N) :
    (φ.relabel (Sum.inr : Fin m → Empty ⊕ Fin m)).Realize default (Fin.append ps xs) ↔
      φ.Realize ps xs := by
  rw [BoundedFormula.realize_relabel]
  have hleft : (Sum.elim default (Fin.append ps xs ∘ Fin.castAdd n) ∘
      (Sum.inr : Fin m → Empty ⊕ Fin m)) = ps := funext fun i ↦ Fin.append_left ps xs i
  have hright : Fin.append ps xs ∘ Fin.natAdd m = xs := funext fun i ↦ Fin.append_right ps xs i
  rw [hleft, hright]

/-- **Parameterized Montague–Lévy Reflection for Finite Parameter Tuples**: given
`φ : BoundedFormula (Fin m) n`, `ps : Fin m → M`, and `β : Ordinal.{u}`, there exist a limit
ordinal `α > β` and lifted parameters `ps' : Fin m → W α` such that `W α` reflects `φ[ps', ·]`. -/
theorem IsCumulativeFiltration.exists_gt_realize_iff_of_params
    (hW : IsCumulativeFiltration W M) {m n : ℕ}
    (φ : Language.set.BoundedFormula (Fin m) n) (ps : Fin m → M) (β : Ordinal.{u}) :
    ∃ α > β, Order.IsSuccLimit α ∧ ∃ ps' : Fin m → (W α : ZFClass.{u}),
      (∀ i, (ps' i).val = (ps i).val) ∧ ∀ xs : Fin n → (W α : ZFClass.{u}),
        φ.Realize ps' xs ↔ φ.Realize ps (Set.inclusion (hW.coe_subset α) ∘ xs) := by
  obtain ⟨β', hββ', hps⟩ := hW.exists_tuple_mem ps β
  obtain ⟨α, hβ'α, hlim, hrefl⟩ :=
    hW.exists_gt_reflectsFormula (φ.relabel (Sum.inr : Fin m → Empty ⊕ Fin m)) β'
  let ps' : Fin m → (W α : ZFClass.{u}) := fun i ↦ ⟨(ps i).val, hW.subset_of_le hβ'α.le (hps i)⟩
  refine ⟨α, hββ'.trans_lt hβ'α, hlim, ps', fun _ ↦ rfl, fun xs ↦ ?_⟩
  rw [← realize_relabel_inr_append φ ps' xs, hrefl (Fin.append ps' xs)]
  have happ : Set.inclusion (hW.coe_subset α) ∘ Fin.append ps' xs =
      Fin.append ps (Set.inclusion (hW.coe_subset α) ∘ xs) :=
    funext (Fin.addCases (fun i ↦ by simp only [Function.comp_apply, Fin.append_left]; rfl)
      fun j ↦ by simp only [Function.comp_apply, Fin.append_right])
  rw [happ, realize_relabel_inr_append]

private lemma realize_relabel_id_formula {m n : ℕ} {N : Type*} [Language.set.Structure N]
    (ψ₀ : Language.set.Formula (Fin m ⊕ Fin n)) (us : Fin m → N) (vs : Fin n → N) :
    (BoundedFormula.relabel id ψ₀).Realize us (vs ∘ Fin.cast (Nat.add_zero n)) ↔
      Formula.Realize ψ₀ (Sum.elim us vs) := by
  rw [Formula.Realize, BoundedFormula.realize_relabel]
  have hcast : ((vs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.castAdd 0) = vs :=
    funext fun _ ↦ congrArg vs (Fin.ext rfl)
  rw [hcast, Subsingleton.elim ((vs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.natAdd n) default]; rfl

/-- **Parameterized Montague–Lévy Reflection for Class-Parameterized Formulas**: any formula
`φ : Formula (M ⊕ Fin n)` restricts to a set-stage formula `φ_α : Formula (W α ⊕ Fin n)` at a
limit ordinal `α > β` reflecting `φ` over `M` at all `xs : Fin n → W α`. -/
theorem IsCumulativeFiltration.exists_gt_restrict_formula_reflects
    (hW : IsCumulativeFiltration W M) {n : ℕ}
    (φ : Language.set.Formula (M ⊕ Fin n)) (β : Ordinal.{u}) :
    ∃ α > β, Order.IsSuccLimit α ∧
      ∃ φ_α : Language.set.Formula ((W α : ZFClass.{u}) ⊕ Fin n),
        ∀ xs : Fin n → (W α : ZFClass.{u}),
          φ_α.Realize (Sum.elim id xs) ↔
            φ.Realize (Sum.elim id (Set.inclusion (hW.coe_subset α) ∘ xs)) := by
  classical
  let P : Finset M := φ.freeVarFinset.biUnion (Sum.elim singleton fun _ ↦ ∅)
  let e : Fin P.card ≃ P := P.equivFin.symm
  let ps : Fin P.card → M := fun i ↦ (e i).val
  let f : φ.freeVarFinset → Fin P.card ⊕ Fin n := fun z ↦ match hz : z.val with
    | Sum.inl p => Sum.inl (e.symm ⟨p, Finset.mem_biUnion.mpr ⟨z.val, z.property, by simp [hz]⟩⟩)
    | Sum.inr j => Sum.inr j
  let ψ₀ : Language.set.Formula (Fin P.card ⊕ Fin n) := φ.restrictFreeVar f
  obtain ⟨α, hβα, hlim, ps', _, hrefl⟩ :=
    hW.exists_gt_realize_iff_of_params (BoundedFormula.relabel id ψ₀) ps β
  refine ⟨α, hβα, hlim, Formula.relabel (Sum.map ps' id) ψ₀, fun xs ↦ ?_⟩
  rw [Formula.realize_relabel, show Sum.elim id xs ∘ Sum.map ps' id = Sum.elim ps' xs by
    ext (_ | _) <;> rfl, ← realize_relabel_id_formula ψ₀ ps' xs,
    hrefl (xs ∘ Fin.cast (Nat.add_zero n))]
  have hcomp : Set.inclusion (hW.coe_subset α) ∘ xs ∘ Fin.cast (Nat.add_zero n) =
      (Set.inclusion (hW.coe_subset α) ∘ xs) ∘ Fin.cast (Nat.add_zero n) := rfl
  rw [hcomp, realize_relabel_id_formula]
  refine BoundedFormula.realize_restrictFreeVar
    (Sum.elim id (Set.inclusion (hW.coe_subset α) ∘ xs)) fun z ↦ ?_
  rcases z with ⟨p | j, hz⟩
  · simp only [f, Sum.elim_inl, id_eq, ps]; exact congrArg Subtype.val (e.apply_symm_apply _)
  · rfl

/-- **Order-Topological Closure of Reflecting Stages** in `Ordinal.{u}`. -/
theorem IsCumulativeFiltration.isClosed_reflectsFormulas (hW : IsCumulativeFiltration W M)
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) :
    IsClosed {α : Ordinal.{u} | ReflectsFormulas Φ (hW.coe_subset α)} := by
  refine Ordinal.isClosed_iff_iSup.mpr fun hι f hf ↦ ?_
  let o : Ordinal.{u} := ⨆ i, f i
  have hbdd : BddAbove (Set.range f) := Ordinal.bddAbove_of_small
  refine reflectsFormulas_iff_forall_allSubformulas.mpr fun p hp q hq xs hb ↦ ?_
  obtain ⟨i, hi⟩ := hW.exists_index_of_tuple_mem_iSup f xs
  let xs_i : Fin q.1 → (W (f i) : ZFClass.{u}) := fun k ↦ ⟨(xs k).val, hi k⟩
  have hxs_eq : Set.inclusion (hW.coe_subset (f i)) ∘ xs_i =
      Set.inclusion (hW.coe_subset o) ∘ xs := funext fun _ ↦ rfl
  obtain ⟨a_i, ha_i⟩ := (reflectsFormulas_iff_forall_allSubformulas.mp (hf i)) p hp q hq xs_i
    (hxs_eq.symm ▸ hb)
  exact ⟨⟨a_i.val, hW.subset_of_le (le_ciSup hbdd i) a_i.property⟩, hxs_eq ▸ ha_i⟩

/-- Directed-supremum closure of the set of reflecting stages. -/
theorem IsCumulativeFiltration.dirSupClosed_reflectsFormulas (hW : IsCumulativeFiltration W M)
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) :
    DirSupClosed {α : Ordinal.{u} | ReflectsFormulas Φ (hW.coe_subset α)} :=
  Ordinal.isClosed_iff_dirSupClosed.mp (hW.isClosed_reflectsFormulas Φ)

/-- Unboundedness (`¬ BddAbove`) of the set of reflecting stages in `Ordinal.{u}`. -/
theorem IsCumulativeFiltration.not_bddAbove_reflectsFormulas (hW : IsCumulativeFiltration W M)
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) :
    ¬ BddAbove {α : Ordinal.{u} | ReflectsFormulas Φ (hW.coe_subset α)} := by
  rintro ⟨β, hβ⟩
  obtain ⟨α, hβα, _, hrefl⟩ := hW.exists_isSuccLimit_gt_reflectsFormulas Φ β
  exact hβα.not_ge (hβ hrefl)

/-- **Clubness of Reflecting Stages**: reflecting stages of `Φ` form a club in `Ordinal.{u}`. -/
theorem IsCumulativeFiltration.isClub_reflectsFormulas (hW : IsCumulativeFiltration W M)
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) :
    IsClub {α : Ordinal.{u} | ReflectsFormulas Φ (hW.coe_subset α)} :=
  Ordinal.isClub_iff_isClosed_and_not_bddAbove.mpr
    ⟨hW.isClosed_reflectsFormulas Φ, hW.not_bddAbove_reflectsFormulas Φ⟩

/-- Any nonempty bounded set `S` of `Φ`-reflecting stages has a `Φ`-reflecting supremum `sSup S`. -/
theorem IsCumulativeFiltration.csSup_mem_reflectsFormulas (hW : IsCumulativeFiltration W M)
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) {S : Set Ordinal.{u}}
    (hS : S ⊆ {α : Ordinal.{u} | ReflectsFormulas Φ (hW.coe_subset α)})
    (hS_ne : S.Nonempty) (hS_bdd : BddAbove S) :
    ReflectsFormulas Φ (hW.coe_subset (sSup S)) :=
  (hW.isClub_reflectsFormulas Φ).csSup_mem hS hS_ne hS_bdd

/-- Clubness of reflecting stages for a single bounded $\mathcal{L}_{\in}$-formula. -/
theorem IsCumulativeFiltration.isClub_hereditarilyReflects (hW : IsCumulativeFiltration W M)
    {n : ℕ} (φ : Language.set.BoundedFormula Empty n) :
    IsClub {α : Ordinal.{u} | HereditarilyReflects φ (hW.coe_subset α)} := by
  have heq : {α : Ordinal.{u} | HereditarilyReflects φ (hW.coe_subset α)} =
      {α : Ordinal.{u} | ReflectsFormulas [⟨n, φ⟩] (hW.coe_subset α)} := by ext α; simp
  exact heq ▸ hW.isClub_reflectsFormulas [⟨n, φ⟩]

end LevyReflection

/-! ### Canonical filtrations on $V$ and on class rank slices $M_\alpha = M \cap V_\alpha$ -/

section CanonicalFiltrations

open FirstOrder FirstOrder.Language

/-- `ZFSet.vonNeumann` is a continuous cumulative filtration of `Set.univ : ZFClass.{u}`. -/
theorem isCumulativeFiltration_vonNeumann :
    IsCumulativeFiltration ZFSet.vonNeumann (Set.univ : ZFClass.{u}) :=
  ⟨ZFSet.vonNeumann_strictMono.monotone,
    fun _ ho ↦ ZFSet.vonNeumann_of_isSuccPrelimit ho.isSuccPrelimit, ZFSet.iUnion_vonNeumann⟩

/-- **Montague–Lévy Reflection in $V$ (Limit Form)**. -/
theorem exists_isSuccLimit_gt_reflectsFormulas_vonNeumann
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) (β : Ordinal.{u}) :
    ∃ α > β, Order.IsSuccLimit α ∧
      ReflectsFormulas Φ (isCumulativeFiltration_vonNeumann.coe_subset α) :=
  isCumulativeFiltration_vonNeumann.exists_isSuccLimit_gt_reflectsFormulas Φ β

/-- **Club Reflection in $V$**: `Φ`-reflecting stages of `ZFSet.vonNeumann` form a club. -/
theorem isClub_reflectsFormulas_vonNeumann
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) :
    IsClub {α : Ordinal.{u} |
      ReflectsFormulas Φ (isCumulativeFiltration_vonNeumann.coe_subset α)} :=
  isCumulativeFiltration_vonNeumann.isClub_reflectsFormulas Φ

/-- Non-vacuity witness pairing with `ZFClass.exists_not_reflectsFormula`: there exists a nonempty
transitive limit stage `ZFSet.vonNeumann α` hereditarily reflecting $\exists v_1,\, v_0 \dot{\in}
v_1$ in `Set.univ`. -/
theorem exists_nonempty_reflectsFormula :
    let φ : Language.set.BoundedFormula Empty 1 := ((&0).bdMem (&1)).ex
    ∃ α > (0 : Ordinal.{u}), Order.IsSuccLimit α ∧ (ZFSet.vonNeumann α).Nonempty ∧
      (ZFSet.vonNeumann α).IsTransitive ∧
      HereditarilyReflects φ (isCumulativeFiltration_vonNeumann.coe_subset α) ∧
      ReflectsFormula φ (isCumulativeFiltration_vonNeumann.coe_subset α) := by
  let φ : Language.set.BoundedFormula Empty 1 := ((&0).bdMem (&1)).ex
  obtain ⟨α, hα0, hlim, hh⟩ :=
    isCumulativeFiltration_vonNeumann.exists_isSuccLimit_gt_hereditarilyReflects φ 0
  refine ⟨α, hα0, hlim, ⟨∅, ?_⟩, ZFSet.isTransitive_vonNeumann α, hh, hh.reflectsFormula⟩
  rwa [SetLike.mem_coe, ZFSet.mem_vonNeumann, ZFSet.rank_empty]

/-- The *rank slice* `rankSlice M α` ($M_\alpha = M \cap V_\alpha$) of `M : ZFClass.{u}`. -/
noncomputable def rankSlice (M : ZFClass.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  (ZFSet.vonNeumann α).sep (· ∈ M)

theorem rankSlice_def (M : ZFClass.{u}) (α : Ordinal.{u}) :
    rankSlice M α = (ZFSet.vonNeumann α).sep (· ∈ M) := rfl

@[simp, grind =] theorem mem_rankSlice_iff {M : ZFClass.{u}} {α : Ordinal.{u}} {x : ZFSet.{u}} :
    x ∈ rankSlice M α ↔ x ∈ ZFSet.vonNeumann α ∧ x ∈ M := ZFSet.mem_sep

@[simp, norm_cast] theorem coe_rankSlice (M : ZFClass.{u}) (α : Ordinal.{u}) :
    (rankSlice M α : ZFClass.{u}) = M ∩ ZFSet.vonNeumann α := by ext x; simp [and_comm]

/-- Every rank slice `rankSlice M α` is a subset of `ZFSet.vonNeumann α`. -/
theorem rankSlice_subset_vonNeumann (M : ZFClass.{u}) (α : Ordinal.{u}) :
    rankSlice M α ⊆ ZFSet.vonNeumann α := fun _ hx ↦ (mem_rankSlice_iff.mp hx).1

@[simp] theorem rankSlice_zero (M : ZFClass.{u}) : rankSlice M 0 = ∅ := by ext x; simp

@[simp] theorem empty_rankSlice (α : Ordinal.{u}) : rankSlice (∅ : ZFClass.{u}) α = ∅ := by
  ext x; simp

@[simp] theorem univ_rankSlice (α : Ordinal.{u}) :
    rankSlice (Set.univ : ZFClass.{u}) α = ZFSet.vonNeumann α := by ext x; simp

/-- Monotonicity of `ZFClass.rankSlice` in the class argument. -/
theorem rankSlice_mono_class {M N : ZFClass.{u}} (hMN : M ⊆ N) (α : Ordinal.{u}) :
    rankSlice M α ⊆ rankSlice N α :=
  fun _ hx ↦ mem_rankSlice_iff.mpr ⟨(mem_rankSlice_iff.mp hx).1, hMN (mem_rankSlice_iff.mp hx).2⟩

/-- Monotonicity of `rankSlice M` in the ordinal stage `α`. -/
theorem rankSlice_monotone (M : ZFClass.{u}) : Monotone (rankSlice M) :=
  fun _ _ hαβ _ hx ↦ mem_rankSlice_iff.mpr
    ⟨ZFSet.vonNeumann_subset_of_le hαβ (mem_rankSlice_iff.mp hx).1, (mem_rankSlice_iff.mp hx).2⟩

/-- Whenever `M` is a transitive class, every rank slice `rankSlice M α` is a transitive set. -/
theorem IsTransitiveClass.isTransitive_rankSlice {M : ZFClass.{u}} (hM : IsTransitiveClass M)
    (α : Ordinal.{u}) : (rankSlice M α).IsTransitive := fun _ hy _ hzy ↦
  mem_rankSlice_iff.mpr
    ⟨(ZFSet.isTransitive_vonNeumann α).mem_trans hzy (mem_rankSlice_iff.mp hy).1,
      hM.mem_of_mem (mem_rankSlice_iff.mp hy).2 hzy⟩

/-- For every class `M : ZFClass.{u}`, `rankSlice M` is a continuous cumulative filtration of `M`.
-/
theorem isCumulativeFiltration_rankSlice (M : ZFClass.{u}) :
    IsCumulativeFiltration (rankSlice M) M := by
  refine ⟨rankSlice_monotone M, fun o ho ↦ ?_, ?_⟩
  · ext x
    rw [mem_rankSlice_iff, ZFSet.vonNeumann_of_isSuccPrelimit ho.isSuccPrelimit,
      ZFSet.mem_iUnion, ZFSet.mem_iUnion]
    exact ⟨fun ⟨⟨a, ha⟩, hxM⟩ ↦ ⟨a, mem_rankSlice_iff.mpr ⟨ha, hxM⟩⟩,
      fun ⟨a, hxa⟩ ↦ ⟨⟨a, (mem_rankSlice_iff.mp hxa).1⟩, (mem_rankSlice_iff.mp hxa).2⟩⟩
  · ext x
    simp only [Set.mem_iUnion, coe_rankSlice, Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun ⟨_, hxM, _⟩ ↦ hxM, fun hxM ↦
      let ⟨α, hα⟩ := ZFSet.exists_mem_vonNeumann x; ⟨α, hxM, hα⟩⟩

/-- **Montague–Lévy Reflection on Class Rank Slices (Limit Form)**. -/
theorem exists_isSuccLimit_gt_reflectsFormulas_rankSlice (M : ZFClass.{u})
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) (β : Ordinal.{u}) :
    ∃ α > β, Order.IsSuccLimit α ∧
      ReflectsFormulas Φ ((isCumulativeFiltration_rankSlice M).coe_subset α) :=
  (isCumulativeFiltration_rankSlice M).exists_isSuccLimit_gt_reflectsFormulas Φ β

/-- **Parameterized Montague–Lévy Reflection on Class Rank Slices**. -/
theorem exists_gt_restrict_formula_reflects_rankSlice (M : ZFClass.{u}) {n : ℕ}
    (φ : Language.set.Formula (M ⊕ Fin n)) (β : Ordinal.{u}) :
    ∃ α > β, Order.IsSuccLimit α ∧
      ∃ φ_α : Language.set.Formula ((rankSlice M α : ZFClass.{u}) ⊕ Fin n),
        ∀ xs : Fin n → (rankSlice M α : ZFClass.{u}),
          φ_α.Realize (Sum.elim id xs) ↔
            φ.Realize (Sum.elim id
              (Set.inclusion ((isCumulativeFiltration_rankSlice M).coe_subset α) ∘ xs)) :=
  (isCumulativeFiltration_rankSlice M).exists_gt_restrict_formula_reflects φ β

/-- **Order-Topological Closure of Reflecting Rank Slices**. -/
theorem isClosed_reflectsFormulas_rankSlice (M : ZFClass.{u})
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) :
    IsClosed {α : Ordinal.{u} |
      ReflectsFormulas Φ ((isCumulativeFiltration_rankSlice M).coe_subset α)} :=
  (isCumulativeFiltration_rankSlice M).isClosed_reflectsFormulas Φ

/-- **Club Reflection on Class Rank Slices**. -/
theorem isClub_reflectsFormulas_rankSlice (M : ZFClass.{u})
    (Φ : List (Σ n : ℕ, Language.set.BoundedFormula Empty n)) :
    IsClub {α : Ordinal.{u} |
      ReflectsFormulas Φ ((isCumulativeFiltration_rankSlice M).coe_subset α)} :=
  (isCumulativeFiltration_rankSlice M).isClub_reflectsFormulas Φ

end CanonicalFiltrations

end ZFClass

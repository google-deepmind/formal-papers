module

public import PaperLib.SetTheory.FineStructureDeterminacy.Premouse.Basic
public import PaperLib.SetTheory.FineStructureDeterminacy.Premouse.CoreModelPredicates
public import PaperLib.SetTheory.FineStructureDeterminacy.Premouse.IterationTree

/-!
# Supercompact Cardinals, Fine Normal Ultrafilters, Laver Functions, and $\mathrm{NS}_{\omega_1}$

Foundations (under standard Lean axioms) for supercompact cardinals, fine normal ultrafilters on
$\mathcal{P}_\kappa(\lambda)$, $\lambda$-supercompact elementary embeddings, Laver's universal
guessing functions, and $\aleph_2$-saturation of the nonstationary ideal $\mathrm{NS}_{\omega_1}$
on canonical Layer 1–3 carriers (`Ultrafilter`, `Filter.IsKappaComplete`, `Cardinal.IsMeasurable`,
`ZFClass.IsInnerModelZFC`, `ZFClass.HasCriticalPoint`, `IsStationary`):

1. **$\mathcal{P}_\kappa(\lambda)$ and fine normal ultrafilters**:
   `Cardinal.SmallSubsets κ lam`, diagonal intersection `Cardinal.smallSubsetsDiagInter`,
   `Ultrafilter.IsFineNormalOnSmallSubsets`, Fodor pressing-down equivalence
   `Ultrafilter.isFineNormalOnSmallSubsets_iff_regressive`, negative witness
   `Ultrafilter.not_isFineNormalOnSmallSubsets_pure`, and canonical projection to a
   $\kappa$-complete nonprincipal ultrafilter on $\kappa$ via least omitted ordinal
   (`Ultrafilter.IsFineNormalOnSmallSubsets.exists_isMeasurable_ultrafilter`).
2. **$\lambda$-supercompact and supercompact cardinals**:
   `Cardinal.IsLambdaSupercompact` and `Cardinal.IsSupercompact`, with implications (in Lean with
   standard axioms) implications to `Cardinal.IsMeasurable`, `Cardinal.IsRegular`,
   `Cardinal.IsStrongLimit`, and `Cardinal.IsInaccessible`, plus negative witnesses at `0`, `ℵ₀`,
   `Order.succ μ`, `ℵ₁`, and `lam < κ`.
3. **$\lambda$-supercompact elementary embeddings and Laver functions**:
   `ZFClass.IsLambdaSupercompactEmbedding` directly over `ZFClass.IsInnerModelZFC` and
   `ZFClass.HasCriticalPoint` (with negative witness
   `ZFClass.not_isLambdaSupercompactEmbedding_id`), `Cardinal.laverGraph`, and
   `Cardinal.IsLaverFunction` (with negative witnesses `Cardinal.not_isLaverFunction_const_empty`
   and `Cardinal.not_isLaverFunction_of_not_isSupercompact`).
4. **$\aleph_2$-saturation of $\mathrm{NS}_{\omega_1}$**:
   `Order.IsAlephTwoSaturatedNSOmegaOne` directly over Mathlib's `IsStationary` on
   `(Cardinal.aleph 1 : Cardinal.{u}).ord.ToType`, with characterization (in Lean with standard
   axioms) `Order.isAlephTwoSaturatedNSOmegaOne_iff_le_aleph_one` and sharpness refutation
   `Order.not_isAlephTwoSaturatedNSOmegaOne_of_exists_antichain`.

## Main declarations

- `Cardinal.SmallSubsets`, `Cardinal.smallSubsetsDiagInter`,
  `Ultrafilter.IsFineNormalOnSmallSubsets`,
  `Ultrafilter.isFineNormalOnSmallSubsets_iff_regressive`,
  `Ultrafilter.not_isFineNormalOnSmallSubsets_pure`,
  `Ultrafilter.IsFineNormalOnSmallSubsets.exists_isMeasurable_ultrafilter`.
- `Cardinal.IsLambdaSupercompact`, `Cardinal.IsSupercompact`,
  `Cardinal.IsLambdaSupercompact.isMeasurable`, `Cardinal.IsSupercompact.isMeasurable`,
  `Cardinal.IsSupercompact.isRegular`, `Cardinal.IsSupercompact.isStrongLimit`,
  `Cardinal.IsSupercompact.isInaccessible`, `Cardinal.not_isSupercompact_zero`,
  `Cardinal.not_isSupercompact_aleph0`, `Cardinal.not_isSupercompact_succ`,
  `Cardinal.not_isSupercompact_aleph_one`, `Cardinal.not_isLambdaSupercompact_of_lt`.
- `ZFClass.IsLambdaSupercompactEmbedding`, `ZFClass.IsLambdaSupercompactEmbedding.isMeasurable`,
  `ZFClass.not_isLambdaSupercompactEmbedding_id`, `Cardinal.laverGraph`,
  `Cardinal.IsLaverFunction`, `Cardinal.IsLaverFunction.isSupercompact`,
  `Cardinal.not_isLaverFunction_const_empty`,
  `Cardinal.not_isLaverFunction_of_not_isSupercompact`.
- `Order.IsAlephTwoSaturatedNSOmegaOne`, `Order.isAlephTwoSaturatedNSOmegaOne_iff_le_aleph_one`,
  `Order.not_isAlephTwoSaturatedNSOmegaOne_of_exists_antichain`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Ordinal

/-! ### 1. $\mathcal{P}_\kappa(\lambda)$ and Fine Normal Ultrafilters -/

namespace Cardinal

/-- The domain $\mathcal{P}_\kappa(\lambda) = \{x \subseteq \lambda \mid |x| < \kappa\}$ of
subsets of `lam.ord.ToType` of cardinality strictly less than `κ`. -/
abbrev SmallSubsets (κ lam : Cardinal.{u}) : Type u :=
  {x : Set lam.ord.ToType // #x < κ}

/-- Diagonal intersection $\triangle_{a < \lambda} A_a = \{x \in \mathcal{P}_\kappa(\lambda) \mid
\forall a \in x,\, x \in A_a\}$ of a `lam.ord.ToType`-indexed family of subsets of
$\mathcal{P}_\kappa(\lambda)$. -/
def smallSubsetsDiagInter {κ lam : Cardinal.{u}}
    (A : lam.ord.ToType → Set (SmallSubsets κ lam)) : Set (SmallSubsets κ lam) :=
  {x | ∀ a ∈ x.val, x ∈ A a}

theorem smallSubsetsDiagInter_def {κ lam : Cardinal.{u}}
    (A : lam.ord.ToType → Set (SmallSubsets κ lam)) :
    smallSubsetsDiagInter A = {x | ∀ a ∈ x.val, x ∈ A a} := rfl

@[simp, grind =]
theorem mem_smallSubsetsDiagInter_iff {κ lam : Cardinal.{u}}
    {A : lam.ord.ToType → Set (SmallSubsets κ lam)} {x : SmallSubsets κ lam} :
    x ∈ smallSubsetsDiagInter A ↔ ∀ a ∈ x.val, x ∈ A a := Iff.rfl

end Cardinal

namespace Ultrafilter

/-- An ultrafilter `U` on $\mathcal{P}_\kappa(\lambda)$ is *fine and normal* if:
1. `U` is $\kappa$-complete (`Filter.IsKappaComplete κ`),
2. `U` is *fine*: for every $a < \lambda$, $\{x \in \mathcal{P}_\kappa(\lambda) \mid a \in x\}
   \in U$, and
3. `U` is *normal*: closed under diagonal intersections $\triangle_{a < \lambda} A_a$. -/
def IsFineNormalOnSmallSubsets {κ lam : Cardinal.{u}}
    (U : Ultrafilter (Cardinal.SmallSubsets κ lam)) : Prop :=
  (U : Filter (Cardinal.SmallSubsets κ lam)).IsKappaComplete κ ∧
  (∀ a : lam.ord.ToType, {x : Cardinal.SmallSubsets κ lam | a ∈ x.val} ∈ U) ∧
  (∀ A : lam.ord.ToType → Set (Cardinal.SmallSubsets κ lam),
    (∀ a, A a ∈ U) → Cardinal.smallSubsetsDiagInter A ∈ U)

theorem isFineNormalOnSmallSubsets_def {κ lam : Cardinal.{u}}
    (U : Ultrafilter (Cardinal.SmallSubsets κ lam)) :
    U.IsFineNormalOnSmallSubsets =
      ((U : Filter (Cardinal.SmallSubsets κ lam)).IsKappaComplete κ ∧
        (∀ a : lam.ord.ToType, {x : Cardinal.SmallSubsets κ lam | a ∈ x.val} ∈ U) ∧
        (∀ A : lam.ord.ToType → Set (Cardinal.SmallSubsets κ lam),
          (∀ a, A a ∈ U) → Cardinal.smallSubsetsDiagInter A ∈ U)) := rfl

@[simp, grind =]
theorem isFineNormalOnSmallSubsets_iff {κ lam : Cardinal.{u}}
    {U : Ultrafilter (Cardinal.SmallSubsets κ lam)} :
    U.IsFineNormalOnSmallSubsets ↔
      (U : Filter (Cardinal.SmallSubsets κ lam)).IsKappaComplete κ ∧
      (∀ a : lam.ord.ToType, {x : Cardinal.SmallSubsets κ lam | a ∈ x.val} ∈ U) ∧
      (∀ A : lam.ord.ToType → Set (Cardinal.SmallSubsets κ lam),
        (∀ a, A a ∈ U) → Cardinal.smallSubsetsDiagInter A ∈ U) := Iff.rfl

/-- **Fodor's Pressing-Down Characterization on $\mathcal{P}_\kappa(\lambda)$**: a $\kappa$-complete
fine ultrafilter on $\mathcal{P}_\kappa(\lambda)$ is normal iff every choice function regressive on
a $U$-measure-one set is constant on a $U$-measure-one set. -/
theorem isFineNormalOnSmallSubsets_iff_regressive {κ lam : Cardinal.{u}}
    {U : Ultrafilter (Cardinal.SmallSubsets κ lam)} :
    U.IsFineNormalOnSmallSubsets ↔
      (U : Filter (Cardinal.SmallSubsets κ lam)).IsKappaComplete κ ∧
      (∀ a : lam.ord.ToType, {x : Cardinal.SmallSubsets κ lam | a ∈ x.val} ∈ U) ∧
      (∀ f : Cardinal.SmallSubsets κ lam → lam.ord.ToType,
        {x | f x ∈ x.val} ∈ U → ∃ a : lam.ord.ToType, {x | f x = a} ∈ U) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hnorm f hf ↦ ?_, fun hreg A hA ↦ ?_⟩
  · by_contra! hnot
    have hA : ∀ a : lam.ord.ToType, {x : Cardinal.SmallSubsets κ lam | f x ≠ a} ∈ U := fun a ↦
      Ultrafilter.compl_mem_iff_notMem.mpr (hnot a)
    have hdiag := hnorm _ hA
    have hinter : ({x : Cardinal.SmallSubsets κ lam | f x ∈ x.val} ∩
        Cardinal.smallSubsetsDiagInter (fun a ↦ {x | f x ≠ a})) ∈ U :=
      Filter.inter_mem hf hdiag
    have hemp : ({x : Cardinal.SmallSubsets κ lam | f x ∈ x.val} ∩
        Cardinal.smallSubsetsDiagInter (fun a ↦ {x | f x ≠ a})) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Cardinal.mem_smallSubsetsDiagInter_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hfx hdiagx
      exact hdiagx (f x) hfx rfl
    exact U.empty_notMem (hemp ▸ hinter)
  · by_contra hnot
    have hcompl : (Cardinal.smallSubsetsDiagInter A)ᶜ ∈ U :=
      Ultrafilter.compl_mem_iff_notMem.mpr hnot
    have hex : ∀ x : Cardinal.SmallSubsets κ lam,
        x ∈ (Cardinal.smallSubsetsDiagInter A)ᶜ → ∃ a ∈ x.val, x ∉ A a := fun x hx ↦ by
      by_contra! hall
      exact hx hall
    classical
    obtain ⟨x₀, hx₀⟩ := U.nonempty_of_mem hcompl
    obtain ⟨a₀, _, _⟩ := hex x₀ hx₀
    let f : Cardinal.SmallSubsets κ lam → lam.ord.ToType := fun x ↦
      if h : x ∈ (Cardinal.smallSubsetsDiagInter A)ᶜ then Classical.choose (hex x h) else a₀
    have hf_mem : {x | f x ∈ x.val} ∈ U := by
      refine Filter.mem_of_superset hcompl fun x hx ↦ ?_
      change (if h : x ∈ (Cardinal.smallSubsetsDiagInter A)ᶜ then Classical.choose (hex x h)
        else a₀) ∈ x.val
      rw [dite_eq_left hx]
      exact (Classical.choose_spec (hex x hx)).1
    obtain ⟨a, ha⟩ := hreg f hf_mem
    have hinter : ((Cardinal.smallSubsetsDiagInter A)ᶜ ∩ {x | f x = a} ∩ A a) ∈ U :=
      Filter.inter_mem (Filter.inter_mem hcompl ha) (hA a)
    obtain ⟨x, ⟨hxC, hfx⟩, hxA⟩ := U.nonempty_of_mem hinter
    have hnotA : x ∉ A (f x) := by
      change x ∉ A (if h : x ∈ (Cardinal.smallSubsetsDiagInter A)ᶜ then Classical.choose (hex x h)
        else a₀)
      rw [dite_eq_left hxC]
      exact (Classical.choose_spec (hex x hxC)).2
    exact hnotA (hfx.symm ▸ hxA)

/-- Negative witness: no principal ultrafilter `pure x` on $\mathcal{P}_\kappa(\lambda)$ is fine
normal when $\kappa \le \lambda$. -/
theorem not_isFineNormalOnSmallSubsets_pure {κ lam : Cardinal.{u}} (hκlam : κ ≤ lam)
    (x : Cardinal.SmallSubsets κ lam) :
    ¬ (pure x : Ultrafilter (Cardinal.SmallSubsets κ lam)).IsFineNormalOnSmallSubsets := by
  intro ⟨_, hfine, _⟩
  have hlt : #x.val < #lam.ord.ToType := by
    rw [Cardinal.mk_ord_toType]
    exact x.property.trans_le hκlam
  have hne : (Set.univ \ x.val).Nonempty := by
    by_contra! hEmpty
    have huniv : x.val = Set.univ := by
      ext a
      simp only [Set.mem_univ, iff_true]
      by_contra hnot
      exact Set.notMem_empty a (hEmpty ▸ ⟨trivial, hnot⟩)
    rw [huniv, Cardinal.mk_univ] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨a, _, ha⟩ := hne
  exact ha (hfine a)

/-- Pushing forward a $\kappa$-complete filter preserves $\kappa$-completeness. -/
theorem isKappaComplete_map {α β : Type u} {κ : Cardinal.{u}} {F : Filter α}
    (hF : F.IsKappaComplete κ) (g : α → β) : (F.map g).IsKappaComplete κ := by
  intro ι hι f hf
  rw [Filter.mem_map, Set.preimage_iInter]
  exact hF hι (fun i ↦ g ⁻¹' f i) hf

/-- **Projection of a fine normal ultrafilter on $\mathcal{P}_\kappa(\lambda)$ to a measurable
ultrafilter on $\kappa$** (via the least omitted ordinal below $\kappa$): if $\kappa \le \lambda$
and `U` is fine and normal on $\mathcal{P}_\kappa(\lambda)$, then `κ.ord.ToType` carries a
$\kappa$-complete nonprincipal ultrafilter. -/
theorem IsFineNormalOnSmallSubsets.exists_isMeasurable_ultrafilter {κ lam : Cardinal.{u}}
    (hκlam : κ ≤ lam) {U : Ultrafilter (Cardinal.SmallSubsets κ lam)}
    (hU : U.IsFineNormalOnSmallSubsets) :
    ∃ W : Ultrafilter κ.ord.ToType,
      (W : Filter κ.ord.ToType).IsKappaComplete κ ∧ (W : Filter κ.ord.ToType).IsNonprincipal := by
  obtain ⟨hcomp, hfine, _⟩ := hU
  obtain ⟨ι⟩ := (Cardinal.le_def _ _).mp
    (show #κ.ord.ToType ≤ #lam.ord.ToType by simpa [Cardinal.mk_ord_toType] using hκlam)
  have hex : ∀ x : Cardinal.SmallSubsets κ lam, ∃ α : κ.ord.ToType, ι α ∉ x.val := fun x ↦ by
    by_contra! hall
    have hle : #κ.ord.ToType ≤ #x.val := by
      refine Cardinal.mk_le_of_injective (f := fun α : κ.ord.ToType ↦ (⟨ι α, hall α⟩ : x.val)) ?_
      intro α β h
      exact ι.injective (congrArg Subtype.val h)
    rw [Cardinal.mk_ord_toType] at hle
    exact not_lt_of_ge hle x.property
  let g : Cardinal.SmallSubsets κ lam → κ.ord.ToType := fun x ↦
    WellFounded.min wellFounded_lt {α : κ.ord.ToType | ι α ∉ x.val} (hex x)
  have hg_notMem : ∀ x, ι (g x) ∉ x.val := fun x ↦
    WellFounded.min_mem wellFounded_lt {α : κ.ord.ToType | ι α ∉ x.val} (hex x)
  refine ⟨U.map g, ?_, ?_⟩
  · rw [Ultrafilter.coe_map]
    exact isKappaComplete_map hcomp g
  · intro α₀
    rw [Ultrafilter.coe_map, Filter.mem_map]
    refine Filter.mem_of_superset (hfine (ι α₀)) fun x hx hEq ↦ ?_
    have hEq' : g x = α₀ := Set.mem_singleton_iff.mp hEq
    exact hg_notMem x (hEq'.symm ▸ hx)

end Ultrafilter

/-! ### 2. $\lambda$-Supercompact and Supercompact Cardinals -/

namespace Cardinal

/-- A cardinal $\kappa$ is *$\lambda$-supercompact* if $\aleph_0 < \kappa \le \lambda$ and
$\mathcal{P}_\kappa(\lambda)$ carries a fine normal ultrafilter. -/
def IsLambdaSupercompact (κ lam : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ κ ≤ lam ∧ ∃ U : Ultrafilter (SmallSubsets κ lam), U.IsFineNormalOnSmallSubsets

theorem isLambdaSupercompact_def (κ lam : Cardinal.{u}) :
    IsLambdaSupercompact κ lam =
      (ℵ₀ < κ ∧ κ ≤ lam ∧ ∃ U : Ultrafilter (SmallSubsets κ lam), U.IsFineNormalOnSmallSubsets) :=
  rfl

@[simp, grind =]
theorem isLambdaSupercompact_iff {κ lam : Cardinal.{u}} :
    IsLambdaSupercompact κ lam ↔
      ℵ₀ < κ ∧ κ ≤ lam ∧ ∃ U : Ultrafilter (SmallSubsets κ lam), U.IsFineNormalOnSmallSubsets :=
  Iff.rfl

/-- Every $\lambda$-supercompact cardinal is measurable (under standard Lean axioms). -/
theorem IsLambdaSupercompact.isMeasurable {κ lam : Cardinal.{u}}
    (h : IsLambdaSupercompact κ lam) : κ.IsMeasurable :=
  ⟨h.1, h.2.2.choose_spec.exists_isMeasurable_ultrafilter h.2.1⟩

/-- Negative witness: `κ` is never `lam`-supercompact when `lam < κ`. -/
theorem not_isLambdaSupercompact_of_lt {κ lam : Cardinal.{u}} (h : lam < κ) :
    ¬ IsLambdaSupercompact κ lam :=
  fun hsc ↦ not_le_of_gt h hsc.2.1

/-- A cardinal $\kappa$ is **supercompact** if $\aleph_0 < \kappa$ and $\kappa$ is
$\lambda$-supercompact for every cardinal $\lambda \ge \kappa$. -/
def IsSupercompact (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ ∀ lam : Cardinal.{u}, κ ≤ lam → IsLambdaSupercompact κ lam

theorem isSupercompact_def (κ : Cardinal.{u}) :
    IsSupercompact κ = (ℵ₀ < κ ∧ ∀ lam : Cardinal.{u}, κ ≤ lam → IsLambdaSupercompact κ lam) :=
  rfl

@[simp, grind =]
theorem isSupercompact_iff {κ : Cardinal.{u}} :
    IsSupercompact κ ↔ ℵ₀ < κ ∧ ∀ lam : Cardinal.{u}, κ ≤ lam → IsLambdaSupercompact κ lam :=
  Iff.rfl

/-- Every supercompact cardinal is measurable (under standard Lean axioms). -/
theorem IsSupercompact.isMeasurable {κ : Cardinal.{u}} (hκ : κ.IsSupercompact) :
    κ.IsMeasurable :=
  (hκ.2 κ le_rfl).isMeasurable

/-- Every supercompact cardinal is regular. -/
theorem IsSupercompact.isRegular {κ : Cardinal.{u}} (hκ : κ.IsSupercompact) : κ.IsRegular :=
  hκ.isMeasurable.isRegular

/-- Every supercompact cardinal is a strong limit cardinal. -/
theorem IsSupercompact.isStrongLimit {κ : Cardinal.{u}} (hκ : κ.IsSupercompact) :
    κ.IsStrongLimit :=
  hκ.isMeasurable.isStrongLimit

/-- Every supercompact cardinal is strongly inaccessible. -/
theorem IsSupercompact.isInaccessible {κ : Cardinal.{u}} (hκ : κ.IsSupercompact) :
    κ.IsInaccessible :=
  hκ.isMeasurable.isInaccessible

/-- Negative witness: `0` is not supercompact. -/
theorem not_isSupercompact_zero : ¬ IsSupercompact (0 : Cardinal.{u}) :=
  fun h ↦ not_isMeasurable_zero h.isMeasurable

/-- Negative witness: `ℵ₀` is not supercompact. -/
theorem not_isSupercompact_aleph0 : ¬ IsSupercompact (ℵ₀ : Cardinal.{u}) :=
  fun h ↦ not_isMeasurable_aleph0 h.isMeasurable

/-- Negative witness: no successor cardinal `Order.succ μ` is supercompact. -/
theorem not_isSupercompact_succ (μ : Cardinal.{u}) : ¬ IsSupercompact (Order.succ μ) :=
  fun h ↦ not_isMeasurable_succ μ h.isMeasurable

/-- Negative witness: `ℵ₁` is not supercompact. -/
theorem not_isSupercompact_aleph_one : ¬ IsSupercompact (Cardinal.aleph 1 : Cardinal.{u}) :=
  fun h ↦ not_isMeasurable_aleph_one h.isMeasurable

end Cardinal

/-! ### 3. $\lambda$-Supercompact Elementary Embeddings and Laver Functions -/

namespace ZFClass

/-- A transitive $\mathrm{ZFC}$ inner model `M` together with an elementary embedding
`j : V → M` is a *$\lambda$-supercompact embedding* with critical point $\kappa$ if:
1. `M` is a transitive $\mathrm{ZFC}$ inner model (`M.IsInnerModelZFC`),
2. `j` has critical point $\kappa$ (`HasCriticalPoint M j κ.ord`),
3. $\lambda < j(\kappa)$ (in ordinal rank), and
4. $M$ is closed under $\lambda$-sequences: every function $f : \lambda \to M$ has its
   set-theoretic graph in `M`. -/
def IsLambdaSupercompactEmbedding (κ lam : Cardinal.{u}) (M : ZFClass.{u})
    (j : ZFSet.{u} → ZFSet.{u}) : Prop :=
  M.IsInnerModelZFC ∧
  HasCriticalPoint M j κ.ord ∧
  lam.ord.toZFSet ∈ j κ.ord.toZFSet ∧
  ∀ f : lam.ord.ToType → ZFSet.{u}, (∀ i, f i ∈ M) →
    (ZFSet.iUnion fun i : lam.ord.ToType ↦
      {ZFSet.pair ((Ordinal.ToType.mk (o := lam.ord)).symm i).val.toZFSet (f i)}) ∈ M

theorem isLambdaSupercompactEmbedding_def (κ lam : Cardinal.{u}) (M : ZFClass.{u})
    (j : ZFSet.{u} → ZFSet.{u}) :
    IsLambdaSupercompactEmbedding κ lam M j =
      (M.IsInnerModelZFC ∧
        HasCriticalPoint M j κ.ord ∧
        lam.ord.toZFSet ∈ j κ.ord.toZFSet ∧
        ∀ f : lam.ord.ToType → ZFSet.{u}, (∀ i, f i ∈ M) →
          (ZFSet.iUnion fun i : lam.ord.ToType ↦
            {ZFSet.pair ((Ordinal.ToType.mk (o := lam.ord)).symm i).val.toZFSet (f i)}) ∈ M) :=
  rfl

@[simp, grind =]
theorem isLambdaSupercompactEmbedding_iff {κ lam : Cardinal.{u}} {M : ZFClass.{u}}
    {j : ZFSet.{u} → ZFSet.{u}} :
    IsLambdaSupercompactEmbedding κ lam M j ↔
      M.IsInnerModelZFC ∧
      HasCriticalPoint M j κ.ord ∧
      lam.ord.toZFSet ∈ j κ.ord.toZFSet ∧
      ∀ f : lam.ord.ToType → ZFSet.{u}, (∀ i, f i ∈ M) →
        (ZFSet.iUnion fun i : lam.ord.ToType ↦
          {ZFSet.pair ((Ordinal.ToType.mk (o := lam.ord)).symm i).val.toZFSet (f i)}) ∈ M :=
  Iff.rfl

/-- Every $\lambda$-supercompact embedding witnesses that its critical point $\kappa$ is
measurable (under standard Lean axioms via `HasCriticalPoint.isMeasurable_card`). -/
theorem IsLambdaSupercompactEmbedding.isMeasurable {κ lam : Cardinal.{u}} {M : ZFClass.{u}}
    {j : ZFSet.{u} → ZFSet.{u}} (h : IsLambdaSupercompactEmbedding κ lam M j) :
    κ.IsMeasurable := by
  simpa only [Cardinal.card_ord] using h.2.1.isMeasurable_card

/-- Negative witness: the identity map is never a $\lambda$-supercompact embedding. -/
theorem not_isLambdaSupercompactEmbedding_id (κ lam : Cardinal.{u}) (M : ZFClass.{u}) :
    ¬ IsLambdaSupercompactEmbedding κ lam M id :=
  fun h ↦ not_hasCriticalPoint_id M κ.ord h.2.1

end ZFClass

namespace Cardinal

/-- The set-theoretic graph $\{\langle \alpha, \ell(\alpha) \rangle \mid \alpha < \kappa\}$ of a
function `ℓ : Ordinal.{u} → ZFSet.{u}` restricted to `κ.ord`. -/
noncomputable def laverGraph (κ : Cardinal.{u}) (ℓ : Ordinal.{u} → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun a : κ.ord.ToType ↦
    {ZFSet.pair ((Ordinal.ToType.mk (o := κ.ord)).symm a).val.toZFSet
      (ℓ ((Ordinal.ToType.mk (o := κ.ord)).symm a).val)}

theorem laverGraph_def (κ : Cardinal.{u}) (ℓ : Ordinal.{u} → ZFSet.{u}) :
    laverGraph κ ℓ = ZFSet.iUnion fun a : κ.ord.ToType ↦
      {ZFSet.pair ((Ordinal.ToType.mk (o := κ.ord)).symm a).val.toZFSet
        (ℓ ((Ordinal.ToType.mk (o := κ.ord)).symm a).val)} := rfl

@[simp, grind =]
theorem mem_laverGraph_iff {κ : Cardinal.{u}} {ℓ : Ordinal.{u} → ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈ laverGraph κ ℓ ↔ ∃ α < κ.ord, z = ZFSet.pair α.toZFSet (ℓ α) := by
  simp only [laverGraph, ZFSet.mem_iUnion, ZFSet.mem_singleton]
  exact ⟨fun ⟨a, hEq⟩ ↦ ⟨_, ((Ordinal.ToType.mk (o := κ.ord)).symm a).property, hEq⟩,
    fun ⟨α, hα, hEq⟩ ↦ ⟨Ordinal.ToType.mk ⟨α, hα⟩, by simpa using hEq⟩⟩

/-- **Laver's universal guessing function** on a supercompact cardinal $\kappa$:
`ℓ : Ordinal.{u} → ZFSet.{u}` maps every $\alpha < \kappa$ into $V_\kappa$, and for every set
$x : \mathrm{ZFSet}$ and every cardinal $\lambda \ge \kappa$ with $x \in V_\lambda$, there exists a
$\lambda$-supercompact elementary embedding $j : V \to M$ with critical point $\kappa$ such that
$j(\ell)(\kappa) = x$, i.e., $\langle \kappa, x \rangle \in j(\mathrm{graph}(\ell \upharpoonright
\kappa))$. -/
def IsLaverFunction (κ : Cardinal.{u}) (ℓ : Ordinal.{u} → ZFSet.{u}) : Prop :=
  κ.IsSupercompact ∧
  (∀ α < κ.ord, ℓ α ∈ ZFSet.vonNeumann κ.ord) ∧
  ∀ (x : ZFSet.{u}) (lam : Cardinal.{u}), κ ≤ lam → x ∈ ZFSet.vonNeumann lam.ord →
    ∃ (M : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}),
      ZFClass.IsLambdaSupercompactEmbedding κ lam M j ∧
      ZFSet.pair κ.ord.toZFSet x ∈ j (laverGraph κ ℓ)

theorem isLaverFunction_def (κ : Cardinal.{u}) (ℓ : Ordinal.{u} → ZFSet.{u}) :
    IsLaverFunction κ ℓ =
      (κ.IsSupercompact ∧
        (∀ α < κ.ord, ℓ α ∈ ZFSet.vonNeumann κ.ord) ∧
        ∀ (x : ZFSet.{u}) (lam : Cardinal.{u}), κ ≤ lam → x ∈ ZFSet.vonNeumann lam.ord →
          ∃ (M : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}),
            ZFClass.IsLambdaSupercompactEmbedding κ lam M j ∧
            ZFSet.pair κ.ord.toZFSet x ∈ j (laverGraph κ ℓ)) := rfl

@[simp, grind =]
theorem isLaverFunction_iff {κ : Cardinal.{u}} {ℓ : Ordinal.{u} → ZFSet.{u}} :
    IsLaverFunction κ ℓ ↔
      κ.IsSupercompact ∧
      (∀ α < κ.ord, ℓ α ∈ ZFSet.vonNeumann κ.ord) ∧
      ∀ (x : ZFSet.{u}) (lam : Cardinal.{u}), κ ≤ lam → x ∈ ZFSet.vonNeumann lam.ord →
        ∃ (M : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}),
          ZFClass.IsLambdaSupercompactEmbedding κ lam M j ∧
          ZFSet.pair κ.ord.toZFSet x ∈ j (laverGraph κ ℓ) := Iff.rfl

/-- Every cardinal carrying a Laver function is supercompact. -/
theorem IsLaverFunction.isSupercompact {κ : Cardinal.{u}} {ℓ : Ordinal.{u} → ZFSet.{u}}
    (h : IsLaverFunction κ ℓ) : κ.IsSupercompact := h.1

/-- Sharpness witness: no function on a non-supercompact cardinal is a Laver function. -/
theorem not_isLaverFunction_of_not_isSupercompact {κ : Cardinal.{u}} (hκ : ¬ κ.IsSupercompact)
    (ℓ : Ordinal.{u} → ZFSet.{u}) : ¬ IsLaverFunction κ ℓ :=
  fun h ↦ hκ h.isSupercompact

/-- Sharpness witness: the constant empty function `fun _ ↦ ∅` is never a Laver function on any
cardinal $\kappa$ (even if $\kappa$ is supercompact). -/
theorem not_isLaverFunction_const_empty (κ : Cardinal.{u}) :
    ¬ IsLaverFunction κ (fun _ ↦ (∅ : ZFSet.{u})) := by
  intro ⟨hκ, _, hguess⟩
  have hωlt : Ordinal.omega0 < κ.ord := Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.mpr hκ.1
  have h2lt : (2 : Ordinal.{u}) < κ.ord := (Ordinal.natCast_lt_omega0 2).trans hωlt
  let x : ZFSet.{u} := {{∅}}
  have hx_mem : x ∈ ZFSet.vonNeumann κ.ord := by
    rw [ZFSet.mem_vonNeumann]
    have hrank : x.rank = 2 := by
      have h1 : ({∅} : ZFSet.{u}).rank = 1 := by
        have h1eq : (1 : Ordinal.{u}).toZFSet = {∅} := by
          rw [show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm, Ordinal.toZFSet_add_one,
            Ordinal.toZFSet_zero]
          ext z; simp
        rw [← h1eq, Ordinal.rank_toZFSet]
      apply le_antisymm
      · refine ZFSet.rank_le_iff.mpr fun y hy ↦ ?_
        rw [ZFSet.mem_singleton.mp hy, h1]
        norm_num
      · have hlt : ({∅} : ZFSet.{u}).rank < x.rank :=
          ZFSet.rank_lt_of_mem (ZFSet.mem_singleton.mpr rfl)
        rw [h1] at hlt
        have h2 : (2 : Ordinal.{u}) = Order.succ 1 := by
          rw [Order.succ_eq_add_one]; norm_num
        exact h2 ▸ Order.succ_le_of_lt hlt
    exact hrank.symm ▸ h2lt
  obtain ⟨M, j, hsc, hmem⟩ := hguess x κ le_rfl hx_mem
  have hM : M.IsTransitiveClass := hsc.2.1.1
  have hj : ZFClass.IsElementaryEmbedding Set.univ M j := hsc.2.1.2.1
  let bv {n : ℕ} (i : Fin n) : FirstOrder.Language.set.Term (Empty ⊕ Fin n) :=
    FirstOrder.Language.Term.var (Sum.inr i)
  let φ : FirstOrder.Language.set.BoundedFormula Empty 2 :=
    FirstOrder.Language.BoundedFormula.bdAll (bv 0)
      (FirstOrder.Language.BoundedFormula.bdAll (bv 2)
        (FirstOrder.Language.BoundedFormula.bdAll (bv 3) ((bv 4).bdMem (bv 1))))
  have hφ : φ.IsDelta0 :=
    FirstOrder.Language.BoundedFormula.IsDelta0.bdAll _
      (FirstOrder.Language.BoundedFormula.IsDelta0.bdAll _
        (FirstOrder.Language.BoundedFormula.IsDelta0.bdAll _
          (FirstOrder.Language.BoundedFormula.IsDelta0.mem _ _)))
  have htr := (hj.realize_zfSet_iff_of_isDelta0 hM φ hφ
    ![laverGraph κ (fun _ ↦ (∅ : ZFSet.{u})), κ.ord.toZFSet]).mp
  simp only [φ, bv, FirstOrder.Language.BoundedFormula.realize_bdAll,
    FirstOrder.Language.Term.realize_bdMem, ZFSet.relMap_memSymb,
    FirstOrder.Language.Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply] at htr
  have h0_mem : (∅ : ZFSet.{u}) ∈ κ.ord.toZFSet := by
    rw [← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff]
    exact (Ordinal.natCast_lt_omega0 0).trans hωlt
  have hhold : ∀ z ∈ laverGraph κ (fun _ ↦ (∅ : ZFSet.{u})), ∀ u ∈ z, ∀ w ∈ u,
      w ∈ κ.ord.toZFSet := by
    intro z hz u hu w hw
    obtain ⟨α, hα, rfl⟩ := mem_laverGraph_iff.mp hz
    rw [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hu
    rcases hu with rfl | rfl
    · rw [ZFSet.mem_singleton.mp hw]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hα
    · rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hα
      · exact h0_mem
  have hx_in_jκ : x ∈ j κ.ord.toZFSet :=
    htr hhold _ hmem {κ.ord.toZFSet, x}
      (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
      x (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
  have hjκ_ord : (j κ.ord.toZFSet).IsOrdinal :=
    hj.isOrdinal_map hM (ZFSet.isOrdinal_toZFSet κ.ord)
  have hx_trans : x.IsTransitive :=
    (ZFSet.isOrdinal_iff_forall_mem_isTransitive.mp hjκ_ord).2 x hx_in_jκ
  have h0_in_x : (∅ : ZFSet.{u}) ∈ x :=
    hx_trans.mem_trans (ZFSet.mem_singleton.mpr rfl) (ZFSet.mem_singleton.mpr rfl)
  have hEq : (∅ : ZFSet.{u}) = {∅} := ZFSet.mem_singleton.mp h0_in_x
  exact ZFSet.notMem_empty ∅ (Eq.subst (motive := fun s ↦ (∅ : ZFSet.{u}) ∈ s) hEq.symm
    (ZFSet.mem_singleton.mpr rfl))

end Cardinal

/-! ### 4. $\aleph_2$-Saturation of the Nonstationary Ideal $\mathrm{NS}_{\omega_1}$ -/

namespace Order

/-- **$\aleph_2$-saturation of the nonstationary ideal $\mathrm{NS}_{\omega_1}$**:
every collection $\mathcal{A}$ of stationary subsets of $\omega_1$ whose distinct members have
nonstationary intersection has cardinality strictly less than $\aleph_2$ (equivalently
$\le \aleph_1$). -/
def IsAlephTwoSaturatedNSOmegaOne : Prop :=
  ∀ 𝒜 : Set (Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType),
    (∀ S ∈ 𝒜, IsStationary S) →
    (𝒜.Pairwise fun S T ↦ ¬ IsStationary (S ∩ T)) →
    #𝒜 < Cardinal.aleph 2

theorem isAlephTwoSaturatedNSOmegaOne_def :
    IsAlephTwoSaturatedNSOmegaOne.{u} =
      ∀ 𝒜 : Set (Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType),
        (∀ S ∈ 𝒜, IsStationary S) →
        (𝒜.Pairwise fun S T ↦ ¬ IsStationary (S ∩ T)) →
        #𝒜 < Cardinal.aleph 2 := rfl

@[simp, grind =]
theorem isAlephTwoSaturatedNSOmegaOne_iff :
    IsAlephTwoSaturatedNSOmegaOne.{u} ↔
      ∀ 𝒜 : Set (Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType),
        (∀ S ∈ 𝒜, IsStationary S) →
        (𝒜.Pairwise fun S T ↦ ¬ IsStationary (S ∩ T)) →
        #𝒜 < Cardinal.aleph 2 := Iff.rfl

/-- Equivalent formulation: $\mathrm{NS}_{\omega_1}$ is $\aleph_2$-saturated iff every antichain
in $\mathcal{P}(\omega_1) / \mathrm{NS}_{\omega_1}$ has cardinality $\le \aleph_1$. -/
theorem isAlephTwoSaturatedNSOmegaOne_iff_le_aleph_one :
    IsAlephTwoSaturatedNSOmegaOne.{u} ↔
      ∀ 𝒜 : Set (Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType),
        (∀ S ∈ 𝒜, IsStationary S) →
        (𝒜.Pairwise fun S T ↦ ¬ IsStationary (S ∩ T)) →
        #𝒜 ≤ Cardinal.aleph 1 := by
  have hsucc : Order.succ (Cardinal.aleph 1 : Cardinal.{u}) = Cardinal.aleph 2 := by
    rw [Cardinal.succ_aleph]; norm_num
  simp only [isAlephTwoSaturatedNSOmegaOne_iff, ← hsucc, Order.lt_succ_iff]

/-- Sharpness witness: any $\aleph_2$-sized family of stationary subsets of $\omega_1$ with
pairwise nonstationary intersections refutes `Order.IsAlephTwoSaturatedNSOmegaOne`. -/
theorem not_isAlephTwoSaturatedNSOmegaOne_of_exists_antichain
    (h : ∃ 𝒜 : Set (Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType),
      (∀ S ∈ 𝒜, IsStationary S) ∧
      (𝒜.Pairwise fun S T ↦ ¬ IsStationary (S ∩ T)) ∧
      Cardinal.aleph 2 ≤ #𝒜) :
    ¬ IsAlephTwoSaturatedNSOmegaOne.{u} := by
  intro hsat
  obtain ⟨𝒜, hstat, hpair, hcard⟩ := h
  exact not_lt_of_ge hcard (hsat 𝒜 hstat hpair)

end Order

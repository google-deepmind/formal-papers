module

public import PaperLib.Order.Filter.WeakPPoint
public import PaperLib.Order.Filter.IndependentFamily
public import PaperLib.Order.Filter.RapidUltrafilter
public import PaperLib.Order.Filter.FubiniSum
public import PaperLib.Order.Filter.RudinKeisler

/-!
# Hausdorff Ultrafilters, Selective Products, and Kunen's Incomparable Pair

This module develops Hausdorff ultrafilters (`Ultrafilter.IsHausdorff`) on arbitrary types via
property $(\mathsf{H})$ (equality of pushforwards `Ultrafilter.map f U = Ultrafilter.map g U` iff
the equalizer `{x | f x = g x}` belongs to `U`), proves general codomain transfer, Rudin–Keisler
downward and equivalence closure, automatic satisfaction of $(\mathsf{H})$ whenever one map is
injective, injective modulo $U$, or has finite range, non-Hausdorffness of self-Fubini products
$U \cdot U$ for free ultrafilters, Di Nasso–Forti's theorem that selective ultrafilters and finite
Fubini products of pairwise non-Rudin–Keisler-equivalent selective ultrafilters on $\mathbb{N}$ are
Hausdorff (via Frolík's discrete separation lemma and weak $p$-point non-reducibility), and Kunen's
$\mathrm{ZFC}$ theorem constructing a Rudin–Keisler-incomparable pair of free non-Hausdorff
ultrafilters on every infinite type.

## Main declarations

- `Ultrafilter.IsHausdorff`, `Ultrafilter.isHausdorff_def`, `Ultrafilter.isHausdorff_iff`,
  `Ultrafilter.isHausdorff_iff_forall_imp`, `Ultrafilter.isHausdorff_pure`: Hausdorff
  ultrafilters and principal base cases.
- `Ultrafilter.IsHausdorff.eqOn_mem_of_map_eq`, `Ultrafilter.IsHausdorff.of_rudinKeislerLe`,
  `Ultrafilter.RudinKeislerEquiv.isHausdorff_iff`, `Ultrafilter.isHausdorff_map_equiv_iff`:
  arbitrary-codomain equalizer transfer and Rudin–Keisler closure.
- `Ultrafilter.eqOn_mem_of_map_eq_of_isInjMod`,
  `Ultrafilter.eqOn_mem_of_map_eq_of_injective_or_finite_range`: property $(\mathsf{H})$ for
  injective-modulo-$U$, injective, and finite-range maps on arbitrary ultrafilters.
- `Ultrafilter.not_isHausdorff_fubiniProd_self`,
  `Ultrafilter.exists_isFree_and_not_isHausdorff`: failure of $(\mathsf{H})$ on $U \cdot U$ and
  $\mathrm{ZFC}$ existence of free non-Hausdorff ultrafilters on any infinite type.
- `Ultrafilter.IsSelective.isHausdorff`, `Ultrafilter.IsSelective.exists_diagonal_mem`,
  `Ultrafilter.IsSelective.exists_pairwise_disjoint_of_tendsto_ne`,
  `Ultrafilter.IsWeakPPoint.not_rudinKeislerLe_fubiniProd`,
  `Ultrafilter.IsSelective.isHausdorff_fubiniProd_of_isHausdorff`,
  `Ultrafilter.IsSelective.isHausdorff_fubiniProd`,
  `Ultrafilter.IsSelective.isHausdorff_map_pairEquiv_fubiniProd`, `Ultrafilter.fubiniTuple`,
  `Ultrafilter.not_rudinKeislerLe_fubiniTuple`, `Ultrafilter.IsSelective.isHausdorff_fubiniTuple`:
  Di Nasso–Forti's Hausdorffness theorem for selective ultrafilters and finite products of
  pairwise non-Rudin–Keisler-equivalent selective ultrafilters.
- `Ultrafilter.exists_not_rudinKeislerLe_and_not_isHausdorff`: Kunen's $\mathrm{ZFC}$
  construction of a Rudin–Keisler-incomparable pair of free non-Hausdorff ultrafilters on any
  infinite type.
- `Ultrafilter.exists_isHausdorff_nontrivial`, `Ultrafilter.exists_not_isHausdorff_nontrivial`:
  positive and negative witnesses on $\mathbb{N}$.

## Formalization Notes

None.

## References

* Marco Forti, *A topological interpretation of three Leibnizian principles within the
  functional extensions*, arXiv:1712.06901 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Cardinal Function Set

namespace Ultrafilter

section HausdorffBasic

variable {α : Type*}

private lemma map_eq_of_eqOn_mem {β : Type*} {U : Ultrafilter α} {f g : α → β}
    (h : {x : α | f x = g x} ∈ U) :
    Ultrafilter.map f U = Ultrafilter.map g U :=
  Ultrafilter.coe_injective (Filter.map_congr h)

private lemma eq_pure_of_not_isFree {U : Ultrafilter α} (hnf : ¬ U.IsFree) :
    ∃ a : α, U = pure a := by
  rcases U.le_cofinite_or_eq_pure with hcof | hp
  · exact (hnf ((isFree_iff U).mpr hcof)).elim
  · exact hp

private lemma isFree_iff_forall_ne_pure (U : Ultrafilter α) :
    U.IsFree ↔ ∀ a : α, U ≠ pure a := by
  refine ⟨fun hU a hEq ↦ not_isFree_pure a (hEq ▸ hU), fun hne ↦ ?_⟩
  rcases U.le_cofinite_or_eq_pure with hcof | ⟨a, ha⟩
  · exact (isFree_iff U).mpr hcof
  · exact (hne a ha).elim

private lemma image_mem_map {β : Type*} (π : α → β) {U : Ultrafilter α} {X : Set α}
    (hX : X ∈ U) :
    π '' X ∈ Ultrafilter.map π U :=
  Ultrafilter.mem_map.mpr (Filter.mem_of_superset hX (Set.subset_preimage_image π X))

/-- An ultrafilter $U$ on $\alpha$ is *Hausdorff* (satisfies property $(\mathsf{H})$) if for all
endomorphisms $f, g : \alpha \to \alpha$, equality of pushforwards
`Ultrafilter.map f U = Ultrafilter.map g U` holds if and only if `{x : α | f x = g x} ∈ U`. -/
def IsHausdorff (U : Ultrafilter α) : Prop :=
  ∀ f g : α → α, Ultrafilter.map f U = Ultrafilter.map g U ↔ {x : α | f x = g x} ∈ U

/-- Definitional equality characterizing `Ultrafilter.IsHausdorff`. -/
theorem isHausdorff_def (U : Ultrafilter α) :
    U.IsHausdorff =
      (∀ f g : α → α, Ultrafilter.map f U = Ultrafilter.map g U ↔ {x : α | f x = g x} ∈ U) :=
  rfl

/-- Logical equivalence unfolding `Ultrafilter.IsHausdorff`. -/
@[simp, grind =]
theorem isHausdorff_iff {U : Ultrafilter α} :
    U.IsHausdorff ↔
      ∀ f g : α → α, Ultrafilter.map f U = Ultrafilter.map g U ↔ {x : α | f x = g x} ∈ U :=
  Iff.rfl

/-- One-way implication characterization of `Ultrafilter.IsHausdorff`: the converse implication
from `{x : α | f x = g x} ∈ U` to `Ultrafilter.map f U = Ultrafilter.map g U` always holds. -/
theorem isHausdorff_iff_forall_imp {U : Ultrafilter α} :
    U.IsHausdorff ↔
      ∀ f g : α → α, Ultrafilter.map f U = Ultrafilter.map g U → {x : α | f x = g x} ∈ U := by
  rw [isHausdorff_iff]
  exact forall₂_congr fun _ _ ↦ ⟨fun h ↦ h.mp, fun h ↦ ⟨h, map_eq_of_eqOn_mem⟩⟩

/-- Every principal ultrafilter `pure a` on $\alpha$ is Hausdorff. -/
theorem isHausdorff_pure (a : α) : (pure a : Ultrafilter α).IsHausdorff := by
  rw [isHausdorff_iff_forall_imp]
  intro f g hmap
  have hmem : ({f a} : Set α) ∈ Ultrafilter.map g (pure a : Ultrafilter α) := by
    rw [← hmap, Ultrafilter.map_pure, Ultrafilter.mem_pure]
    exact Set.mem_singleton (f a)
  rw [Ultrafilter.map_pure, Ultrafilter.mem_pure, Set.mem_singleton_iff] at hmem
  simpa using hmem.symm

/-- Arbitrary-codomain equalizer theorem for Hausdorff ultrafilters: if `U : Ultrafilter α` is
Hausdorff and `f, g : α → β` satisfy `Ultrafilter.map f U = Ultrafilter.map g U` for any type
$\beta$, then `{x : α | f x = g x} ∈ U`. -/
theorem IsHausdorff.eqOn_mem_of_map_eq {α : Type*} {β : Type*} {U : Ultrafilter α}
    (hU : U.IsHausdorff) {f g : α → β} (hmap : Ultrafilter.map f U = Ultrafilter.map g U) :
    {x : α | f x = g x} ∈ U := by
  classical
  by_cases hfin : Finite α
  · have hnf : ¬ U.IsFree := fun hfree ↦ not_finite_iff_infinite.mpr hfree.infinite hfin
    obtain ⟨a, rfl⟩ := eq_pure_of_not_isFree hnf
    have hmem : ({f a} : Set β) ∈ Ultrafilter.map g (pure a : Ultrafilter α) := by
      rw [← hmap, Ultrafilter.map_pure, Ultrafilter.mem_pure]
      exact Set.mem_singleton (f a)
    rw [Ultrafilter.map_pure, Ultrafilter.mem_pure, Set.mem_singleton_iff] at hmem
    simpa using hmem.symm
  · have hinf : Infinite α := not_finite_iff_infinite.mp hfin
    let S : Set β := Set.range f ∪ Set.range g
    let φ : α ⊕ α → S := Sum.elim
      (fun x ↦ ⟨f x, Or.inl ⟨x, rfl⟩⟩)
      (fun x ↦ ⟨g x, Or.inr ⟨x, rfl⟩⟩)
    have hφ_surj : Surjective φ := by
      rintro ⟨y, ⟨x, rfl⟩ | ⟨x, rfl⟩⟩
      · exact ⟨Sum.inl x, rfl⟩
      · exact ⟨Sum.inr x, rfl⟩
    let ψ : S → α ⊕ α := surjInv hφ_surj
    have hψ_inj : Injective ψ := injective_surjInv hφ_surj
    have hcard_sum : #(α ⊕ α) = #α := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self (Cardinal.aleph0_le_mk α)]
    obtain ⟨e⟩ := Cardinal.eq.mp hcard_sum
    let ι : S → α := e ∘ ψ
    have hι_inj : Injective ι := e.injective.comp hψ_inj
    obtain ⟨a₀⟩ : Nonempty α := Filter.nonempty_of_neBot (f := (U : Filter α))
    let h : β → α := fun y ↦ if hy : y ∈ S then ι ⟨y, hy⟩ else a₀
    let f' : α → α := h ∘ f
    let g' : α → α := h ∘ g
    have hmap' : Ultrafilter.map f' U = Ultrafilter.map g' U := by
      dsimp only [f', g']
      rw [← U.map_map f h, hmap, U.map_map g h]
    have heq' : {x : α | f' x = g' x} ∈ U := ((isHausdorff_iff.mp hU) f' g').mp hmap'
    refine Filter.mem_of_superset heq' fun x hx ↦ ?_
    have hfxS : f x ∈ S := Or.inl ⟨x, rfl⟩
    have hgxS : g x ∈ S := Or.inr ⟨x, rfl⟩
    have hιeq : ι ⟨f x, hfxS⟩ = ι ⟨g x, hgxS⟩ := by
      simpa [f', g', h, dite_eq_left hfxS, dite_eq_left hgxS] using hx
    exact congrArg Subtype.val (hι_inj hιeq)

/-- Arbitrary-codomain property $(\mathsf{H})$ characterization for Hausdorff ultrafilters. -/
theorem IsHausdorff.map_eq_iff_eqOn_mem {α : Type*} {β : Type*} {U : Ultrafilter α}
    (hU : U.IsHausdorff) (f g : α → β) :
    Ultrafilter.map f U = Ultrafilter.map g U ↔ {x : α | f x = g x} ∈ U :=
  ⟨hU.eqOn_mem_of_map_eq, map_eq_of_eqOn_mem⟩

/-- Downward Rudin–Keisler closure of `Ultrafilter.IsHausdorff`: if $U \le_{\mathrm{RK}} V$ and
$V$ is Hausdorff, then $U$ is Hausdorff. -/
theorem IsHausdorff.of_rudinKeislerLe {α : Type*} {β : Type*}
    {U : Ultrafilter α} {V : Ultrafilter β}
    (hUV : U.RudinKeislerLe V) (hV : V.IsHausdorff) :
    U.IsHausdorff := by
  rcases rudinKeislerLe_iff.mp hUV with ⟨π, rfl⟩
  rw [isHausdorff_iff_forall_imp]
  intro f g hmap
  have hcomp : Ultrafilter.map (f ∘ π) V = Ultrafilter.map (g ∘ π) V := by
    rw [← V.map_map π f, ← V.map_map π g]
    exact hmap
  exact Ultrafilter.mem_map.mpr (hV.eqOn_mem_of_map_eq hcomp)

/-- Rudin–Keisler equivalence invariance of `Ultrafilter.IsHausdorff` across arbitrary types. -/
theorem RudinKeislerEquiv.isHausdorff_iff {α : Type*} {β : Type*}
    {U : Ultrafilter α} {V : Ultrafilter β} (h : U.RudinKeislerEquiv V) :
    U.IsHausdorff ↔ V.IsHausdorff :=
  ⟨fun hU ↦ hU.of_rudinKeislerLe h.rudinKeislerLe_symm,
    fun hV ↦ hV.of_rudinKeislerLe h.rudinKeislerLe⟩

/-- Bijection pushforward invariance of `Ultrafilter.IsHausdorff`. -/
theorem isHausdorff_map_equiv_iff {α : Type*} {β : Type*} (e : α ≃ β) {U : Ultrafilter α} :
    (Ultrafilter.map e U).IsHausdorff ↔ U.IsHausdorff :=
  (RudinKeislerEquiv.of_equiv e U).isHausdorff_iff

end HausdorffBasic

section GeneralPropertyH

variable {α β : Type*}

/-- Property $(\mathsf{H})$ holds unconditionally for every ultrafilter $U$ whenever the left map
$f$ is injective modulo $U$ (`Filter.IsInjMod`). -/
theorem eqOn_mem_of_map_eq_of_isInjMod {U : Ultrafilter α} {f g : α → β}
    (hf : (U : Filter α).IsInjMod f) (hmap : Ultrafilter.map f U = Ultrafilter.map g U) :
    {x : α | f x = g x} ∈ U := by
  classical
  rcases Filter.isInjMod_iff.mp hf with ⟨X, hXU, hinj⟩
  obtain ⟨x₀, _⟩ := Filter.nonempty_of_mem hXU
  let h : β → α := fun y ↦ if hy : ∃ x ∈ X, f x = y then hy.choose else x₀
  have hhf : {x : α | (h ∘ f) x = x} ∈ U := by
    refine Filter.mem_of_superset hXU fun x hx ↦ ?_
    have hex : ∃ x' ∈ X, f x' = f x := ⟨x, hx, rfl⟩
    have hdef : (h ∘ f) x = hex.choose := dite_eq_left hex
    exact hdef.trans (hinj hex.choose_spec.1 hx hex.choose_spec.2)
  have hmap_hf : Ultrafilter.map (h ∘ f) U = U :=
    (fixedPoints_mem_iff_map_eq_self (h ∘ f) U).mp hhf
  have hmap_hg : Ultrafilter.map (h ∘ g) U = U := by
    rw [← U.map_map g h, ← hmap, U.map_map f h, hmap_hf]
  have hhg : {x : α | h (g x) = x} ∈ U :=
    (fixedPoints_mem_iff_map_eq_self (h ∘ g) U).mpr hmap_hg
  have hg_img : g ⁻¹' (f '' X) ∈ U := by
    rw [← Ultrafilter.mem_map, ← hmap]
    exact image_mem_map f hXU
  refine Filter.mem_of_superset (Filter.inter_mem hhg hg_img) fun x ⟨hhgx, hximg⟩ ↦ ?_
  rcases hximg with ⟨x', hx', hfx'⟩
  have hex : ∃ w ∈ X, f w = g x := ⟨x', hx', hfx'⟩
  have hdef : h (g x) = hex.choose := dite_eq_left hex
  have hf_eq : f (h (g x)) = g x := hdef ▸ hex.choose_spec.2
  have h_eq : h (g x) = x := hhgx
  exact (congrArg f h_eq).symm.trans hf_eq

/-- Property $(\mathsf{H})$ holds unconditionally when the left map $f$ is injective. -/
theorem eqOn_mem_of_map_eq_of_injective_left {U : Ultrafilter α} {f g : α → β}
    (hf : Injective f) (hmap : Ultrafilter.map f U = Ultrafilter.map g U) :
    {x : α | f x = g x} ∈ U :=
  eqOn_mem_of_map_eq_of_isInjMod (Filter.isInjMod_of_injective (U : Filter α) hf) hmap

/-- Property $(\mathsf{H})$ holds unconditionally when the right map $g$ is injective. -/
theorem eqOn_mem_of_map_eq_of_injective_right {U : Ultrafilter α} {f g : α → β}
    (hg : Injective g) (hmap : Ultrafilter.map f U = Ultrafilter.map g U) :
    {x : α | f x = g x} ∈ U := by
  have heq := eqOn_mem_of_map_eq_of_injective_left hg hmap.symm
  exact Filter.mem_of_superset heq fun _ hx ↦ hx.symm

/-- Property $(\mathsf{H})$ holds unconditionally when the left map $f$ has finite range. -/
theorem eqOn_mem_of_map_eq_of_finite_range_left {U : Ultrafilter α} {f g : α → β}
    (hf : (Set.range f).Finite) (hmap : Ultrafilter.map f U = Ultrafilter.map g U) :
    {x : α | f x = g x} ∈ U := by
  have hrange : Set.range f ∈ Ultrafilter.map f U := by
    rw [Ultrafilter.mem_map, Set.preimage_range]
    exact Filter.univ_mem
  have hbi : (⋃ y ∈ Set.range f, ({y} : Set β)) ∈ Ultrafilter.map f U := by
    simpa only [Set.biUnion_of_singleton, Set.inter_univ] using hrange
  obtain ⟨y, _, hyf⟩ := (Ultrafilter.finite_biUnion_mem_iff hf).mp hbi
  have hyg : ({y} : Set β) ∈ Ultrafilter.map g U := hmap ▸ hyf
  exact Filter.mem_of_superset
    (Filter.inter_mem (Ultrafilter.mem_map.mp hyf) (Ultrafilter.mem_map.mp hyg))
    fun _ ⟨hx₁, hx₂⟩ ↦ hx₁.trans hx₂.symm

/-- Property $(\mathsf{H})$ holds unconditionally when the right map $g$ has finite range. -/
theorem eqOn_mem_of_map_eq_of_finite_range_right {U : Ultrafilter α} {f g : α → β}
    (hg : (Set.range g).Finite) (hmap : Ultrafilter.map f U = Ultrafilter.map g U) :
    {x : α | f x = g x} ∈ U := by
  have heq := eqOn_mem_of_map_eq_of_finite_range_left hg hmap.symm
  exact Filter.mem_of_superset heq fun _ hx ↦ hx.symm

/-- For any ultrafilter $U$, property $(\mathsf{H})$ holds whenever at least one of $f, g$ is
injective or has finite range. -/
theorem eqOn_mem_of_map_eq_of_injective_or_finite_range {U : Ultrafilter α} {f g : α → β}
    (h : Injective f ∨ (Set.range f).Finite ∨ Injective g ∨ (Set.range g).Finite) :
    Ultrafilter.map f U = Ultrafilter.map g U ↔ {x : α | f x = g x} ∈ U := by
  refine ⟨fun hmap ↦ ?_, map_eq_of_eqOn_mem⟩
  rcases h with hf_inj | hf_fin | hg_inj | hg_fin
  · exact eqOn_mem_of_map_eq_of_injective_left hf_inj hmap
  · exact eqOn_mem_of_map_eq_of_finite_range_left hf_fin hmap
  · exact eqOn_mem_of_map_eq_of_injective_right hg_inj hmap
  · exact eqOn_mem_of_map_eq_of_finite_range_right hg_fin hmap

end GeneralPropertyH

section NonHausdorffTensor

/-- For any free ultrafilter $U$ on $\alpha$, the self-Fubini product $U \cdot U$ on
$\alpha \times \alpha$ is not Hausdorff (witnessed by `Prod.fst` and `Prod.snd`). -/
theorem not_isHausdorff_fubiniProd_self {α : Type*} {U : Ultrafilter α} (hU : U.IsFree) :
    ¬ (U.fubiniProd U).IsHausdorff := by
  intro hH
  have hmap : Ultrafilter.map Prod.fst (U.fubiniProd U) =
      Ultrafilter.map Prod.snd (U.fubiniProd U) := by
    rw [map_fst_fubiniProd, map_snd_fubiniProd]
  have hdiag : {p : α × α | p.1 = p.2} ∈ U.fubiniProd U := hH.eqOn_mem_of_map_eq hmap
  rw [mem_fubiniProd_iff] at hdiag
  obtain ⟨i₀, hi₀⟩ := Filter.nonempty_of_mem hdiag
  have hsing : ({i₀} : Set α) ∈ U := Filter.mem_of_superset hi₀ fun _ hj ↦ hj.symm
  exact (isFree_iff_notMem_of_finite U).mp hU {i₀} (Set.finite_singleton i₀) hsing

/-- On any infinite type $\alpha$, there exists a free non-Hausdorff ultrafilter in
$\mathrm{ZFC}$. -/
theorem exists_isFree_and_not_isHausdorff {α : Type*} [Infinite α] :
    ∃ U : Ultrafilter α, U.IsFree ∧ ¬ U.IsHausdorff := by
  let H : Ultrafilter α := Filter.hyperfilter α
  have hH_free : H.IsFree := isFree_hyperfilter α
  have hprod_cof : ((H.fubiniProd H : Ultrafilter (α × α)) : Filter (α × α)) ≤ Filter.cofinite :=
    fubiniProd_le_cofinite_left ((isFree_iff H).mp hH_free)
  have hcard : #(α × α) = #α := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk α)]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let U : Ultrafilter α := Ultrafilter.map e (H.fubiniProd H)
  have hEq : U.RudinKeislerEquiv (H.fubiniProd H) := RudinKeislerEquiv.of_equiv e (H.fubiniProd H)
  exact ⟨U, (isFree_iff U).mpr (hEq.rudinKeislerLe_symm.le_cofinite hprod_cof),
    fun hU ↦ not_isHausdorff_fubiniProd_self hH_free (hEq.isHausdorff_iff.mp hU)⟩

end NonHausdorffTensor

section SelectiveAndFiniteProducts

private lemma exists_mem_notMem_of_ne {γ : Type*} {U V : Ultrafilter γ} (hne : U ≠ V) :
    ∃ S ∈ U, S ∉ V := by
  by_contra! hall
  apply hne
  ext S
  rcases U.mem_or_compl_mem S with hSU | hScU
  · exact ⟨fun h ↦ hall S h, fun _ ↦ hSU⟩
  · refine ⟨fun hSU ↦ (U.empty_notMem ?_).elim, fun hSV ↦ (V.empty_notMem ?_).elim⟩
    · simpa using Filter.inter_mem hSU hScU
    · simpa using Filter.inter_mem hSV (hall Sᶜ hScU)

/-- Every selective ultrafilter on $\mathbb{N}$ is Hausdorff. -/
theorem IsSelective.isHausdorff {U : Ultrafilter ℕ} (hU : U.IsSelective) : U.IsHausdorff := by
  rw [isHausdorff_iff_forall_imp]
  intro f g hmap
  rcases (isSelective_iff.mp hU).2 f with hb | hinj
  · rcases Filter.isBoundedMod_iff.mp hb with ⟨c, hc⟩
    have hle_map : Set.Iic c ∈ Ultrafilter.map f U := by
      rw [Ultrafilter.mem_map]
      exact hc
    have hbi : (⋃ y ∈ Set.Iic c, ({y} : Set ℕ)) ∈ Ultrafilter.map f U := by
      simpa only [Set.biUnion_of_singleton, Set.inter_univ] using hle_map
    obtain ⟨y, _, hyf⟩ := (Ultrafilter.finite_biUnion_mem_iff (Set.finite_le_nat c)).mp hbi
    have hyg : ({y} : Set ℕ) ∈ Ultrafilter.map g U := hmap ▸ hyf
    exact Filter.mem_of_superset
      (Filter.inter_mem (Ultrafilter.mem_map.mp hyf) (Ultrafilter.mem_map.mp hyg))
      fun _ ⟨hx₁, hx₂⟩ ↦ hx₁.trans hx₂.symm
  · exact eqOn_mem_of_map_eq_of_isInjMod hinj hmap

/-- Ramsey diagonal intersection property of selective ultrafilters on $\mathbb{N}$: for every
sequence $(T_n)_{n \in \mathbb{N}}$ of members of $U$, there exists $A \in U$ such that
$j \in T_i$ whenever $i, j \in A$ with $i < j$. -/
theorem IsSelective.exists_diagonal_mem {U : Ultrafilter ℕ} (hU : U.IsSelective)
    (T : ℕ → Set ℕ) (hT : ∀ n : ℕ, T n ∈ U) :
    ∃ A ∈ U, ∀ i ∈ A, ∀ j ∈ A, i < j → j ∈ T i := by
  classical
  let T' : ℕ → Set ℕ := fun n ↦ ⋂ k ≤ n, T k
  have hT'U : ∀ n : ℕ, T' n ∈ U := fun n ↦
    (Filter.biInter_mem (Set.finite_le_nat n)).mpr fun k _ ↦ hT k
  have hT'_anti : Antitone T' := fun m n hmn x hx ↦
    Set.mem_iInter₂.mpr fun k hk ↦ Set.mem_iInter₂.mp hx k (hk.trans hmn)
  have hT'_sub : ∀ n : ℕ, T' n ⊆ T n := fun n _ hx ↦ Set.mem_iInter₂.mp hx n le_rfl
  obtain ⟨X, hXU, hXfin⟩ := (isPPoint_iff_pseudointersection.mp hU.isPPoint).2 T' hT'U
  let b : ℕ → ℕ := fun m ↦ Nat.rec 0
    (fun k prev ↦ max (prev + 1) (((hXfin prev).toFinset.sup id) + 1)) m
  have hb_strict : StrictMono b := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hb_gt_id : ∀ m : ℕ, m ≤ b m := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hb_strict (Nat.lt_succ_self k)))
  have hb_mem : ∀ m j : ℕ, b (m + 1) ≤ j → j ∈ X → j ∈ T' (b m) := fun m j hj hjX ↦ by
    by_contra hjT
    have hj_fin : j ∈ (hXfin (b m)).toFinset := (hXfin (b m)).mem_toFinset.mpr ⟨hjX, hjT⟩
    have hj_le : j ≤ (hXfin (b m)).toFinset.sup id := Finset.le_sup (f := id) hj_fin
    have hlt : (hXfin (b m)).toFinset.sup id + 1 ≤ b (m + 1) := le_max_right _ _
    omega
  let I : ℕ → Set ℕ := fun m ↦ Set.Ico (b m) (b (m + 1))
  have hpart : Filter.IsFiniteNatPartition I := by
    refine Filter.isFiniteNatPartition_iff.mpr ⟨fun m ↦ Set.finite_Ico _ _, fun m n hne ↦ ?_, ?_⟩
    · have hmono : ∀ a c : ℕ, a < c → Disjoint (I a) (I c) := fun a c hac ↦
        Set.disjoint_left.mpr fun x hxa hxc ↦ by
          have : b (a + 1) ≤ b c := hb_strict.monotone (Nat.succ_le_of_lt hac)
          have : x < b (a + 1) := hxa.2
          have : b c ≤ x := hxc.1
          omega
      exact (lt_or_gt_of_ne hne).elim (hmono m n) fun h ↦ (hmono n m h).symm
    · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
      have hex : ∃ m : ℕ, x < b (m + 1) :=
        ⟨x, lt_of_lt_of_le (Nat.lt_succ_self x) (hb_gt_id (x + 1))⟩
      refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
      cases hm : Nat.find hex with
      | zero => simp [b]
      | succ d =>
        have hlt : d < Nat.find hex := hm.symm ▸ Nat.lt_succ_self d
        exact not_lt.mp (Nat.find_min hex hlt)
  obtain ⟨Y, hYU, hYcard⟩ :=
    (isQPoint_iff_forall_finite_partition_selector.mp hU.isQPoint).2 I hpart
  let Y₀ : Set ℕ := ⋃ k : ℕ, Y ∩ I (2 * k)
  let Y₁ : Set ℕ := ⋃ k : ℕ, Y ∩ I (2 * k + 1)
  have hcov : Y₀ ∪ Y₁ = Y := by
    ext x
    simp only [Y₀, Y₁, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨?_, fun hxY ↦ ?_⟩
    · rintro (⟨k, hxY, _⟩ | ⟨k, hxY, _⟩) <;> exact hxY
    · obtain ⟨m, hxm⟩ :=
        Set.mem_iUnion.mp ((Filter.isFiniteNatPartition_iff.mp hpart).2.2 ▸ Set.mem_univ x)
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · exact Or.inl ⟨k, hxY, hxm⟩
      · exact Or.inr ⟨k, hxY, hxm⟩
  have finish : ∀ (p : ℕ), (⋃ k : ℕ, Y ∩ I (2 * k + p)) ∈ U →
      ∃ A ∈ U, ∀ i ∈ A, ∀ j ∈ A, i < j → j ∈ T i := fun p hpU ↦ by
    refine ⟨X ∩ ⋃ k : ℕ, Y ∩ I (2 * k + p), Filter.inter_mem hXU hpU, fun i hi j hj hij ↦ ?_⟩
    rcases Set.mem_iUnion.mp hi.2 with ⟨k₁, hiY, hiI⟩
    rcases Set.mem_iUnion.mp hj.2 with ⟨k₂, hjY, hjI⟩
    have hk_ne : k₁ ≠ k₂ := fun hEq ↦ by
      subst hEq
      have hne : i ≠ j := ne_of_lt hij
      exact hne ((Set.ncard_le_one_iff ((Set.finite_Ico _ _).subset Set.inter_subset_right)).mp
        (hYcard (2 * k₁ + p)) ⟨hiY, hiI⟩ ⟨hjY, hjI⟩)
    have hk_lt : k₁ < k₂ := by
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · exact hlt
      · have hle : b (2 * k₂ + p + 1) ≤ b (2 * k₁ + p) :=
          hb_strict.monotone (by omega : 2 * k₂ + p + 1 ≤ 2 * k₁ + p)
        have h1 : j < b (2 * k₂ + p + 1) := hjI.2
        have h2 : b (2 * k₁ + p) ≤ i := hiI.1
        omega
    have hstep : b (2 * k₁ + p + 2) ≤ b (2 * k₂ + p) :=
      hb_strict.monotone (by omega : 2 * k₁ + p + 2 ≤ 2 * k₂ + p)
    have hj_ge : b (2 * k₁ + p + 1 + 1) ≤ j := hstep.trans hjI.1
    have hj_T' : j ∈ T' (b (2 * k₁ + p + 1)) := hb_mem (2 * k₁ + p + 1) j hj_ge hj.1
    have hi_le : i ≤ b (2 * k₁ + p + 1) := le_of_lt hiI.2
    exact hT'_sub i (hT'_anti hi_le hj_T')
  rcases Ultrafilter.union_mem_iff.mp (hcov ▸ hYU) with h0 | h1
  · exact finish 0 (by simpa only [Nat.add_zero] using h0)
  · exact finish 1 h1

/-- **Frolík's Discrete Separation Lemma**: if a sequence
$F : \mathbb{N} \to \mathrm{Ultrafilter}\;\gamma$ converges along a selective ultrafilter $U$ to
$L$ and $F(i) \neq L$ for $U$-almost all $i$, then there exist $A \in U$ and pairwise disjoint
sets $E_i \in F(i)$ ($i \in A$). -/
theorem IsSelective.exists_pairwise_disjoint_of_tendsto_ne {γ : Type*}
    {U : Ultrafilter ℕ} (hU : U.IsSelective)
    (F : ℕ → Ultrafilter γ) (L : Ultrafilter γ)
    (hL : ∀ S : Set γ, S ∈ L ↔ {i : ℕ | S ∈ F i} ∈ U)
    (hne : {i : ℕ | F i ≠ L} ∈ U) :
    ∃ A ∈ U, ∃ E : ℕ → Set γ,
      (∀ i ∈ A, E i ∈ F i) ∧ A.Pairwise (fun i j ↦ Disjoint (E i) (E j)) := by
  classical
  have hex : ∀ i : ℕ, ∃ S : Set γ, S ∈ F i ∧ (F i ≠ L → S ∉ L) := fun i ↦ by
    by_cases hi : F i = L
    · exact ⟨Set.univ, Filter.univ_mem, fun hne' ↦ (hne' hi).elim⟩
    · obtain ⟨S, hSF, hSL⟩ := exists_mem_notMem_of_ne hi
      exact ⟨S, hSF, fun _ ↦ hSL⟩
  choose C hCF hCL using hex
  let T : ℕ → Set ℕ := fun i ↦ if F i ≠ L then {j : ℕ | (C i)ᶜ ∈ F j} else Set.univ
  have hTU : ∀ i : ℕ, T i ∈ U := fun i ↦ by
    dsimp only [T]
    split_ifs with hi
    · exact (hL (C i)ᶜ).mp (Ultrafilter.compl_mem_iff_notMem.mpr (hCL i hi))
    · exact Filter.univ_mem
  obtain ⟨A₀, hA₀U, hdiag⟩ := hU.exists_diagonal_mem T hTU
  let A : Set ℕ := A₀ ∩ {i : ℕ | F i ≠ L}
  have hAU : A ∈ U := Filter.inter_mem hA₀U hne
  let E : ℕ → Set γ := fun j ↦ C j ∩ ⋂ i ∈ (Finset.range j).filter (· ∈ A), (C i)ᶜ
  refine ⟨A, hAU, E, fun j hj ↦ ?_, fun i hi j hj hij ↦ ?_⟩
  · refine Filter.inter_mem (hCF j) ((Filter.biInter_finset_mem _).mpr fun i hi ↦ ?_)
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have hjT : j ∈ T i := hdiag i hi.2.1 j hj.1 hi.1
    have hne_i : F i ≠ L := hi.2.2
    dsimp only [T] at hjT
    rw [ite_eq_left hne_i] at hjT
    exact hjT
  · have hmono : ∀ {a b : ℕ}, a ∈ A → b ∈ A → a < b → Disjoint (E a) (E b) := by
      intro a b ha _ hab
      refine Set.disjoint_left.mpr fun x hxa hxb ↦ ?_
      have hmem_range : a ∈ (Finset.range b).filter (· ∈ A) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hab, ha⟩
      exact (Set.mem_iInter₂.mp hxb.2 a hmem_range) hxa.1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hmono hi hj hlt
    · exact (hmono hj hi hgt).symm

private lemma IsSelective.rudinKeislerLe_of_tendsto_ne {γ : Type*}
    {U : Ultrafilter ℕ} (hU : U.IsSelective)
    (F : ℕ → Ultrafilter γ) (L : Ultrafilter γ)
    (hL : ∀ S : Set γ, S ∈ L ↔ {i : ℕ | S ∈ F i} ∈ U)
    (hne : {i : ℕ | F i ≠ L} ∈ U) :
    U.RudinKeislerLe L := by
  classical
  obtain ⟨A, hAU, E, hEF, hdisj⟩ :=
    hU.exists_pairwise_disjoint_of_tendsto_ne F L hL hne
  let π : γ → ℕ := fun x ↦ if hx : ∃ i ∈ A, x ∈ E i then hx.choose else 0
  refine rudinKeislerLe_iff.mpr ⟨π, ?_⟩
  ext S
  rw [Ultrafilter.mem_map, hL (π ⁻¹' S)]
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · refine Filter.mem_of_superset (Filter.inter_mem hAU hS) fun i ⟨hiA, hiF⟩ ↦ ?_
    obtain ⟨x, hxpre, hxE⟩ := Filter.nonempty_of_mem (Filter.inter_mem hiF (hEF i hiA))
    have hex : ∃ k ∈ A, x ∈ E k := ⟨i, hiA, hxE⟩
    have hEq : hex.choose = i := by
      by_contra hne_k
      exact Set.disjoint_left.mp (hdisj hex.choose_spec.1 hiA hne_k) hex.choose_spec.2 hxE
    have hπ : π x = i := (dite_eq_left hex).trans hEq
    simpa only [Set.mem_preimage, hπ] using hxpre
  · refine Filter.mem_of_superset (Filter.inter_mem hAU hS) fun i ⟨hiA, hiS⟩ ↦ ?_
    refine Filter.mem_of_superset (hEF i hiA) fun x hxE ↦ ?_
    have hex : ∃ k ∈ A, x ∈ E k := ⟨i, hiA, hxE⟩
    have hEq : hex.choose = i := by
      by_contra hne_k
      exact Set.disjoint_left.mp (hdisj hex.choose_spec.1 hiA hne_k) hex.choose_spec.2 hxE
    have hπ : π x = i := (dite_eq_left hex).trans hEq
    simpa only [Set.mem_preimage, hπ] using hiS

/-- A weak $p$-point $U$ that is Rudin–Keisler below neither $V$ nor $W$ (with countable index
type $\beta$) cannot be Rudin–Keisler below the Fubini product $V \cdot W$. -/
theorem IsWeakPPoint.not_rudinKeislerLe_fubiniProd {α β γ : Type*} [Countable β]
    {U : Ultrafilter α} (hU : U.IsWeakPPoint) {V : Ultrafilter β} {W : Ultrafilter γ}
    (hUV : ¬ U.RudinKeislerLe V) (hUW : ¬ U.RudinKeislerLe W) :
    ¬ U.RudinKeislerLe (V.fubiniProd W) := by
  classical
  rintro hRK
  rcases rudinKeislerLe_iff.mp hRK with ⟨f, hmap⟩
  let F : β → Ultrafilter α := fun b ↦ Ultrafilter.map (fun c ↦ f (b, c)) W
  have hF_ne : ∀ b : β, F b ≠ U := fun b hEq ↦
    hUW (rudinKeislerLe_iff.mpr ⟨fun c ↦ f (b, c), hEq⟩)
  let P : Set β := {b : β | ∃ a : α, F b = pure a}
  rcases V.mem_or_compl_mem P with hPV | hPcV
  · obtain ⟨a₀⟩ : Nonempty α := Filter.nonempty_of_neBot (f := (U : Filter α))
    let g : β → α := fun b ↦ if hb : b ∈ P then hb.choose else a₀
    have hg_eq : ∀ b ∈ P, F b = pure (g b) := fun b hb ↦ by
      simpa only [g, dite_eq_left hb] using hb.choose_spec
    refine hUV (rudinKeislerLe_iff.mpr ⟨g, ?_⟩)
    ext S
    rw [Ultrafilter.mem_map, ← hmap, Ultrafilter.mem_map, mem_fubiniProd_iff]
    refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
    · refine Filter.mem_of_superset (Filter.inter_mem hPV hS) fun b ⟨hbP, hbg⟩ ↦ ?_
      change S ∈ F b
      rw [hg_eq b hbP, Ultrafilter.mem_pure]
      exact hbg
    · refine Filter.mem_of_superset (Filter.inter_mem hPV hS) fun b ⟨hbP, hbF⟩ ↦ ?_
      have hmem : S ∈ F b := hbF
      rw [hg_eq b hbP, Ultrafilter.mem_pure] at hmem
      exact hmem
  · have hPc_ne : Pᶜ.Nonempty := Filter.nonempty_of_mem hPcV
    have : Nonempty ↥Pᶜ := hPc_ne.to_subtype
    obtain ⟨seq, hseq⟩ := exists_surjective_nat ↥Pᶜ
    let Q : ℕ → Ultrafilter α := fun n ↦ F (seq n).val
    have hQ : ∀ n : ℕ, (Q n).IsFree ∧ Q n ≠ U := fun n ↦
      ⟨(isFree_iff_forall_ne_pure (Q n)).mpr fun a hEq ↦ (seq n).property ⟨a, hEq⟩, hF_ne
          (seq n).val⟩
    obtain ⟨X, hXU, hnotX⟩ := (isWeakPPoint_iff.mp hU).2 Q hQ
    have hXU_prod : {b : β | X ∈ F b} ∈ V := by
      have hpre : f ⁻¹' X ∈ V.fubiniProd W := by rw [← Ultrafilter.mem_map, hmap]; exact hXU
      exact mem_fubiniProd_iff.mp hpre
    obtain ⟨b, hbF, hbPc⟩ := Filter.nonempty_of_mem (Filter.inter_mem hXU_prod hPcV)
    obtain ⟨n, hn⟩ := hseq ⟨b, hbPc⟩
    exact hnotX n (by rw [show Q n = F b from congrArg F (congrArg Subtype.val hn)]; exact hbF)

private lemma not_mem_of_tendsto_disjoint {γ : Type*} {U : Ultrafilter ℕ}
    {F G : ℕ → Ultrafilter γ} {M : Ultrafilter γ}
    (hF : ∀ S : Set γ, S ∈ M ↔ {i : ℕ | S ∈ F i} ∈ U)
    (hG : ∀ S : Set γ, S ∈ M ↔ {i : ℕ | S ∈ G i} ∈ U)
    (hFU_ne : {i : ℕ | F i ≠ M} ∈ U) (hGU_ne : {i : ℕ | G i ≠ M} ∈ U)
    (hFG_ne : {i : ℕ | F i ≠ G i} ∈ U)
    (hdiag_fn : ∀ (T : ℕ → Set ℕ), (∀ n : ℕ, T n ∈ U) →
      ∃ A ∈ U, ∀ i ∈ A, ∀ j ∈ A, i < j → j ∈ T i) :
    False := by
  classical
  let A₀ : Set ℕ := {i : ℕ | F i ≠ M ∧ G i ≠ M ∧ F i ≠ G i}
  have hA₀U : A₀ ∈ U := Filter.inter_mem hFU_ne (Filter.inter_mem hGU_ne hFG_ne)
  have hex_sep : ∀ i : ℕ, ∃ S₁ S₂ : Set γ,
      S₁ ∈ F i ∧ S₂ ∈ G i ∧ (i ∈ A₀ → S₁ ∉ M ∧ S₂ ∉ M ∧ Disjoint S₁ S₂) := fun i ↦ by
    by_cases hi : i ∈ A₀
    · obtain ⟨C₁, hC₁F, hC₁M⟩ := exists_mem_notMem_of_ne hi.1
      obtain ⟨C₂, hC₂G, hC₂M⟩ := exists_mem_notMem_of_ne hi.2.1
      obtain ⟨D, hDF, hDG⟩ := exists_mem_notMem_of_ne hi.2.2
      refine ⟨C₁ ∩ D, C₂ ∩ Dᶜ, Filter.inter_mem hC₁F hDF,
        Filter.inter_mem hC₂G (Ultrafilter.compl_mem_iff_notMem.mpr hDG), fun _ ↦
          ⟨fun h ↦ hC₁M (Filter.mem_of_superset h Set.inter_subset_left),
           fun h ↦ hC₂M (Filter.mem_of_superset h Set.inter_subset_left),
           Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₂.2 hx₁.2⟩⟩
    · exact ⟨Set.univ, Set.univ, Filter.univ_mem, Filter.univ_mem, fun h ↦ (hi h).elim⟩
  choose SF SG hSF_mem hSG_mem hS_prop using hex_sep
  let T : ℕ → Set ℕ := fun i ↦
    if i ∈ A₀ then
      {j : ℕ | (SF i)ᶜ ∈ F j} ∩ {j : ℕ | (SF i)ᶜ ∈ G j} ∩
        ({j : ℕ | (SG i)ᶜ ∈ F j} ∩ {j : ℕ | (SG i)ᶜ ∈ G j})
    else Set.univ
  have hTU : ∀ i : ℕ, T i ∈ U := fun i ↦ by
    dsimp only [T]
    split_ifs with hi
    · have hSFc : (SF i)ᶜ ∈ M := Ultrafilter.compl_mem_iff_notMem.mpr (hS_prop i hi).1
      have hSGc : (SG i)ᶜ ∈ M := Ultrafilter.compl_mem_iff_notMem.mpr (hS_prop i hi).2.1
      exact Filter.inter_mem (Filter.inter_mem ((hF _).mp hSFc) ((hG _).mp hSFc))
        (Filter.inter_mem ((hF _).mp hSGc) ((hG _).mp hSGc))
    · exact Filter.univ_mem
  obtain ⟨A₁, hA₁U, hdiag⟩ := hdiag_fn T hTU
  let A : Set ℕ := A₀ ∩ A₁
  have hAU : A ∈ U := Filter.inter_mem hA₀U hA₁U
  let EF : ℕ → Set γ := fun j ↦ SF j ∩ ⋂ i ∈ (Finset.range j).filter (· ∈ A), (SF i)ᶜ ∩ (SG i)ᶜ
  let EG : ℕ → Set γ := fun j ↦ SG j ∩ ⋂ i ∈ (Finset.range j).filter (· ∈ A), (SF i)ᶜ ∩ (SG i)ᶜ
  have hEF_mem : ∀ j ∈ A, EF j ∈ F j := fun j hj ↦ by
    refine Filter.inter_mem (hSF_mem j) ((Filter.biInter_finset_mem _).mpr fun i hi ↦ ?_)
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have hjT : j ∈ T i := hdiag i hi.2.2 j hj.2 hi.1
    simp only [T, hi.2.1, ↓reduceIte] at hjT
    exact Filter.inter_mem hjT.1.1 hjT.2.1
  have hEG_mem : ∀ j ∈ A, EG j ∈ G j := fun j hj ↦ by
    refine Filter.inter_mem (hSG_mem j) ((Filter.biInter_finset_mem _).mpr fun i hi ↦ ?_)
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have hjT : j ∈ T i := hdiag i hi.2.2 j hj.2 hi.1
    simp only [T, hi.2.1, ↓reduceIte] at hjT
    exact Filter.inter_mem hjT.1.2 hjT.2.2
  have hDisj_FG : ∀ i ∈ A, ∀ j ∈ A, Disjoint (EF i) (EG j) := by
    intro i hi j hj
    rcases lt_trichotomy i j with hij | rfl | hji
    · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
      have hmem : i ∈ (Finset.range j).filter (· ∈ A) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hij, hi⟩
      exact (Set.mem_iInter₂.mp hxj.2 i hmem).1 hxi.1
    · exact (hS_prop i hi.1).2.2.mono Set.inter_subset_left Set.inter_subset_left
    · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
      have hmem : j ∈ (Finset.range i).filter (· ∈ A) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hji, hj⟩
      exact (Set.mem_iInter₂.mp hxi.2 j hmem).2 hxj.1
  let UF : Set γ := ⋃ i ∈ A, EF i
  have hUF_M : UF ∈ M := by
    rw [hF]
    refine Filter.mem_of_superset hAU fun i hi ↦
      Filter.mem_of_superset (hEF_mem i hi) (Set.subset_biUnion_of_mem hi)
  have hUF_not_M : UF ∉ M := by
    rw [hG]
    intro hmem
    obtain ⟨j, hjG, hjA⟩ := Filter.nonempty_of_mem (Filter.inter_mem hmem hAU)
    obtain ⟨x, hxUF, hxEG⟩ := Filter.nonempty_of_mem (Filter.inter_mem hjG (hEG_mem j hjA))
    rcases Set.mem_iUnion₂.mp hxUF with ⟨i, hiA, hxEF⟩
    exact Set.disjoint_left.mp (hDisj_FG i hiA j hjA) hxEF hxEG
  exact hUF_not_M hUF_M

/-- **Di Nasso–Forti Product Theorem** (one-step version): if $U$ is selective on $\mathbb{N}$,
$W$ is a Hausdorff ultrafilter on $\beta$, and $\neg (U \le_{\mathrm{RK}} W)$, then the Fubini
product $U \cdot W$ is Hausdorff. -/
theorem IsSelective.isHausdorff_fubiniProd_of_isHausdorff {β : Type*}
    {U : Ultrafilter ℕ} (hU : U.IsSelective) {W : Ultrafilter β} (hW : W.IsHausdorff)
    (hUW : ¬ U.RudinKeislerLe W) :
    (U.fubiniProd W).IsHausdorff := by
  rw [isHausdorff_iff_forall_imp]
  intro f g hmap
  let M : Ultrafilter (ℕ × β) := Ultrafilter.map f (U.fubiniProd W)
  let F : ℕ → Ultrafilter (ℕ × β) := fun i ↦ Ultrafilter.map (fun b ↦ f (i, b)) W
  let G : ℕ → Ultrafilter (ℕ × β) := fun i ↦ Ultrafilter.map (fun b ↦ g (i, b)) W
  have hF_lim : ∀ S : Set (ℕ × β), S ∈ M ↔ {i : ℕ | S ∈ F i} ∈ U := fun S ↦ by
    dsimp only [M, F]
    rw [Ultrafilter.mem_map, mem_fubiniProd_iff]
    rfl
  have hG_lim : ∀ S : Set (ℕ × β), S ∈ M ↔ {i : ℕ | S ∈ G i} ∈ U := fun S ↦ by
    dsimp only [M, G]
    rw [hmap, Ultrafilter.mem_map, mem_fubiniProd_iff]
    rfl
  have hFG_eq : {i : ℕ | F i = G i} ∈ U := by
    rcases U.mem_or_compl_mem {i : ℕ | F i = M} with hFM | hFM_ne <;>
      rcases U.mem_or_compl_mem {i : ℕ | G i = M} with hGM | hGM_ne
    · refine Filter.mem_of_superset (Filter.inter_mem hFM hGM) fun i ⟨hiF, hiG⟩ ↦
        hiF.trans hiG.symm
    · obtain ⟨i₀, hi₀⟩ := Filter.nonempty_of_mem hFM
      have hMW : M.RudinKeislerLe W := rudinKeislerLe_iff.mpr ⟨fun b ↦ f (i₀, b), hi₀⟩
      have hUM : U.RudinKeislerLe M :=
        hU.rudinKeislerLe_of_tendsto_ne G M hG_lim hGM_ne
      exact (hUW (hUM.trans hMW)).elim
    · obtain ⟨i₀, hi₀⟩ := Filter.nonempty_of_mem hGM
      have hMW : M.RudinKeislerLe W := rudinKeislerLe_iff.mpr ⟨fun b ↦ g (i₀, b), hi₀⟩
      have hUM : U.RudinKeislerLe M :=
        hU.rudinKeislerLe_of_tendsto_ne F M hF_lim hFM_ne
      exact (hUW (hUM.trans hMW)).elim
    · rcases U.mem_or_compl_mem {i : ℕ | F i = G i} with hFG | hFG_ne
      · exact hFG
      · exact (not_mem_of_tendsto_disjoint hF_lim hG_lim hFM_ne hGM_ne hFG_ne
          hU.exists_diagonal_mem).elim
  rw [mem_fubiniProd_iff]
  refine Filter.mem_of_superset hFG_eq fun i hi ↦ ?_
  exact hW.eqOn_mem_of_map_eq hi

/-- For selective ultrafilters $U, V$ on $\mathbb{N}$ that are not Rudin–Keisler equivalent,
their Fubini product $U \cdot V$ is Hausdorff. -/
theorem IsSelective.isHausdorff_fubiniProd {U V : Ultrafilter ℕ}
    (hU : U.IsSelective) (hV : V.IsSelective) (hUV : ¬ U.RudinKeislerEquiv V) :
    (U.fubiniProd V).IsHausdorff :=
  hU.isHausdorff_fubiniProd_of_isHausdorff hV.isHausdorff fun hle ↦
    hUV (hV.rudinKeislerMinimal hU.le_cofinite hle)

/-- For selective ultrafilters $U, V$ on $\mathbb{N}$ that are not Rudin–Keisler equivalent,
the Cantor-paired Fubini product `Ultrafilter.map Nat.pairEquiv (U.fubiniProd V)` on $\mathbb{N}$
is Hausdorff. -/
theorem IsSelective.isHausdorff_map_pairEquiv_fubiniProd {U V : Ultrafilter ℕ}
    (hU : U.IsSelective) (hV : V.IsSelective) (hUV : ¬ U.RudinKeislerEquiv V) :
    (Ultrafilter.map Nat.pairEquiv (U.fubiniProd V)).IsHausdorff :=
  (isHausdorff_map_equiv_iff Nat.pairEquiv).mpr (hU.isHausdorff_fubiniProd hV hUV)

/-- Finite iterated Fubini product of an $n$-tuple of ultrafilters on $\mathbb{N}$, producing an
ultrafilter on `Fin n → ℕ`. -/
def fubiniTuple : ∀ {n : ℕ}, (Fin n → Ultrafilter ℕ) → Ultrafilter (Fin n → ℕ)
  | 0, _ => pure Fin.elim0
  | _ + 1, U => ((U 0).fubiniProd (fubiniTuple (U ∘ Fin.succ))).map (fun p ↦ Fin.cons p.1 p.2)

/-- Base case (`n = 0`) of `Ultrafilter.fubiniTuple`. -/
@[simp, grind =]
theorem fubiniTuple_zero (U : Fin 0 → Ultrafilter ℕ) :
    fubiniTuple U = pure Fin.elim0 :=
  rfl

/-- Inductive step (`n + 1`) of `Ultrafilter.fubiniTuple`. -/
@[simp, grind =]
theorem fubiniTuple_succ {n : ℕ} (U : Fin (n + 1) → Ultrafilter ℕ) :
    fubiniTuple U =
      ((U 0).fubiniProd (fubiniTuple (U ∘ Fin.succ))).map (fun p ↦ Fin.cons p.1 p.2) :=
  rfl

private def consEquivNat (n : ℕ) : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, f ∘ Fin.succ)
  left_inv p := by ext <;> simp
  right_inv f := funext (Fin.cases (Fin.cons_zero _ _) (fun i ↦ Fin.cons_succ _ _ i))

/-- A weak $p$-point $V$ that is not Rudin–Keisler below any factor $U_i$ ($i < n$) cannot be
Rudin–Keisler below the finite iterated Fubini product `fubiniTuple U`. -/
theorem not_rudinKeislerLe_fubiniTuple {α : Type*} {V : Ultrafilter α} (hV : V.IsWeakPPoint)
    {n : ℕ} {U : Fin n → Ultrafilter ℕ} (hnot : ∀ i : Fin n, ¬ V.RudinKeislerLe (U i)) :
    ¬ V.RudinKeislerLe (fubiniTuple U) := by
  induction n with
  | zero =>
    rw [fubiniTuple_zero]
    exact not_rudinKeislerLe_pure_of_le_cofinite hV.le_cofinite Fin.elim0
  | succ k ih =>
    rw [fubiniTuple_succ]
    have hmap_eq : Ultrafilter.map (fun p ↦ Fin.cons p.1 p.2)
        ((U 0).fubiniProd (fubiniTuple (U ∘ Fin.succ))) =
        Ultrafilter.map (consEquivNat k) ((U 0).fubiniProd (fubiniTuple (U ∘ Fin.succ))) :=
      rfl
    rw [hmap_eq]
    have hEquiv : (Ultrafilter.map (consEquivNat k)
        ((U 0).fubiniProd (fubiniTuple (U ∘ Fin.succ)))).RudinKeislerEquiv
        ((U 0).fubiniProd (fubiniTuple (U ∘ Fin.succ))) :=
      RudinKeislerEquiv.of_equiv (consEquivNat k) _
    intro hle
    have hle' : V.RudinKeislerLe ((U 0).fubiniProd (fubiniTuple (U ∘ Fin.succ))) :=
      (hEquiv.rudinKeislerLe_congr_right).mp hle
    exact hV.not_rudinKeislerLe_fubiniProd (hnot 0)
      (ih (fun i ↦ hnot (Fin.succ i))) hle'

/-- **Di Nasso–Forti Finite Product Theorem**: any finite Fubini product `fubiniTuple U` of
pairwise non-Rudin–Keisler-equivalent selective ultrafilters on $\mathbb{N}$ is Hausdorff. -/
theorem IsSelective.isHausdorff_fubiniTuple {n : ℕ} {U : Fin n → Ultrafilter ℕ}
    (hU : ∀ i : Fin n, (U i).IsSelective)
    (hpair : Pairwise (fun i j ↦ ¬ (U i).RudinKeislerEquiv (U j))) :
    (fubiniTuple U).IsHausdorff := by
  induction n with
  | zero =>
    rw [fubiniTuple_zero]
    exact isHausdorff_pure Fin.elim0
  | succ k ih =>
    rw [fubiniTuple_succ]
    have htail_H : (fubiniTuple (U ∘ Fin.succ)).IsHausdorff :=
      ih (fun i ↦ hU (Fin.succ i)) fun i j hij ↦ hpair (Fin.succ_injective _ |>.ne hij)
    have hnot_head : ∀ i : Fin k, ¬ (U 0).RudinKeislerLe (U (Fin.succ i)) := fun i hle ↦
      hpair (Fin.succ_ne_zero i).symm
        ((hU (Fin.succ i)).rudinKeislerMinimal (hU 0).le_cofinite hle)
    have hnot_tail : ¬ (U 0).RudinKeislerLe (fubiniTuple (U ∘ Fin.succ)) :=
      not_rudinKeislerLe_fubiniTuple (hU 0).isPPoint.isWeakPPoint hnot_head
    have hprod_H : ((U 0).fubiniProd (fubiniTuple (U ∘ Fin.succ))).IsHausdorff :=
      (hU 0).isHausdorff_fubiniProd_of_isHausdorff htail_H hnot_tail
    have hmap_eq : Ultrafilter.map (fun p ↦ Fin.cons p.1 p.2)
        ((U 0).fubiniProd (fubiniTuple (U ∘ Fin.succ))) =
        Ultrafilter.map (consEquivNat k) ((U 0).fubiniProd (fubiniTuple (U ∘ Fin.succ))) :=
      rfl
    rw [hmap_eq]
    exact (isHausdorff_map_equiv_iff (consEquivNat k)).mpr hprod_H

end SelectiveAndFiniteProducts

section KunenNonHausdorffIncomparable

private noncomputable def kunenProdFamily (α : Type*) [Infinite α] (i : Set α) : Set (α × α) :=
  Set.univ ×ˢ Filter.hausdorffSetFamily α i

private def IsKunenHausdorffCompat {α : Type*} [Infinite α]
    (F : Filter (α × α)) (I : Set (Set α)) : Prop :=
  ∀ X ∈ F, ∀ Kpos Kneg : Finset (Set α), Disjoint Kpos Kneg →
    (Kpos : Set (Set α)) ⊆ I → (Kneg : Set (Set α)) ⊆ I →
      (X ∩ Filter.booleanAtom (kunenProdFamily α) Kpos Kneg).Infinite

private lemma booleanAtom_kunenProdFamily {α : Type*} [Infinite α]
    (Kpos Kneg : Finset (Set α)) :
    Filter.booleanAtom (kunenProdFamily α) Kpos Kneg =
      Set.univ ×ˢ Filter.booleanAtom (Filter.hausdorffSetFamily α) Kpos Kneg := by
  ext ⟨a, b⟩
  simp [Filter.mem_booleanAtom_iff, kunenProdFamily]

private lemma isKunenHausdorffCompat_base {α : Type*} [Infinite α] (W : Ultrafilter α) :
    IsKunenHausdorffCompat (Filter.comap Prod.fst (W : Filter α) ⊓ Filter.cofinite) Set.univ := by
  intro X hX Kpos Kneg hdisj _ _
  rcases Filter.mem_inf_iff.mp hX with ⟨X₁, hX₁, X₂, hX₂, rfl⟩
  rcases Filter.mem_comap.mp hX₁ with ⟨A, hAW, hAX₁⟩
  obtain ⟨a, ha⟩ := Filter.nonempty_of_mem hAW
  have hB_inf : (Filter.booleanAtom (Filter.hausdorffSetFamily α) Kpos Kneg).Infinite :=
    Filter.isIndependentSetFamily_hausdorffSetFamily α Kpos Kneg hdisj
  have hprod_inf :
      ({a} ×ˢ Filter.booleanAtom (Filter.hausdorffSetFamily α) Kpos Kneg).Infinite := by
    refine (hB_inf.image (Prod.mk_right_injective a).injOn).mono ?_
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨rfl, hb⟩
  have hX₂c_fin : (X₂ᶜ : Set (α × α)).Finite := Filter.mem_cofinite.mp hX₂
  refine (hprod_inf.sdiff hX₂c_fin).mono ?_
  rintro ⟨a', b'⟩ ⟨⟨ha', hb'⟩, hx₂⟩
  have ha_eq : a' = a := Set.mem_singleton_iff.mp ha'
  refine ⟨⟨hAX₁ (ha_eq ▸ ha), not_not.mp hx₂⟩, ?_⟩
  rw [booleanAtom_kunenProdFamily]
  exact ⟨trivial, hb'⟩

private lemma kunen_kill_map_step {α : Type*} [Infinite α]
    {F₁ F₂ : Filter (α × α)} {I : Set (Set α)}
    (hF₁ : IsKunenHausdorffCompat F₁ I) (hF₂ : IsKunenHausdorffCompat F₂ I)
    {ξ : Set α} (hξ : ξ ∈ I) (f : α × α → α × α) :
    ∃ (G₁ G₂ : Set (Set (α × α))) (D : Finset (Set α)) (S : Set (α × α)),
      S ∈ F₁ ⊓ Filter.generate G₁ ∧
      f ⁻¹' Sᶜ ∈ F₂ ⊓ Filter.generate G₂ ∧
      IsKunenHausdorffCompat (F₁ ⊓ Filter.generate G₁) (I \ (D : Set (Set α))) ∧
      IsKunenHausdorffCompat (F₂ ⊓ Filter.generate G₂) (I \ (D : Set (Set α))) := by
  classical
  let Eξ : Set (α × α) := kunenProdFamily α ξ
  by_cases hopt1 : IsKunenHausdorffCompat (F₂ ⊓ Filter.generate {f ⁻¹' Eξᶜ}) (I \ {ξ})
  · refine ⟨{Eξ}, {f ⁻¹' Eξᶜ}, {ξ}, Eξ,
      Filter.mem_inf_of_right (Filter.mem_generate_of_mem rfl),
      Filter.mem_inf_of_right (Filter.mem_generate_of_mem rfl), ?_, ?_⟩
    · intro W hW Kpos Kneg hdisj hKpos hKneg
      rcases Filter.mem_inf_iff.mp hW with ⟨X, hXF, T, hT, rfl⟩
      have hET : Eξ ⊆ T := by rwa [Filter.generate_singleton] at hT
      have hξKneg : ξ ∉ Kneg := fun hmem ↦
        (hKneg hmem).2 (Finset.mem_coe.mpr (Finset.mem_singleton_self ξ))
      have hdisj' : Disjoint (insert ξ Kpos) Kneg :=
        Finset.disjoint_insert_left.mpr ⟨hξKneg, hdisj⟩
      have hKpos' : ((insert ξ Kpos : Finset (Set α)) : Set (Set α)) ⊆ I := by
        intro z hz
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hzK
        · exact hξ
        · exact (hKpos hzK).1
      have hinf := hF₁ X hXF (insert ξ Kpos) Kneg hdisj' hKpos'
        (hKneg.trans Set.sdiff_subset)
      refine hinf.mono ?_
      intro p ⟨hpX, hpB⟩
      rw [Filter.mem_booleanAtom_iff] at hpB
      refine ⟨⟨hpX, hET (hpB.1 ξ (Finset.mem_insert_self ξ Kpos))⟩, ?_⟩
      rw [Filter.mem_booleanAtom_iff]
      exact ⟨fun i hi ↦ hpB.1 i (Finset.mem_insert_of_mem hi), hpB.2⟩
    · simpa using hopt1
  · dsimp only [IsKunenHausdorffCompat] at hopt1
    push Not at hopt1
    rcases hopt1 with ⟨W₀, hW₀, K₀pos, K₀neg, hdisj₀, hK₀pos, hK₀neg, hfin₀⟩
    rcases Filter.mem_inf_iff.mp hW₀ with ⟨X₀, hX₀, T₀, hT₀, rfl⟩
    have hpreT₀ : f ⁻¹' Eξᶜ ⊆ T₀ := by rwa [Filter.generate_singleton] at hT₀
    let K_fin : Set (α × α) :=
      X₀ ∩ f ⁻¹' Eξᶜ ∩ Filter.booleanAtom (kunenProdFamily α) K₀pos K₀neg
    have hK_fin : K_fin.Finite :=
      hfin₀.subset (Set.inter_subset_inter_left _ (Set.inter_subset_inter_right _ hpreT₀))
    let Z : Set (α × α) :=
      (X₀ ∩ Filter.booleanAtom (kunenProdFamily α) K₀pos K₀neg) \ K_fin
    have hZ_sub : Z ⊆ f ⁻¹' Eξᶜᶜ := fun p ⟨⟨hpX₀, hpB₀⟩, hpnotK⟩ ↦ by
      rw [compl_compl]
      by_contra hp_not
      exact hpnotK ⟨⟨hpX₀, hp_not⟩, hpB₀⟩
    let D : Finset (Set α) := insert ξ (K₀pos ∪ K₀neg)
    refine ⟨{Eξᶜ}, {Z}, D, Eξᶜ,
      Filter.mem_inf_of_right (Filter.mem_generate_of_mem rfl),
      Filter.mem_inf_of_right (Filter.mem_of_superset (Filter.mem_generate_of_mem rfl) hZ_sub),
      ?_, ?_⟩
    · intro W hW Kpos Kneg hdisj hKpos hKneg
      rcases Filter.mem_inf_iff.mp hW with ⟨X, hXF, T, hT, rfl⟩
      have hEcT : Eξᶜ ⊆ T := by rwa [Filter.generate_singleton] at hT
      have hξKpos : ξ ∉ Kpos := fun hmem ↦ (hKpos hmem).2 (Finset.mem_insert_self ξ _)
      have hdisj' : Disjoint Kpos (insert ξ Kneg) :=
        Finset.disjoint_insert_right.mpr ⟨hξKpos, hdisj⟩
      have hKneg' : ((insert ξ Kneg : Finset (Set α)) : Set (Set α)) ⊆ I := by
        intro z hz
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hzK
        · exact hξ
        · exact (hKneg hzK).1
      have hinf := hF₁ X hXF Kpos (insert ξ Kneg) hdisj'
        (hKpos.trans Set.sdiff_subset) hKneg'
      refine hinf.mono ?_
      intro p ⟨hpX, hpB⟩
      rw [Filter.mem_booleanAtom_iff] at hpB
      refine ⟨⟨hpX, hEcT (hpB.2 ξ (Finset.mem_insert_self ξ Kneg))⟩, ?_⟩
      rw [Filter.mem_booleanAtom_iff]
      exact ⟨hpB.1, fun j hj ↦ hpB.2 j (Finset.mem_insert_of_mem hj)⟩
    · intro W hW Kpos Kneg hdisj hKpos hKneg
      rcases Filter.mem_inf_iff.mp hW with ⟨X, hXF, T, hT, rfl⟩
      have hZT : Z ⊆ T := by rwa [Filter.generate_singleton] at hT
      have hdisj_union : Disjoint (K₀pos ∪ Kpos) (K₀neg ∪ Kneg) := by
        rw [Finset.disjoint_left]
        intro a ha ha'
        rcases Finset.mem_union.mp ha with ha₀ | haK <;>
          rcases Finset.mem_union.mp ha' with ha₀' | haK'
        · exact Finset.disjoint_left.mp hdisj₀ ha₀ ha₀'
        · exact (hKneg haK').2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha₀))
        · exact (hKpos haK).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha₀'))
        · exact Finset.disjoint_left.mp hdisj haK haK'
      have hKpos_sub : ((K₀pos ∪ Kpos : Finset (Set α)) : Set (Set α)) ⊆ I := by
        rw [Finset.coe_union]
        exact Set.union_subset (hK₀pos.trans Set.sdiff_subset) (hKpos.trans Set.sdiff_subset)
      have hKneg_sub : ((K₀neg ∪ Kneg : Finset (Set α)) : Set (Set α)) ⊆ I := by
        rw [Finset.coe_union]
        exact Set.union_subset (hK₀neg.trans Set.sdiff_subset) (hKneg.trans Set.sdiff_subset)
      have hinf := hF₂ (X ∩ X₀) (Filter.inter_mem hXF hX₀)
        (K₀pos ∪ Kpos) (K₀neg ∪ Kneg) hdisj_union hKpos_sub hKneg_sub
      rw [Filter.booleanAtom_union_union] at hinf
      refine (hinf.sdiff hK_fin).mono ?_
      rintro p ⟨⟨⟨hpX, hpX₀⟩, hpB₀, hpB⟩, hpnotK⟩
      exact ⟨⟨hpX, hZT ⟨⟨hpX₀, hpB₀⟩, hpnotK⟩⟩, hpB⟩

private noncomputable def kunenKillWit {α : Type*} [Infinite α]
    {F₁ F₂ : Filter (α × α)} {I : Set (Set α)}
    (hF₁ : IsKunenHausdorffCompat F₁ I) (hF₂ : IsKunenHausdorffCompat F₂ I)
    {ξ : Set α} (hξ : ξ ∈ I) (f : α × α → α × α) :
    Set (Set (α × α)) × Set (Set (α × α)) × Finset (Set α) × Set (α × α) :=
  let h := kunen_kill_map_step hF₁ hF₂ hξ f
  (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose)

private lemma kunenKillWit_spec {α : Type*} [Infinite α]
    {F₁ F₂ : Filter (α × α)} {I : Set (Set α)}
    (hF₁ : IsKunenHausdorffCompat F₁ I) (hF₂ : IsKunenHausdorffCompat F₂ I)
    {ξ : Set α} (hξ : ξ ∈ I) (f : α × α → α × α) :
    let w := kunenKillWit hF₁ hF₂ hξ f
    w.2.2.2 ∈ F₁ ⊓ Filter.generate w.1 ∧
      f ⁻¹' (w.2.2.2)ᶜ ∈ F₂ ⊓ Filter.generate w.2.1 ∧
      IsKunenHausdorffCompat (F₁ ⊓ Filter.generate w.1) (I \ (w.2.2.1 : Set (Set α))) ∧
      IsKunenHausdorffCompat (F₂ ⊓ Filter.generate w.2.1) (I \ (w.2.2.1 : Set (Set α))) :=
  (kunen_kill_map_step hF₁ hF₂ hξ f).choose_spec.choose_spec.choose_spec.choose_spec

private lemma card_sub_lt_of_ord_toType {κ : Cardinal} (b : κ.ord.ToType) :
    #{s : κ.ord.ToType // s < b} < κ := by
  let o : Ordinal := (Ordinal.ToType.mk.symm b).val
  have ho : o < κ.ord := (Ordinal.ToType.mk.symm b).property
  have hcard : o.card < κ := Cardinal.lt_ord.mp ho
  have heq : #{s : κ.ord.ToType // s < b} = #o.ToType := Cardinal.mk_congr
    { toFun := fun x ↦ Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm x.val).val,
        (Ordinal.ToType.mk.symm.lt_iff_lt).mpr x.property⟩
      invFun := fun y ↦ ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm y).val,
        (Ordinal.ToType.mk.symm y).property.trans ho⟩, by
        rw [← Ordinal.ToType.mk.apply_symm_apply b, Ordinal.ToType.mk.lt_iff_lt]
        exact (Ordinal.ToType.mk.symm y).property⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by simp }
  simpa [Cardinal.mk_toType, heq] using hcard

private lemma nonempty_compl_iUnion_finset_of_card_lt_power.{u} {α I : Type u} [Infinite α]
    (hI : #I < #(Set α)) (D : I → Finset (Set α)) :
    (⋃ i : I, (D i : Set (Set α)))ᶜ.Nonempty := by
  by_contra hempty
  rw [Set.nonempty_compl, Classical.not_not] at hempty
  have hsurj : Surjective (fun p : Σ i : I, D i ↦ (p.2 : Set α)) := fun X ↦ by
    rcases Set.mem_iUnion.mp (hempty ▸ Set.mem_univ X) with ⟨i, hi⟩
    exact ⟨⟨i, ⟨X, hi⟩⟩, rfl⟩
  have h1 : #(Set α) ≤ #(Σ i : I, D i) := Cardinal.mk_le_of_surjective hsurj
  have h2 : #(Σ i : I, D i) ≤ max #I ℵ₀ := by
    rw [Cardinal.mk_sigma]
    calc
      Cardinal.sum (fun i : I ↦ #(D i)) ≤ Cardinal.sum (fun _ : I ↦ (ℵ₀ : Cardinal)) :=
        Cardinal.sum_le_sum _ _ fun _ ↦ (Cardinal.mk_lt_aleph0_iff.mpr inferInstance).le
      _ = #I * ℵ₀ := Cardinal.sum_const' I ℵ₀
      _ ≤ max #I ℵ₀ * max #I ℵ₀ := mul_le_mul' (le_max_left _ _) (le_max_right _ _)
      _ = max #I ℵ₀ := Cardinal.mul_eq_self (le_max_right #I ℵ₀)
  have haleph0_lt : ℵ₀ < #(Set α) := by
    rw [Cardinal.mk_set]
    exact lt_of_le_of_lt (Cardinal.aleph0_le_mk α) (Cardinal.cantor (#α))
  exact not_lt_of_ge (h1.trans h2) (max_lt hI haleph0_lt)

private lemma isKunenHausdorffCompat_lt_of_step {α : Type*} [Infinite α]
    {F_base : Filter (α × α)} (hbase : IsKunenHausdorffCompat F_base Set.univ)
    {κ : Cardinal} (G : κ.ord.ToType → Set (Set (α × α)))
    (D : κ.ord.ToType → Finset (Set α)) (t : κ.ord.ToType)
    (ih : ∀ s < t, IsKunenHausdorffCompat
      ((F_base ⊓ Filter.generate (⋃ q : {q : κ.ord.ToType // q < s}, G q.val)) ⊓
        Filter.generate (G s))
      ((⋃ q : {q : κ.ord.ToType // q < s}, (D q.val : Set (Set α)))ᶜ \ (D s : Set (Set α)))) :
    IsKunenHausdorffCompat
      (F_base ⊓ Filter.generate (⋃ s : {s : κ.ord.ToType // s < t}, G s.val))
      (⋃ s : {s : κ.ord.ToType // s < t}, (D s.val : Set (Set α)))ᶜ := by
  classical
  intro W hW Kpos Kneg hdisj hKpos hKneg
  rcases Filter.mem_inf_iff.mp hW with ⟨X₀, hX₀, T₀, hT₀, rfl⟩
  rcases Filter.mem_generate_iff.mp hT₀ with ⟨u, hu_sub, hu_fin, huT⟩
  let uF : Finset (Set (α × α)) := hu_fin.toFinset
  rcases uF.eq_empty_or_nonempty with hu_emp | ⟨Z₀, hZ₀⟩
  · have hu_empty : u = ∅ := by
      ext Z
      simpa [uF, hu_emp] using (hu_fin.mem_toFinset (a := Z)).symm
    have hT₀_univ : T₀ = Set.univ := Set.eq_univ_of_forall fun _ ↦ huT (by simp [hu_empty])
    simpa [hT₀_univ] using hbase X₀ hX₀ Kpos Kneg hdisj (Set.subset_univ _) (Set.subset_univ _)
  · choose s_of hs_of using fun Z : uF ↦ Set.mem_iUnion.mp (hu_sub
      (hu_fin.mem_toFinset.mp Z.property))
    let img : Finset {s : κ.ord.ToType // s < t} := Finset.univ.image s_of
    have himg_ne : img.Nonempty :=
      ⟨s_of ⟨Z₀, hZ₀⟩, Finset.mem_image_of_mem s_of (Finset.mem_univ _)⟩
    let r : {s : κ.ord.ToType // s < t} := img.max' himg_ne
    have hu_le_r : u ⊆ (⋃ q : {q : κ.ord.ToType // q < r.val}, G q.val) ∪ G r.val := by
      intro Z hZu
      let Zsub : uF := ⟨Z, hu_fin.mem_toFinset.mpr hZu⟩
      have hs_le : s_of Zsub ≤ r :=
        img.le_max' (s_of Zsub) (Finset.mem_image_of_mem s_of (Finset.mem_univ Zsub))
      rcases lt_or_eq_of_le (Subtype.coe_le_coe.mpr hs_le) with hlt | hEq
      · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨(s_of Zsub).val, hlt⟩, hs_of Zsub⟩)
      · exact Or.inr (hEq ▸ hs_of Zsub)
    have hT₀_mem : T₀ ∈ Filter.generate (⋃ q : {q : κ.ord.ToType // q < r.val}, G q.val) ⊓
        Filter.generate (G r.val) := by
      rw [← Filter.generate_union]
      exact Filter.mem_generate_iff.mpr ⟨u, hu_le_r, hu_fin, huT⟩
    have hW_r : X₀ ∩ T₀ ∈
        (F_base ⊓ Filter.generate (⋃ q : {q : κ.ord.ToType // q < r.val}, G q.val)) ⊓
          Filter.generate (G r.val) := by
      rw [inf_assoc]
      exact Filter.inter_mem_inf hX₀ hT₀_mem
    have hI_sub : (⋃ s : {s : κ.ord.ToType // s < t}, (D s.val : Set (Set α)))ᶜ ⊆
        (⋃ q : {q : κ.ord.ToType // q < r.val}, (D q.val : Set (Set α)))ᶜ \ (D r.val : Set
            (Set α)) := by
      intro ξ hξ
      refine ⟨fun hmem ↦ hξ ?_, fun hmem ↦ hξ (Set.mem_iUnion.mpr ⟨r, hmem⟩)⟩
      rcases Set.mem_iUnion.mp hmem with ⟨q, hq⟩
      exact Set.mem_iUnion.mpr ⟨⟨q.val, q.property.trans r.property⟩, hq⟩
    exact ih r.val r.property (X₀ ∩ T₀) hW_r Kpos Kneg hdisj
      (hKpos.trans hI_sub) (hKneg.trans hI_sub)

private noncomputable def kunenPairStep {α : Type*} [Infinite α]
    (F_base : Filter (α × α))
    (taskEquiv : (#((α × α) → (α × α))).ord.ToType ≃
      ((α × α → α × α) ⊕ (α × α → α × α)))
    (t : (#((α × α) → (α × α))).ord.ToType)
    (rec : ∀ s < t, Set (Set (α × α)) × Set (Set (α × α)) × Finset (Set α)) :
    Set (Set (α × α)) × Set (Set (α × α)) × Finset (Set α) := by
  classical
  let FU : Filter (α × α) :=
    F_base ⊓ Filter.generate (⋃ s : {s // s < t}, (rec s.val s.property).1)
  let FV : Filter (α × α) :=
    F_base ⊓ Filter.generate (⋃ s : {s // s < t}, (rec s.val s.property).2.1)
  let Iprev : Set (Set α) := (⋃ s : {s // s < t}, ((rec s.val s.property).2.2 : Set (Set α)))ᶜ
  exact
    if hcompat : IsKunenHausdorffCompat FU Iprev ∧ IsKunenHausdorffCompat FV Iprev then
      have hlt_card : #{s // s < t} < #(Set α) := by
        have h1 : #{s : (#((α × α) → (α × α))).ord.ToType // s < t} <
            #((α × α) → (α × α)) :=
          card_sub_lt_of_ord_toType t
        have h2 : #((α × α) → (α × α)) = #(Set α) := by
          have hY : #(α × α) = #α := by
            rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk α)]
          rw [Cardinal.mk_arrow, hY, Cardinal.lift_id,
            Cardinal.power_self_eq (Cardinal.aleph0_le_mk α), Cardinal.mk_set]
        exact h2 ▸ h1
      let hne : Iprev.Nonempty :=
        nonempty_compl_iUnion_finset_of_card_lt_power hlt_card
          (fun s : {s // s < t} ↦ (rec s.val s.property).2.2)
      match taskEquiv t with
      | Sum.inl f =>
        let w := kunenKillWit hcompat.1 hcompat.2 hne.some_mem f
        (w.1, w.2.1, w.2.2.1)
      | Sum.inr f =>
        let w := kunenKillWit hcompat.2 hcompat.1 hne.some_mem f
        (w.2.1, w.1, w.2.2.1)
    else (∅, ∅, ∅)

private noncomputable def kunenPairStage {α : Type*} [Infinite α]
    (F_base : Filter (α × α))
    (taskEquiv : (#((α × α) → (α × α))).ord.ToType ≃
      ((α × α → α × α) ⊕ (α × α → α × α))) :
    (#((α × α) → (α × α))).ord.ToType →
      Set (Set (α × α)) × Set (Set (α × α)) × Finset (Set α) :=
  WellFounded.fix IsWellOrder.wf (kunenPairStep F_base taskEquiv)

private lemma neBot_kunenPair_all {α : Type*} [Infinite α]
    {F_base : Filter (α × α)} (hbase : IsKunenHausdorffCompat F_base Set.univ)
    {κ : Cardinal} (G : κ.ord.ToType → Set (Set (α × α)))
    (D : κ.ord.ToType → Finset (Set α))
    (hcompat_G : ∀ t : κ.ord.ToType, IsKunenHausdorffCompat
      ((F_base ⊓ Filter.generate (⋃ s : {s : κ.ord.ToType // s < t}, G s.val)) ⊓
        Filter.generate (G t))
      ((⋃ s : {s : κ.ord.ToType // s < t}, (D s.val : Set (Set α)))ᶜ \ (D t : Set (Set α)))) :
    (F_base ⊓ Filter.generate (⋃ t : κ.ord.ToType, G t)).NeBot := by
  classical
  refine Filter.neBot_iff.mpr fun hbot ↦ ?_
  have hemp : (∅ : Set (α × α)) ∈ F_base ⊓ Filter.generate (⋃ t : κ.ord.ToType, G t) :=
    hbot ▸ Filter.mem_bot
  rcases Filter.mem_inf_iff.mp hemp with ⟨X₀, hX₀, T₀, hT₀, hEq⟩
  rcases Filter.mem_generate_iff.mp hT₀ with ⟨u, hu_sub, hu_fin, huT⟩
  let uF : Finset (Set (α × α)) := hu_fin.toFinset
  have hEmp_inf : (∅ : Set (α × α)).Infinite := by
    rw [hEq]
    rcases uF.eq_empty_or_nonempty with hu_emp | ⟨Z₀, hZ₀⟩
    · have hu_empty : u = ∅ := by
        ext Z
        simpa [uF, hu_emp] using (hu_fin.mem_toFinset (a := Z)).symm
      have hT₀_univ : T₀ = Set.univ := Set.eq_univ_of_forall fun _ ↦ huT (by simp [hu_empty])
      have hinf := hbase X₀ hX₀ ∅ ∅ (Finset.disjoint_empty_left ∅)
        (Set.subset_univ _) (Set.subset_univ _)
      simpa [hT₀_univ, Filter.booleanAtom_empty_empty] using hinf
    · choose t_of ht_of using fun Z : uF ↦
        Set.mem_iUnion.mp (hu_sub (hu_fin.mem_toFinset.mp Z.property))
      let img : Finset κ.ord.ToType := Finset.univ.image t_of
      have himg_ne : img.Nonempty :=
        ⟨t_of ⟨Z₀, hZ₀⟩, Finset.mem_image_of_mem t_of (Finset.mem_univ _)⟩
      let r : κ.ord.ToType := img.max' himg_ne
      have hu_le_r : u ⊆ (⋃ q : {q : κ.ord.ToType // q < r}, G q.val) ∪ G r := by
        intro Z hZu
        let Zsub : uF := ⟨Z, hu_fin.mem_toFinset.mpr hZu⟩
        have ht_le : t_of Zsub ≤ r :=
          img.le_max' (t_of Zsub) (Finset.mem_image_of_mem t_of (Finset.mem_univ Zsub))
        rcases lt_or_eq_of_le ht_le with hlt | hEq_r
        · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨t_of Zsub, hlt⟩, ht_of Zsub⟩)
        · exact Or.inr (hEq_r ▸ ht_of Zsub)
      have hT₀_mem : T₀ ∈ Filter.generate (⋃ q : {q : κ.ord.ToType // q < r}, G q.val) ⊓
          Filter.generate (G r) := by
        rw [← Filter.generate_union]
        exact Filter.mem_generate_iff.mpr ⟨u, hu_le_r, hu_fin, huT⟩
      have hW_r : X₀ ∩ T₀ ∈
          (F_base ⊓ Filter.generate (⋃ q : {q : κ.ord.ToType // q < r}, G q.val)) ⊓
            Filter.generate (G r) := by
        rw [inf_assoc]
        exact Filter.inter_mem_inf hX₀ hT₀_mem
      have hinf := hcompat_G r (X₀ ∩ T₀) hW_r ∅ ∅ (Finset.disjoint_empty_left ∅)
        (Finset.coe_empty.symm ▸ Set.empty_subset _)
        (Finset.coe_empty.symm ▸ Set.empty_subset _)
      simpa [Filter.booleanAtom_empty_empty] using hinf
  exact Set.not_infinite.mpr Set.finite_empty hEmp_inf

private lemma le_inf_generate_stage {α : Type*} {F_base : Filter (α × α)} {ι : Type*}
    [Preorder ι] (G : ι → Set (Set (α × α))) (t : ι) :
    F_base ⊓ Filter.generate (⋃ s : ι, G s) ≤
      (F_base ⊓ Filter.generate (⋃ s : {s : ι // s < t}, G s.val)) ⊓ Filter.generate (G t) := by
  rw [inf_assoc, ← Filter.generate_union]
  refine inf_le_inf_left F_base (Filter.le_generate_iff.mpr ?_)
  rintro S (hSlt | hSeq)
  · rcases Set.mem_iUnion.mp hSlt with ⟨s, hs⟩
    exact Filter.mem_generate_of_mem (Set.mem_iUnion.mpr ⟨s.val, hs⟩)
  · exact Filter.mem_generate_of_mem (Set.mem_iUnion.mpr ⟨t, hSeq⟩)

private lemma not_isHausdorff_of_le_comap_fst {α : Type*} {W : Ultrafilter α}
    (hW : ¬ W.IsHausdorff) {Z : Ultrafilter (α × α)}
    (hZ : (Z : Filter (α × α)) ≤ Filter.comap Prod.fst (W : Filter α)) :
    ¬ Z.IsHausdorff := fun hZH ↦ by
  have hmapW : Ultrafilter.map Prod.fst Z = W := by
    ext A
    rw [Ultrafilter.mem_map]
    refine ⟨fun hA ↦ ?_, fun hA ↦ hZ (Filter.mem_comap.mpr ⟨A, hA, le_rfl⟩)⟩
    by_contra hAnW
    have hAcZ : Prod.fst ⁻¹' Aᶜ ∈ Z :=
      hZ (Filter.mem_comap.mpr ⟨Aᶜ, Ultrafilter.compl_mem_iff_notMem.mpr hAnW, le_rfl⟩)
    exact Z.empty_notMem (Set.inter_compl_self (Prod.fst ⁻¹' A) ▸ Filter.inter_mem hA hAcZ)
  exact hW (hZH.of_rudinKeislerLe (rudinKeislerLe_iff.mpr ⟨Prod.fst, hmapW⟩))

/-- **Kunen's Incomparable Non-Hausdorff Ultrafilter Pair Theorem**: on every infinite type
$\alpha$ in $\mathrm{ZFC}$, there exist free ultrafilters $U, V$ on $\alpha$ that are
Rudin–Keisler incomparable ($\neg U \le_{\mathrm{RK}} V$ and $\neg V \le_{\mathrm{RK}} U$) and
both non-Hausdorff. -/
theorem exists_not_rudinKeislerLe_and_not_isHausdorff {α : Type*} [Infinite α] :
    ∃ U V : Ultrafilter α,
      U.IsFree ∧ V.IsFree ∧
        ¬ U.RudinKeislerLe V ∧ ¬ V.RudinKeislerLe U ∧
        ¬ U.IsHausdorff ∧ ¬ V.IsHausdorff := by
  classical
  let H : Ultrafilter α := Filter.hyperfilter α
  have hH_free : H.IsFree := isFree_hyperfilter α
  have hprod_notH : ¬ (H.fubiniProd H).IsHausdorff := not_isHausdorff_fubiniProd_self hH_free
  have hcard_prod : #(α × α) = #α := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk α)]
  obtain ⟨e_pair⟩ := Cardinal.eq.mp hcard_prod
  let W : Ultrafilter α := Ultrafilter.map e_pair (H.fubiniProd H)
  have hW_notH : ¬ W.IsHausdorff := fun hW ↦
    hprod_notH ((RudinKeislerEquiv.of_equiv e_pair (H.fubiniProd H)).isHausdorff_iff.mp hW)
  let Y : Type _ := α × α
  let F_base : Filter Y := Filter.comap Prod.fst (W : Filter α) ⊓ Filter.cofinite
  have hbase : IsKunenHausdorffCompat F_base Set.univ := isKunenHausdorffCompat_base W
  let κ : Cardinal := #(Y → Y)
  have hκ_eq : κ = #(Set α) := by
    dsimp only [κ, Y]
    rw [Cardinal.mk_arrow, hcard_prod, Cardinal.lift_id,
      Cardinal.power_self_eq (Cardinal.aleph0_le_mk α), Cardinal.mk_set]
  let StageIdx : Type _ := κ.ord.ToType
  let Task : Type _ := (Y → Y) ⊕ (Y → Y)
  have hcard_task : #StageIdx = #Task := by
    have hκ_inf : ℵ₀ ≤ κ := by
      rw [hκ_eq, Cardinal.mk_set]
      exact (Cardinal.aleph0_le_mk α).trans (Cardinal.cantor (#α)).le
    rw [Cardinal.mk_ord_toType]
    dsimp only [Task]
    rw [Cardinal.mk_sum]
    simp only [Cardinal.lift_id]
    exact (Cardinal.add_eq_self hκ_inf).symm
  obtain ⟨taskEquiv⟩ := Cardinal.eq.mp hcard_task
  let stage := kunenPairStage F_base taskEquiv
  have hstage_eq : ∀ t : StageIdx,
      stage t = kunenPairStep F_base taskEquiv t (fun s _ ↦ stage s) :=
    WellFounded.fix_eq IsWellOrder.wf (kunenPairStep F_base taskEquiv)
  let FU_lt : StageIdx → Filter Y := fun t ↦
    F_base ⊓ Filter.generate (⋃ s : {s : StageIdx // s < t}, (stage s.val).1)
  let FV_lt : StageIdx → Filter Y := fun t ↦
    F_base ⊓ Filter.generate (⋃ s : {s : StageIdx // s < t}, (stage s.val).2.1)
  let I_lt : StageIdx → Set (Set α) := fun t ↦
    (⋃ s : {s : StageIdx // s < t}, ((stage s.val).2.2 : Set (Set α)))ᶜ
  have hcompat_all : ∀ t : StageIdx,
      (IsKunenHausdorffCompat (FU_lt t) (I_lt t) ∧
        IsKunenHausdorffCompat (FV_lt t) (I_lt t)) ∧
      (IsKunenHausdorffCompat (FU_lt t ⊓ Filter.generate (stage t).1)
        (I_lt t \ ((stage t).2.2 : Set (Set α))) ∧
        IsKunenHausdorffCompat (FV_lt t ⊓ Filter.generate (stage t).2.1)
          (I_lt t \ ((stage t).2.2 : Set (Set α)))) := fun t ↦ by
    refine (IsWellOrder.wf : WellFounded (· < · : StageIdx → StageIdx → Prop)).induction
      (C := fun t ↦
        (IsKunenHausdorffCompat (FU_lt t) (I_lt t) ∧
          IsKunenHausdorffCompat (FV_lt t) (I_lt t)) ∧
        (IsKunenHausdorffCompat (FU_lt t ⊓ Filter.generate (stage t).1)
          (I_lt t \ ((stage t).2.2 : Set (Set α))) ∧
          IsKunenHausdorffCompat (FV_lt t ⊓ Filter.generate (stage t).2.1)
            (I_lt t \ ((stage t).2.2 : Set (Set α))))) t fun t ih ↦ ?_
    have hU_lt : IsKunenHausdorffCompat (FU_lt t) (I_lt t) :=
      isKunenHausdorffCompat_lt_of_step hbase (fun s ↦ (stage s).1) (fun s ↦ (stage s).2.2) t
        fun s hs ↦ (ih s hs).2.1
    have hV_lt : IsKunenHausdorffCompat (FV_lt t) (I_lt t) :=
      isKunenHausdorffCompat_lt_of_step hbase (fun s ↦ (stage s).2.1) (fun s ↦ (stage s).2.2) t
        fun s hs ↦ (ih s hs).2.2
    refine ⟨⟨hU_lt, hV_lt⟩, ?_⟩
    have hst : stage t = kunenPairStep F_base taskEquiv t (fun s _ ↦ stage s) := hstage_eq t
    have hlt_c : IsKunenHausdorffCompat (FU_lt t) (I_lt t) ∧
        IsKunenHausdorffCompat (FV_lt t) (I_lt t) := ⟨hU_lt, hV_lt⟩
    dsimp only [kunenPairStep] at hst
    rw [dite_eq_left hlt_c] at hst
    have hne : (I_lt t).Nonempty :=
      nonempty_compl_iUnion_finset_of_card_lt_power (hκ_eq ▸ card_sub_lt_of_ord_toType t)
        (fun s : {s : StageIdx // s < t} ↦ (stage s.val).2.2)
    cases htask : taskEquiv t with
    | inl f =>
      rw [htask] at hst
      dsimp only at hst
      have hspec := kunenKillWit_spec hlt_c.1 hlt_c.2 hne.some_mem f
      rw [congrArg Prod.fst hst, congrArg (fun p ↦ p.2.1) hst, congrArg (fun p ↦ p.2.2) hst]
      exact ⟨hspec.2.2.1, hspec.2.2.2⟩
    | inr f =>
      rw [htask] at hst
      dsimp only at hst
      have hspec := kunenKillWit_spec hlt_c.2 hlt_c.1 hne.some_mem f
      rw [congrArg Prod.fst hst, congrArg (fun p ↦ p.2.1) hst, congrArg (fun p ↦ p.2.2) hst]
      exact ⟨hspec.2.2.2, hspec.2.2.1⟩
  let FU_all : Filter Y := F_base ⊓ Filter.generate (⋃ t : StageIdx, (stage t).1)
  let FV_all : Filter Y := F_base ⊓ Filter.generate (⋃ t : StageIdx, (stage t).2.1)
  have hFU_neBot : FU_all.NeBot :=
    neBot_kunenPair_all hbase (fun s ↦ (stage s).1) (fun s ↦ (stage s).2.2)
      fun t ↦ (hcompat_all t).2.1
  have hFV_neBot : FV_all.NeBot :=
    neBot_kunenPair_all hbase (fun s ↦ (stage s).2.1) (fun s ↦ (stage s).2.2)
      fun t ↦ (hcompat_all t).2.2
  obtain ⟨U₀, hU₀_le⟩ := Ultrafilter.exists_le FU_all
  obtain ⟨V₀, hV₀_le⟩ := Ultrafilter.exists_le FV_all
  have hU₀_not_V₀ : ¬ U₀.RudinKeislerLe V₀ := by
    rintro ⟨f, hmap⟩
    let t : StageIdx := taskEquiv.symm (Sum.inl f)
    have hst : stage t = kunenPairStep F_base taskEquiv t (fun s _ ↦ stage s) := hstage_eq t
    have hlt_c : IsKunenHausdorffCompat (FU_lt t) (I_lt t) ∧
        IsKunenHausdorffCompat (FV_lt t) (I_lt t) := (hcompat_all t).1
    dsimp only [kunenPairStep] at hst
    rw [dite_eq_left hlt_c, taskEquiv.apply_symm_apply] at hst
    dsimp only at hst
    have hne : (I_lt t).Nonempty :=
      nonempty_compl_iUnion_finset_of_card_lt_power (hκ_eq ▸ card_sub_lt_of_ord_toType t)
        (fun s : {s : StageIdx // s < t} ↦ (stage s.val).2.2)
    have hspec := kunenKillWit_spec hlt_c.1 hlt_c.2 hne.some_mem f
    let S : Set Y := (kunenKillWit hlt_c.1 hlt_c.2 hne.some_mem f).2.2.2
    have hSU : S ∈ U₀ := hU₀_le (le_inf_generate_stage (fun s ↦ (stage s).1) t (by
      rw [congrArg Prod.fst hst]; exact hspec.1))
    have hSV : f ⁻¹' Sᶜ ∈ V₀ := hV₀_le (le_inf_generate_stage (fun s ↦ (stage s).2.1) t (by
      rw [congrArg (fun p ↦ p.2.1) hst]; exact hspec.2.1))
    have hSpreV : f ⁻¹' S ∈ V₀ := by rw [← Ultrafilter.mem_map, hmap]; exact hSU
    exact V₀.empty_notMem (Set.inter_compl_self (f ⁻¹' S) ▸ Filter.inter_mem hSpreV hSV)
  have hV₀_not_U₀ : ¬ V₀.RudinKeislerLe U₀ := by
    rintro ⟨f, hmap⟩
    let t : StageIdx := taskEquiv.symm (Sum.inr f)
    have hst : stage t = kunenPairStep F_base taskEquiv t (fun s _ ↦ stage s) := hstage_eq t
    have hlt_c : IsKunenHausdorffCompat (FU_lt t) (I_lt t) ∧
        IsKunenHausdorffCompat (FV_lt t) (I_lt t) := (hcompat_all t).1
    dsimp only [kunenPairStep] at hst
    rw [dite_eq_left hlt_c, taskEquiv.apply_symm_apply] at hst
    dsimp only at hst
    have hne : (I_lt t).Nonempty :=
      nonempty_compl_iUnion_finset_of_card_lt_power (hκ_eq ▸ card_sub_lt_of_ord_toType t)
        (fun s : {s : StageIdx // s < t} ↦ (stage s.val).2.2)
    have hspec := kunenKillWit_spec hlt_c.2 hlt_c.1 hne.some_mem f
    let S : Set Y := (kunenKillWit hlt_c.2 hlt_c.1 hne.some_mem f).2.2.2
    have hSV : S ∈ V₀ := hV₀_le (le_inf_generate_stage (fun s ↦ (stage s).2.1) t (by
      rw [congrArg (fun p ↦ p.2.1) hst]; exact hspec.1))
    have hSU : f ⁻¹' Sᶜ ∈ U₀ := hU₀_le (le_inf_generate_stage (fun s ↦ (stage s).1) t (by
      rw [congrArg Prod.fst hst]; exact hspec.2.1))
    have hSpreU : f ⁻¹' S ∈ U₀ := by rw [← Ultrafilter.mem_map, hmap]; exact hSV
    exact U₀.empty_notMem (Set.inter_compl_self (f ⁻¹' S) ▸ Filter.inter_mem hSpreU hSU)
  let U : Ultrafilter α := Ultrafilter.map e_pair U₀
  let V : Ultrafilter α := Ultrafilter.map e_pair V₀
  have hEU : U.RudinKeislerEquiv U₀ := RudinKeislerEquiv.of_equiv e_pair U₀
  have hEV : V.RudinKeislerEquiv V₀ := RudinKeislerEquiv.of_equiv e_pair V₀
  exact ⟨U, V,
    (isFree_iff U).mpr (hEU.rudinKeislerLe_symm.le_cofinite
      (hU₀_le.trans (inf_le_left.trans inf_le_right))),
    (isFree_iff V).mpr (hEV.rudinKeislerLe_symm.le_cofinite
      (hV₀_le.trans (inf_le_left.trans inf_le_right))),
    fun hle ↦ hU₀_not_V₀
      ((hEV.rudinKeislerLe_congr_right).mp ((hEU.rudinKeislerLe_congr_left).mp hle)),
    fun hle ↦ hV₀_not_U₀
      ((hEU.rudinKeislerLe_congr_right).mp ((hEV.rudinKeislerLe_congr_left).mp hle)),
    fun hH ↦ not_isHausdorff_of_le_comap_fst hW_notH
      (hU₀_le.trans (inf_le_left.trans inf_le_left)) (hEU.isHausdorff_iff.mp hH),
    fun hH ↦ not_isHausdorff_of_le_comap_fst hW_notH
      (hV₀_le.trans (inf_le_left.trans inf_le_left)) (hEV.isHausdorff_iff.mp hH)⟩

end KunenNonHausdorffIncomparable

section Witnesses

/-- Positive non-vacuity witness on a nontrivial carrier: `Ultrafilter.IsHausdorff` holds for
`pure 0 : Ultrafilter ℕ`. -/
theorem exists_isHausdorff_nontrivial :
    ∃ (α : Type) (U : Ultrafilter α), Nontrivial α ∧ U.IsHausdorff :=
  ⟨ℕ, pure 0, inferInstance, isHausdorff_pure 0⟩

/-- Negative non-tautology witness on a nontrivial carrier: there exists an ultrafilter on
$\mathbb{N}$ for which `Ultrafilter.IsHausdorff` fails. -/
theorem exists_not_isHausdorff_nontrivial :
    ∃ (α : Type) (U : Ultrafilter α), Nontrivial α ∧ ¬ U.IsHausdorff :=
  let ⟨U, _, hnot⟩ := exists_isFree_and_not_isHausdorff (α := ℕ)
  ⟨ℕ, U, inferInstance, hnot⟩

end Witnesses

end Ultrafilter

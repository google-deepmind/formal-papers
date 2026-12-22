module

public import PaperLib.SetTheory.IteratedProperForcing.Semiproper
public import PaperLib.SetTheory.IteratedProperForcing.Supercompact

/-!
# $\aleph_2$-Saturation of $\mathrm{NS}_{\omega_1}$ from Martin's Maximum

This module proves Foreman–Magidor–Shelah's saturation theorem (1988, Theorem 4): under
`Forcing.MartinsMaximum`, the nonstationary ideal on $\omega_1$ is $\aleph_2$-saturated
(`Order.IsAlephTwoSaturatedNSOmegaOne`).

Given any antichain $\mathcal{A}$ of stationary subsets of $\omega_1$ with pairwise nonstationary
intersections, we extend $\mathcal{A}$ by Zorn's Lemma to a maximal antichain and construct the
sealing forcing `Forcing.SealingCond 𝒜` shooting a club $C \subseteq \omega_1$ contained in the
diagonal union of a generic enumeration $F : \omega_1 \rightharpoonup \mathcal{A}$. Maximality of
$\mathcal{A}$ yields `Forcing.PreservesStationaryOmegaOne (Forcing.SealingCond 𝒜)`, and applying
`Forcing.MartinsMaximum` to $\aleph_1$ dense sets together with Fodor's pressing-down lemma forces
$\mathcal{A} \subseteq \mathrm{range}(F)$, hence `#𝒜 ≤ ℵ₁ < ℵ₂`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Ordinal

namespace Forcing

section OmegaOneFodor

/-- Fodor's pressing-down lemma on `(ℵ₁ : Cardinal.{u}).ord.ToType`: every regressive function on a
stationary subset of $\omega_1$ is constant on a stationary subset. -/
theorem exists_isStationary_fiber_of_isRegressiveOn_aleph_one
    {S : Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType} (hS : IsStationary S)
    {g : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType →
      (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType}
    (hg : Set.IsRegressiveOn g S) :
    ∃ y : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType, IsStationary {x ∈ S | g x = y} := by
  by_contra! hall
  have hmem : ∀ y, {x ∈ S | g x = y}ᶜ ∈
      Order.clubFilter (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
        Order.cof_aleph_one_ord_toType_ne_aleph0 := fun y ↦ by
    by_contra hnot
    exact hall y ((Order.isStationary_iff_compl_notMem_clubFilter
      Order.cof_aleph_one_ord_toType_ne_aleph0).mpr hnot)
  have hdiag : Set.diagInter (fun y ↦ {x ∈ S | g x = y}ᶜ) ∈
      Order.clubFilter (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
        Order.cof_aleph_one_ord_toType_ne_aleph0 :=
    Order.isFineNormal_clubFilter_aleph_one.isNormal.diagInter_mem hmem
  have hsub : Set.diagInter (fun y ↦ {x ∈ S | g x = y}ᶜ) ⊆ Sᶜ := by
    intro x hx hxS
    exact Set.mem_diagInter_iff.mp hx (g x) (hg x hxS) ⟨hxS, rfl⟩
  exact ((Order.isStationary_iff_compl_notMem_clubFilter
    Order.cof_aleph_one_ord_toType_ne_aleph0).mp hS) (Filter.mem_of_superset hdiag hsub)

/-- Order isomorphism between `(ℵ₁ : Cardinal.{u}).ord.ToType` and
`Set.Iio (Ordinal.omega 1 : Ordinal.{u})`. -/
noncomputable def omegaOneEquivIio :
    (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType ≃o Set.Iio (Ordinal.omega 1 : Ordinal.{u}) where
  toFun a :=
    ⟨((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm a).val,
      (Cardinal.ord_aleph 1) ▸
        ((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm a).property⟩
  invFun x := Ordinal.ToType.mk ⟨x.val, (Cardinal.ord_aleph 1).symm ▸ x.property⟩
  left_inv a := by simp
  right_inv x := by ext; simp
  map_rel_iff' :=
    (Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm.le_iff_le

theorem isClub_preimage_omegaOneEquivIio {C : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))}
    (hC : IsClub C) : IsClub (omegaOneEquivIio ⁻¹' C) := by
  let e := omegaOneEquivIio.{u}
  refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun {t} ht htne {x} hxlub ↦ ?_, fun a ↦ ?_⟩
  · have himg : e '' t ⊆ C := fun _ ⟨y, hyt, hy⟩ ↦ hy ▸ ht hyt
    have hlub : IsLUB (e '' t) (e x) :=
      ⟨by rintro _ ⟨y, hyt, rfl⟩; exact e.monotone (hxlub.1 hyt),
       fun u hu ↦ by
         have hub : e.symm u ∈ upperBounds t := fun y hyt ↦ by
           rw [← e.le_iff_le, e.apply_symm_apply]; exact hu ⟨y, hyt, rfl⟩
         simpa [e.apply_symm_apply] using e.monotone (hxlub.2 hub)⟩
    exact (dirSupClosed_iff_of_linearOrder.mp hC.dirSupClosed) himg (htne.image e) hlub
  · obtain ⟨y, hyC, hay⟩ := hC.isCofinal (e a)
    refine ⟨e.symm y, ?_, ?_⟩
    · simpa [e, Set.mem_preimage] using hyC
    · rw [← e.le_iff_le, e.apply_symm_apply]; exact hay

theorem isStationary_image_omegaOneEquivIio
    {S : Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType} (hS : IsStationary S) :
    IsStationary (omegaOneEquivIio '' S) := by
  intro C hC
  obtain ⟨x, hxS, hxC⟩ := hS (isClub_preimage_omegaOneEquivIio hC)
  exact ⟨omegaOneEquivIio x, ⟨x, hxS, rfl⟩, hxC⟩

theorem isStationary_preimage_omegaOneEquivIio
    {S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))} (hS : IsStationary S) :
    IsStationary (omegaOneEquivIio ⁻¹' S) := by
  let e := omegaOneEquivIio.{u}
  intro C hC
  have himg_club : IsClub (e '' C) := by
    refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun {t} ht htne {x} hxlub ↦ ?_, fun a ↦ ?_⟩
    · let t' : Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType := e.symm '' t
      have ht'sub : t' ⊆ C := by
        rintro _ ⟨y, hyt, rfl⟩
        obtain ⟨z, hzC, rfl⟩ := ht hyt
        simpa using hzC
      have hlub : IsLUB t' (e.symm x) :=
        ⟨by rintro _ ⟨y, hyt, rfl⟩; exact e.symm.monotone (hxlub.1 hyt),
         fun u hu ↦ by
           have hub : e u ∈ upperBounds t := fun y hyt ↦ by
             rw [← e.symm.le_iff_le, e.symm_apply_apply]; exact hu ⟨y, hyt, rfl⟩
           simpa [e.symm_apply_apply] using e.symm.monotone (hxlub.2 hub)⟩
      exact ⟨e.symm x, (dirSupClosed_iff_of_linearOrder.mp hC.dirSupClosed) ht'sub
          (htne.image e.symm) hlub,
        e.apply_symm_apply x⟩
    · obtain ⟨y, hyC, hay⟩ := hC.isCofinal (e.symm a)
      exact ⟨e y, ⟨y, hyC, rfl⟩, by simpa using e.monotone hay⟩
  obtain ⟨y, hyS, ⟨x, hxC, rfl⟩⟩ := hS himg_club
  exact ⟨x, hyS, hxC⟩

end OmegaOneFodor

section SealingForcing

/-- Conditions of Foreman–Magidor–Shelah's sealing forcing for a family `𝒜` of subsets of
`Ω₁ = (ℵ₁).ord.ToType`: a closed bounded subset `s ⊆ [0, top]` together with a countable partial
map `f : Ω₁ ⇀ 𝒜` witnessing that every `α ∈ s` belongs to `f ξ` for some `ξ < α`. -/
structure SealingCond (𝒜 : Set (Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType)) where
  /-- Closed subset of `Ω₁` bounded above by `top`. -/
  s : Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
  /-- Upper bound on `s` controlling end-extensions. -/
  top : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
  /-- `s` is contained in `Set.Iic top`. -/
  subset_Iic : s ⊆ Set.Iic top
  /-- `s` is closed under directed suprema in `Ω₁`. -/
  closed : DirSupClosed s
  /-- Countable partial enumeration of `𝒜`. -/
  f : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → Option 𝒜
  /-- Domain of `f` is countable. -/
  countable_dom : {ξ | (f ξ).isSome}.Countable
  /-- Every element of `s` lies in the diagonal union of `f`. -/
  mem_diag : ∀ α ∈ s, ∃ ξ < α, ∃ A : 𝒜, f ξ = some A ∧ α ∈ A.val

/-- Forcing preorder on `SealingCond 𝒜`: `q ≤ p` iff `q.s` end-extends `p.s` above `p.top` and
`q.f` extends `p.f`. -/
instance SealingCond.instPreorder
    (𝒜 : Set (Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType)) :
    Preorder (SealingCond 𝒜) where
  le q p := p.top ≤ q.top ∧ (∀ x ≤ p.top, x ∈ q.s ↔ x ∈ p.s) ∧
    ∀ ξ A, p.f ξ = some A → q.f ξ = some A
  le_refl p := ⟨le_rfl, fun _ _ ↦ Iff.rfl, fun _ _ h ↦ h⟩
  le_trans r q p hrq hqp :=
    ⟨hqp.1.trans hrq.1,
     fun x hxp ↦ (hrq.2.1 x (hxp.trans hqp.1)).trans (hqp.2.1 x hxp),
     fun ξ A h ↦ hrq.2.2 ξ A (hqp.2.2 ξ A h)⟩

private lemma zero_lt_aleph_one_ord :
    (0 : Ordinal.{u}) < (Cardinal.aleph 1 : Cardinal.{u}).ord :=
  Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one)

private noncomputable def zeroΩ₁ : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType :=
  Ordinal.ToType.mk ⟨0, zero_lt_aleph_one_ord⟩

private lemma countable_Iic_aleph_one (a : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType) :
    (Set.Iic a : Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType).Countable := by
  have hIio : (Set.Iio a : Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType).Countable := by
    have hlt : #(Set.Iio a) < Cardinal.aleph 1 := by
      have h := Cardinal.mk_Iio_lt a (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
      rwa [Cardinal.mk_ord_toType] at h
    exact Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp hlt)
  have hEq : (Set.Iic a : Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType) =
      insert a (Set.Iio a) := by ext x; simp [le_iff_eq_or_lt]
  exact hEq ▸ hIio.insert a

private lemma exists_gt_of_countable_aleph_one
    {U : Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType} (hU : U.Countable) :
    ∃ δ : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType, ∀ α ∈ U, α < δ := by
  have hlt : #U < Order.cof (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType := by
    rw [← Ordinal.cof_type, Ordinal.type_toType, Cardinal.isRegular_aleph_one.cof_ord]
    exact (Cardinal.le_aleph0_iff_set_countable.mpr hU).trans_lt Cardinal.aleph0_lt_aleph_one
  have hnc : ¬ IsCofinal U := fun hcof ↦ not_le_of_gt hlt (Order.cof_le hcof)
  rw [IsCofinal] at hnc; push Not at hnc; exact hnc

private noncomputable def succΩ₁ (a : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType) :
    (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType :=
  let e := omegaOneEquivIio.{u}
  have hlim : Order.IsSuccLimit (Ordinal.omega 1 : Ordinal.{u}) :=
    (Cardinal.ord_aleph 1) ▸ Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
  e.symm ⟨(e a).val + 1, hlim.add_one_lt (e a).property⟩

private lemma lt_succΩ₁ (a : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType) : a < succΩ₁ a := by
  let e := omegaOneEquivIio.{u}
  change a < e.symm ⟨(e a).val + 1, _⟩
  rw [← e.lt_iff_lt, e.apply_symm_apply]
  exact Subtype.mk_lt_mk.mpr (Order.lt_succ (e a).val)

instance SealingCond.instNonempty
    (𝒜 : Set (Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType)) :
    Nonempty (SealingCond 𝒜) :=
  ⟨⟨∅, zeroΩ₁, Set.empty_subset _, by
      rw [dirSupClosed_iff_of_linearOrder]; intro t ht htne; obtain ⟨x, hx⟩ := htne
      exact False.elim (ht hx),
    fun _ ↦ none, by simp, fun _ h ↦ False.elim h⟩⟩

/-- Extending a sealing condition by assigning `A` at a fresh coordinate `γ` outside `dom(p.f)`. -/
private noncomputable def SealingCond.addToFun
    {𝒜 : Set (Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType)}
    (p : SealingCond 𝒜) (A : 𝒜) :
    Σ γ : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType,
      {q : SealingCond 𝒜 // q ≤ p ∧ q.f γ = some A} := by
  classical
  let hγ := exists_gt_of_countable_aleph_one p.countable_dom
  let γ := hγ.choose
  have hγ_none : p.f γ = none := by
    cases h : p.f γ with
    | none => rfl
    | some B =>
      have hlt : γ < γ := hγ.choose_spec γ (by simp [h])
      exact False.elim (lt_irrefl γ hlt)
  let f' : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → Option 𝒜 :=
    fun ξ ↦ if ξ = γ then some A else p.f ξ
  have hf'_dom : {ξ | (f' ξ).isSome}.Countable := by
    refine (p.countable_dom.insert γ).mono fun ξ hξ ↦ ?_
    rw [Set.mem_ofPred_eq] at hξ
    dsimp only [f'] at hξ
    by_cases h : ξ = γ
    · exact Or.inl h
    · simp only [h, ↓reduceIte] at hξ; exact Or.inr hξ
  let q : SealingCond 𝒜 :=
    { s := p.s
      top := p.top
      subset_Iic := p.subset_Iic
      closed := p.closed
      f := f'
      countable_dom := hf'_dom
      mem_diag := fun α hα ↦ by
        obtain ⟨ξ, hξα, B, hB, hαB⟩ := p.mem_diag α hα
        have hne : ξ ≠ γ := fun heq ↦ by
          rw [heq, hγ_none] at hB; cases hB
        exact ⟨ξ, hξα, B, by simp [f', hne, hB], hαB⟩ }
  refine ⟨γ, q, ⟨le_rfl, fun _ _ ↦ Iff.rfl, fun ξ B hB ↦ ?_⟩, by simp [q, f']⟩
  have hne : ξ ≠ γ := fun heq ↦ by rw [heq, hγ_none] at hB; cases hB
  simp [q, f', hne, hB]

/-- Extending a sealing condition `p` with `p.f γ = some A` by appending a new top element
`β ∈ A.1` strictly above `max p.top (max α γ)`. -/
private noncomputable def SealingCond.extendWithMem
    {𝒜 : Set (Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType)}
    (p : SealingCond 𝒜) {γ : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType} {A : 𝒜}
    (hfγ : p.f γ = some A) {β : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType}
    (hβA : β ∈ A.val) (hptop : p.top < β) (hγβ : γ < β) :
    {q : SealingCond 𝒜 // q ≤ p ∧ q.top = β ∧ β ∈ q.s} := by
  let s' : Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType := insert β p.s
  have hsub : s' ⊆ Set.Iic β := by
    rintro x (rfl | hxp)
    · exact Set.mem_Iic.mpr le_rfl
    · exact Set.mem_Iic.mpr ((Set.mem_Iic.mp (p.subset_Iic hxp)).trans hptop.le)
  have hclosed : DirSupClosed s' := by
    rw [dirSupClosed_iff_of_linearOrder]
    intro t ht htne x hxlub
    by_cases hβt : β ∈ t
    · have hxβ : x = β := le_antisymm (hxlub.2 fun y hyt ↦ hsub (ht hyt)) (hxlub.1 hβt)
      exact hxβ ▸ Or.inl rfl
    · have htsub : t ⊆ p.s := fun y hyt ↦ (ht hyt).resolve_left fun hyβ ↦ hβt (hyβ ▸ hyt)
      exact Or.inr ((dirSupClosed_iff_of_linearOrder.mp p.closed) htsub htne hxlub)
  let q : SealingCond 𝒜 :=
    { s := s'
      top := β
      subset_Iic := hsub
      closed := hclosed
      f := p.f
      countable_dom := p.countable_dom
      mem_diag := fun α hα ↦ by
        rcases hα with rfl | hαp
        · exact ⟨γ, hγβ, A, hfγ, hβA⟩
        · exact p.mem_diag α hαp }
  refine ⟨q, ⟨hptop.le, fun x hx ↦ ?_, fun _ _ h ↦ h⟩, rfl, Or.inl rfl⟩
  exact ⟨fun hx' ↦ hx'.resolve_left (ne_of_lt (hx.trans_lt hptop)), Or.inr⟩

/-- Limit condition of a descending `ω`-chain of sealing conditions whose `top` values converge to
`δ ∈ A.1` with `(q 0).f γ₀ = some A` and `γ₀ < δ`. -/
private noncomputable def SealingCond.chainLimit
    {𝒜 : Set (Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType)}
    (q : ℕ → SealingCond 𝒜) (hanti : ∀ m n, m ≤ n → q n ≤ q m)
    {δ γ₀ : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType} {A : 𝒜}
    (hfγ : (q 0).f γ₀ = some A) (hγδ : γ₀ < δ) (hδA : δ ∈ A.val)
    (htop_lt : ∀ n, (q n).top < δ)
    (htop_cof : ∀ α < δ, ∃ n, α < (q n).top) :
    {qInf : SealingCond 𝒜 // ∀ n, qInf ≤ q n} := by
  classical
  let sInf : Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType := insert δ (⋃ n, (q n).s)
  have hcompat : ∀ m n ξ B₁ B₂, (q m).f ξ = some B₁ → (q n).f ξ = some B₂ → B₁ = B₂ := by
    intro m n ξ B₁ B₂ h₁ h₂
    let k := max m n
    have hk₁ := (hanti m k (le_max_left m n)).2.2 ξ B₁ h₁
    have hk₂ := (hanti n k (le_max_right m n)).2.2 ξ B₂ h₂
    exact Option.some.inj (hk₁.symm.trans hk₂)
  let fInf : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → Option 𝒜 :=
    fun ξ ↦ if h : ∃ n, ((q n).f ξ).isSome then (q h.choose).f ξ else none
  have hfInf_ext : ∀ n ξ B, (q n).f ξ = some B → fInf ξ = some B := by
    intro n ξ B hB
    have hex : ∃ m, ((q m).f ξ).isSome := ⟨n, by simp [hB]⟩
    have hspec := hex.choose_spec
    cases hch : (q hex.choose).f ξ with
    | none => simp [hch] at hspec
    | some B' =>
      have hEq : B' = B := hcompat hex.choose n ξ B' B hch hB
      simp [fInf, hex, hch, hEq]
  have hfInf_dom : {ξ | (fInf ξ).isSome}.Countable := by
    refine (Set.countable_iUnion fun n ↦ (q n).countable_dom).mono fun ξ hξ ↦ ?_
    rw [Set.mem_ofPred_eq] at hξ
    dsimp only [fInf] at hξ
    by_cases hex : ∃ n, ((q n).f ξ).isSome
    · obtain ⟨n, hn⟩ := hex
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    · simp [hex] at hξ
  have hmem_sInf : ∀ n x, x ≤ (q n).top → (x ∈ sInf ↔ x ∈ (q n).s) := by
    intro n x hx
    constructor
    · rintro (rfl | hxU)
      · exact False.elim ((htop_lt n).not_ge hx)
      · obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxU
        let k := max m n
        have hxk : x ∈ (q k).s :=
          ((hanti m k (le_max_left m n)).2.1 x ((q m).subset_Iic hxm)).mpr hxm
        exact ((hanti n k (le_max_right m n)).2.1 x hx).mp hxk
    · intro hxn
      exact Or.inr (Set.mem_iUnion.mpr ⟨n, hxn⟩)
  have hsub : sInf ⊆ Set.Iic δ := by
    rintro x (rfl | hxU)
    · exact Set.mem_Iic.mpr le_rfl
    · obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxU
      exact Set.mem_Iic.mpr ((Set.mem_Iic.mp ((q n).subset_Iic hxn)).trans (htop_lt n).le)
  have hclosed : DirSupClosed sInf := by
    rw [dirSupClosed_iff_of_linearOrder]
    intro t ht htne x hxlub
    have hxle : x ≤ δ := hxlub.2 fun y hyt ↦ hsub (ht hyt)
    rcases hxle.eq_or_lt with rfl | hxlt
    · exact Or.inl rfl
    · obtain ⟨n, hxn⟩ := htop_cof x hxlt
      have htsub : t ⊆ (q n).s := fun y hyt ↦
        (hmem_sInf n y ((hxlub.1 hyt).trans hxn.le)).mp (ht hyt)
      exact Or.inr (Set.mem_iUnion.mpr
        ⟨n, (dirSupClosed_iff_of_linearOrder.mp (q n).closed) htsub htne hxlub⟩)
  let qInf : SealingCond 𝒜 :=
    { s := sInf
      top := δ
      subset_Iic := hsub
      closed := hclosed
      f := fInf
      countable_dom := hfInf_dom
      mem_diag := fun α hα ↦ by
        rcases hα with rfl | hαU
        · exact ⟨γ₀, hγδ, A, hfInf_ext 0 γ₀ A hfγ, hδA⟩
        · obtain ⟨n, hαn⟩ := Set.mem_iUnion.mp hαU
          obtain ⟨ξ, hξα, B, hB, hαB⟩ := (q n).mem_diag α hαn
          exact ⟨ξ, hξα, B, hfInf_ext n ξ B hB, hαB⟩ }
  exact ⟨qInf, fun n ↦ ⟨(htop_lt n).le, fun x hx ↦ hmem_sInf n x hx,
    fun ξ B hB ↦ hfInf_ext n ξ B hB⟩⟩

/-- **Stationary Preservation for Foreman–Magidor–Shelah's Sealing Forcing**:
if `𝒜` is a maximal antichain of stationary subsets of $\omega_1$ (every stationary $S \subseteq
\omega_1$ has stationary intersection with some $A \in \mathcal{A}$), then `SealingCond 𝒜`
preserves all stationary subsets of $\omega_1$. -/
theorem preservesStationaryOmegaOne_sealingCond
    {𝒜 : Set (Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType)}
    (hmax : ∀ S : Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType, IsStationary S →
      ∃ A ∈ 𝒜, IsStationary (S ∩ A)) :
    PreservesStationaryOmegaOne (SealingCond 𝒜) := by
  classical
  refine ⟨fun S hS C hC p₀ ↦ ?_⟩
  let Ω₁ := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
  let e : Ω₁ ≃o Set.Iio (Ordinal.omega 1 : Ordinal.{u}) := omegaOneEquivIio
  have hS' : IsStationary (e ⁻¹' S) := isStationary_preimage_omegaOneEquivIio hS
  obtain ⟨A, hA𝒜, hSA⟩ := hmax (e ⁻¹' S) hS'
  let A_sub : 𝒜 := ⟨A, hA𝒜⟩
  let addRes := p₀.addToFun A_sub
  let γ₀ : Ω₁ := addRes.1
  let p₁ : SealingCond 𝒜 := addRes.2.val
  have hp₁_le : p₁ ≤ p₀ := addRes.2.property.1
  have hp₁_f : p₁.f γ₀ = some A_sub := addRes.2.property.2
  have hA_cof : ∀ β : Ω₁, ∃ β' : Ω₁, β < β' ∧ β' ∈ A := fun β ↦ by
    have hclub : IsClub (Set.Ici (succΩ₁ β)) := ⟨DirSupClosed.Ici _, IsCofinal.Ici _⟩
    obtain ⟨β', ⟨_, hβ'A⟩, hβ'ge⟩ := hSA hclub
    exact ⟨β', (lt_succΩ₁ β).trans_le hβ'ge, hβ'A⟩
  have hstep_C : ∀ (p : SealingCond 𝒜) (β : Ω₁),
      ∃ q ≤ p, ∃ α : Ω₁, β ≤ α ∧ q ∈ C (e α) := fun p β ↦ by
    obtain ⟨q, hqp, hqU⟩ := isDense_iff.mp (hC.2.1 (e β)) p
    obtain ⟨γ, hβγ, hqC⟩ := Set.mem_iUnion₂.mp hqU
    refine ⟨q, hqp, e.symm γ, ?_, ?_⟩
    · rw [← e.le_iff_le, e.apply_symm_apply]; exact hβγ
    · simpa [e.apply_symm_apply] using hqC
  let X := SealingCond 𝒜 ⊕ Ω₁
  let stepHull (W : Set.CountableSubset X) : Set.CountableSubset X :=
    let P_in := Sum.inl ⁻¹' (W : Set X)
    let O_in := Sum.inr ⁻¹' (W : Set X)
    have : Countable P_in := Set.countable_coe_iff.mpr (W.countable'.preimage Sum.inl_injective)
    have : Countable O_in := Set.countable_coe_iff.mpr (W.countable'.preimage Sum.inr_injective)
    let U₁ : Set X := (fun z : P_in × O_in ↦
      Sum.inl (hstep_C z.1.val z.2.val).choose) '' Set.univ
    let U₂ : Set X := (fun z : P_in × O_in ↦
      Sum.inr (hstep_C z.1.val z.2.val).choose_spec.2.choose) '' Set.univ
    let U₃ : Set X := (fun p : P_in ↦ Sum.inr p.val.top) '' Set.univ
    let U₄ : Set X := ⋃ p : P_in, Sum.inr '' {ξ | (p.val.f ξ).isSome}
    let U₅ : Set X := (fun z : P_in × O_in ↦
      if hf : z.1.val.f γ₀ = some A_sub then
        let β' := (hA_cof (max z.1.val.top (max z.2.val γ₀))).choose
        have hspec := (hA_cof (max z.1.val.top (max z.2.val γ₀))).choose_spec
        Sum.inl (z.1.val.extendWithMem hf hspec.2
          ((le_max_left _ _).trans_lt hspec.1)
          (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hspec.1)).val
      else Sum.inl p₁) '' Set.univ
    let U₆ : Set X := ⋃ α : O_in, Sum.inr '' Set.Iic α.val
    W ⊔ ⟨U₁, Set.countable_univ.image _⟩ ⊔ ⟨U₂, Set.countable_univ.image _⟩ ⊔
      ⟨U₃, Set.countable_univ.image _⟩ ⊔
      ⟨U₄, Set.countable_iUnion fun p ↦ p.val.countable_dom.image _⟩ ⊔
      ⟨U₅, Set.countable_univ.image _⟩ ⊔
      ⟨U₆, Set.countable_iUnion fun α ↦ (countable_Iic_aleph_one α.val).image _⟩
  let iterHull (W : Set.CountableSubset X) : ℕ → Set.CountableSubset X :=
    Nat.rec W fun _ cur ↦ stepHull cur
  let closeHull (W : Set.CountableSubset X) : Set.CountableSubset X :=
    Set.CountableSubset.omegaSup (iterHull W)
  have hle_stepHull : ∀ W, W ≤ stepHull W := fun W ↦
    le_sup_left.trans (le_sup_left.trans (le_sup_left.trans
      (le_sup_left.trans (le_sup_left.trans le_sup_left))))
  have hle_closeHull : ∀ W, W ≤ closeHull W := fun W ↦
    Set.CountableSubset.le_omegaSup (iterHull W) 0
  have hstep_mono : ∀ W, Monotone (iterHull W) := fun W ↦
    monotone_nat_of_le_succ fun _ ↦ hle_stepHull _
  have hclose_mem_step : ∀ W n x, x ∈ stepHull (iterHull W n) →
      x ∈ closeHull W := fun W n x hx ↦
    Set.CountableSubset.mem_omegaSup_iff.mpr ⟨n + 1, hx⟩
  have hclose_closed : ∀ W, stepHull (closeHull W) ≤ closeHull W := fun W z hz ↦ by
    rcases hz with (((((hz | ⟨⟨⟨p, hp⟩, ⟨β, hβ⟩⟩, -, rfl⟩) |
      ⟨⟨⟨p, hp⟩, ⟨β, hβ⟩⟩, -, rfl⟩) | ⟨⟨p, hp⟩, -, rfl⟩) |
      ⟨_, ⟨⟨p, hp⟩, rfl⟩, ξ, hξ, rfl⟩) | ⟨⟨⟨p, hp⟩, ⟨β, hβ⟩⟩, -, rfl⟩) |
      ⟨_, ⟨⟨α, hα⟩, rfl⟩, ξ, hξ, rfl⟩
    · exact hz
    · obtain ⟨n₁, hn₁⟩ := Set.CountableSubset.mem_omegaSup_iff.mp hp
      obtain ⟨n₂, hn₂⟩ := Set.CountableSubset.mem_omegaSup_iff.mp hβ
      exact hclose_mem_step W (max n₁ n₂) _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨(⟨p, hstep_mono W (le_max_left _ _) hn₁⟩, ⟨β, hstep_mono W (le_max_right _ _) hn₂⟩),
          trivial, rfl⟩))))))
    · obtain ⟨n₁, hn₁⟩ := Set.CountableSubset.mem_omegaSup_iff.mp hp
      obtain ⟨n₂, hn₂⟩ := Set.CountableSubset.mem_omegaSup_iff.mp hβ
      exact hclose_mem_step W (max n₁ n₂) _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨(⟨p, hstep_mono W (le_max_left _ _) hn₁⟩, ⟨β, hstep_mono W (le_max_right _ _) hn₂⟩),
          trivial, rfl⟩)))))
    · obtain ⟨n, hn⟩ := Set.CountableSubset.mem_omegaSup_iff.mp hp
      exact hclose_mem_step W n _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨p, hn⟩, trivial, rfl⟩))))
    · obtain ⟨n, hn⟩ := Set.CountableSubset.mem_omegaSup_iff.mp hp
      exact hclose_mem_step W n _ (Or.inl (Or.inl (Or.inr
        (Set.mem_iUnion.mpr ⟨⟨p, hn⟩, ⟨ξ, hξ, rfl⟩⟩))))
    · obtain ⟨n₁, hn₁⟩ := Set.CountableSubset.mem_omegaSup_iff.mp hp
      obtain ⟨n₂, hn₂⟩ := Set.CountableSubset.mem_omegaSup_iff.mp hβ
      exact hclose_mem_step W (max n₁ n₂) _ (Or.inl (Or.inr
        ⟨(⟨p, hstep_mono W (le_max_left _ _) hn₁⟩, ⟨β, hstep_mono W (le_max_right _ _) hn₂⟩),
          trivial, rfl⟩))
    · obtain ⟨n, hn⟩ := Set.CountableSubset.mem_omegaSup_iff.mp hα
      exact hclose_mem_step W n _ (Or.inr (Set.mem_iUnion.mpr ⟨⟨α, hn⟩, ⟨ξ, hξ, rfl⟩⟩))
  let baseW : Set.CountableSubset X :=
    ⟨{Sum.inl p₁, Sum.inr γ₀, Sum.inr p₁.top},
      (Set.countable_singleton _).union ((Set.countable_singleton _).union
        (Set.countable_singleton _))⟩
  let boundO (W : Set.CountableSubset X) : Ω₁ :=
    (exists_gt_of_countable_aleph_one (W.countable'.preimage Sum.inr_injective)).choose
  have hboundO : ∀ W (α : Ω₁), Sum.inr α ∈ W → α < boundO W := fun W α hα ↦
    (exists_gt_of_countable_aleph_one (W.countable'.preimage Sum.inr_injective)).choose_spec α hα
  let chain : Ordinal.{u} → Set.CountableSubset X := fun o ↦
    Ordinal.limitRecOn o (closeHull baseW)
      (fun β ih ↦
        if hβ : β < Ordinal.omega 1 then
          closeHull (ih ⊔ ⟨{Sum.inr (succΩ₁ (max (boundO ih) (e.symm ⟨β, hβ⟩)))},
            Set.countable_singleton _⟩)
        else ih)
      (fun o _ ih ↦
        if ho : o < Ordinal.omega 1 then
          ⟨⋃ β : Set.Iio o, (ih β.val β.property : Set X),
            have : Countable (Set.Iio o) :=
              Set.countable_coe_iff.mpr (Cardinal.countable_Iio_of_lt_omega_one ho)
            Set.countable_iUnion fun β ↦ (ih β.val β.property).countable'⟩
        else closeHull baseW)
  have hchain_zero : chain 0 = closeHull baseW := by simp [chain]
  have hchain_succ : ∀ {β : Ordinal.{u}} (hβ : β < Ordinal.omega 1),
      chain (β + 1) = closeHull (chain β ⊔
        ⟨{Sum.inr (succΩ₁ (max (boundO (chain β)) (e.symm ⟨β, hβ⟩)))},
          Set.countable_singleton _⟩) := fun {β} hβ ↦ by
    simp only [chain, Ordinal.limitRecOn_add_one, hβ, ↓reduceDIte]
  have hchain_lim : ∀ {o : Ordinal.{u}}, Order.IsSuccLimit o → o < Ordinal.omega 1 →
      ∀ y : X, y ∈ chain o ↔ ∃ β < o, y ∈ chain β := fun {o} ho holt y ↦ by
    simp only [chain, Ordinal.limitRecOn_limit _ _ _ _ ho, holt, ↓reduceDIte]
    change y ∈ ⋃ β : Set.Iio o, (chain β.val : Set X) ↔ ∃ β < o, y ∈ chain β
    simp [Set.mem_iUnion]
  have hchain_mono : ∀ {α β : Ordinal.{u}}, α ≤ β → β < Ordinal.omega 1 →
      chain α ≤ chain β := by
    intro α β hαβ hβ
    induction β using Ordinal.limitRecOn with
    | zero => exact (le_antisymm hαβ (zero_le (a := α))) ▸ le_rfl
    | add_one γ ih =>
      rcases hαβ.eq_or_lt with rfl | hlt
      · exact le_rfl
      · have hle : α ≤ γ := Order.lt_succ_iff.mp (Order.succ_eq_add_one γ ▸ hlt)
        have hγ : γ < Ordinal.omega 1 := (Order.lt_succ γ).trans hβ
        rw [hchain_succ hγ]
        exact (ih hle hγ).trans (le_sup_left.trans (hle_closeHull _))
    | limit o ho _ =>
      rcases hαβ.eq_or_lt with rfl | hlt
      · exact le_rfl
      · intro y hy; exact (hchain_lim ho hβ y).mpr ⟨α, hlt, hy⟩
  have hchain_closed_step : ∀ {o : Ordinal.{u}}, o < Ordinal.omega 1 →
      stepHull (chain o) ≤ chain o := by
    intro o ho
    induction o using Ordinal.limitRecOn with
    | zero => rw [hchain_zero]; exact hclose_closed baseW
    | add_one β _ =>
      have hβ : β < Ordinal.omega 1 := (Order.lt_succ β).trans ho
      rw [hchain_succ hβ]; exact hclose_closed _
    | limit o hlim ih =>
      intro y hy
      rcases hy with (((((hy | ⟨⟨⟨p, hp⟩, ⟨α, hα⟩⟩, -, rfl⟩) |
        ⟨⟨⟨p, hp⟩, ⟨α, hα⟩⟩, -, rfl⟩) | ⟨⟨p, hp⟩, -, rfl⟩) |
        ⟨_, ⟨⟨p, hp⟩, rfl⟩, ξ, hξ, rfl⟩) | ⟨⟨⟨p, hp⟩, ⟨α, hα⟩⟩, -, rfl⟩) |
        ⟨_, ⟨⟨α, hα⟩, rfl⟩, ξ, hξ, rfl⟩
      · exact hy
      · obtain ⟨β₁, hβ₁, hp₁⟩ := (hchain_lim hlim ho _).mp hp
        obtain ⟨β₂, hβ₂, hα₂⟩ := (hchain_lim hlim ho _).mp hα
        let β := max β₁ β₂
        have hβo : β < o := max_lt hβ₁ hβ₂
        exact (hchain_lim hlim ho _).mpr ⟨β, hβo, ih β hβo (hβo.trans ho)
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            ⟨(⟨p, hchain_mono (le_max_left _ _) (hβo.trans ho) hp₁⟩,
              ⟨α, hchain_mono (le_max_right _ _) (hβo.trans ho) hα₂⟩), trivial, rfl⟩))))))⟩
      · obtain ⟨β₁, hβ₁, hp₁⟩ := (hchain_lim hlim ho _).mp hp
        obtain ⟨β₂, hβ₂, hα₂⟩ := (hchain_lim hlim ho _).mp hα
        let β := max β₁ β₂
        have hβo : β < o := max_lt hβ₁ hβ₂
        exact (hchain_lim hlim ho _).mpr ⟨β, hβo, ih β hβo (hβo.trans ho)
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            ⟨(⟨p, hchain_mono (le_max_left _ _) (hβo.trans ho) hp₁⟩,
              ⟨α, hchain_mono (le_max_right _ _) (hβo.trans ho) hα₂⟩), trivial, rfl⟩)))))⟩
      · obtain ⟨β, hβo, hpβ⟩ := (hchain_lim hlim ho _).mp hp
        exact (hchain_lim hlim ho _).mpr ⟨β, hβo, ih β hβo (hβo.trans ho)
          (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨p, hpβ⟩, trivial, rfl⟩))))⟩
      · obtain ⟨β, hβo, hpβ⟩ := (hchain_lim hlim ho _).mp hp
        exact (hchain_lim hlim ho _).mpr ⟨β, hβo, ih β hβo (hβo.trans ho)
          (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨p, hpβ⟩, ⟨ξ, hξ, rfl⟩⟩))))⟩
      · obtain ⟨β₁, hβ₁, hp₁⟩ := (hchain_lim hlim ho _).mp hp
        obtain ⟨β₂, hβ₂, hα₂⟩ := (hchain_lim hlim ho _).mp hα
        let β := max β₁ β₂
        have hβo : β < o := max_lt hβ₁ hβ₂
        exact (hchain_lim hlim ho _).mpr ⟨β, hβo, ih β hβo (hβo.trans ho)
          (Or.inl (Or.inr
            ⟨(⟨p, hchain_mono (le_max_left _ _) (hβo.trans ho) hp₁⟩,
              ⟨α, hchain_mono (le_max_right _ _) (hβo.trans ho) hα₂⟩), trivial, rfl⟩))⟩
      · obtain ⟨β, hβo, hαβ⟩ := (hchain_lim hlim ho _).mp hα
        exact (hchain_lim hlim ho _).mpr ⟨β, hβo, ih β hβo (hβo.trans ho)
          (Or.inr (Set.mem_iUnion.mpr ⟨⟨α, hαβ⟩, ⟨ξ, hξ, rfl⟩⟩))⟩
  have hlim_ω₁ : Order.IsSuccLimit (Ordinal.omega 1 : Ordinal.{u}) :=
    (Cardinal.ord_aleph 1) ▸ Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
  have hsucc_mem : ∀ α : Ω₁, Sum.inr α ∈ chain ((e α).val + 1) := fun α ↦ by
    have hlt : (e α).val + 1 < Ordinal.omega 1 := hlim_ω₁.add_one_lt (e α).property
    have htop_mem : Sum.inr (succΩ₁ (max (boundO (chain (e α).val)) (e.symm ⟨(e α).val,
        (e α).property⟩))) ∈
        chain ((e α).val + 1) := by
      rw [hchain_succ (e α).property]
      exact hle_closeHull _ (Or.inr (Set.mem_singleton _))
    have hα_le : α ≤
        succΩ₁ (max (boundO (chain (e α).val)) (e.symm ⟨(e α).val, (e α).property⟩)) := by
      have hEq : e.symm ⟨(e α).val, (e α).property⟩ = α := e.symm_apply_apply α
      rw [hEq]
      exact (le_max_right _ _).trans (lt_succΩ₁ _).le
    exact hchain_closed_step hlt (Or.inr (Set.mem_iUnion.mpr ⟨⟨_, htop_mem⟩, ⟨α, hα_le, rfl⟩⟩))
  let E : Set Ω₁ :=
    {δ | Order.IsSuccLimit (e δ).val ∧ γ₀ < δ ∧ ∀ α : Ω₁, Sum.inr α ∈ chain (e δ).val ↔ α < δ}
  have hE_club : IsClub E := by
    refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun {t} ht htne {δ} hδlub ↦ ?_, fun α₀ ↦ ?_⟩
    · by_cases hδt : δ ∈ t
      · exact ht hδt
      · obtain ⟨x₀, hx₀t⟩ := htne
        have hx₀lt : x₀ < δ := lt_of_le_of_ne (hδlub.1 hx₀t) fun h ↦ hδt (h ▸ hx₀t)
        have hδlim : Order.IsSuccLimit (e δ).val := by
          refine ⟨not_isMin_of_lt (Subtype.coe_lt_coe.mpr (e.strictMono hx₀lt)),
            Order.isSuccPrelimit_iff_succ_lt.mpr fun γ hγδ ↦ ?_⟩
          let γ' : Ω₁ := e.symm ⟨γ, hγδ.trans (e δ).property⟩
          have hγ'lt : γ' < δ := by
            rw [← e.lt_iff_lt, e.apply_symm_apply]; exact Subtype.mk_lt_mk.mpr hγδ
          have hnot_ub : ¬ (∀ y ∈ t, y ≤ γ') := fun hub ↦ hγ'lt.not_ge (hδlub.2 hub)
          push Not at hnot_ub
          obtain ⟨x, hxt, hγx⟩ := hnot_ub
          have hxlt : x < δ := lt_of_le_of_ne (hδlub.1 hxt) fun h ↦ hδt (h ▸ hxt)
          have hγ_lt_ex : γ < (e x).val := by
            have := e.strictMono hγx; rw [e.apply_symm_apply] at this; exact this
          exact (Order.succ_le_of_lt hγ_lt_ex).trans_lt (Subtype.coe_lt_coe.mpr (e.strictMono hxlt))
        refine ⟨hδlim, (ht hx₀t).2.1.trans hx₀lt, fun α ↦ ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩⟩
        · obtain ⟨η, hηδ, hαη⟩ := (hchain_lim hδlim (e δ).property _).mp hα
          let η' : Ω₁ := e.symm ⟨η, hηδ.trans (e δ).property⟩
          have hη'lt : η' < δ := by
            rw [← e.lt_iff_lt, e.apply_symm_apply]; exact Subtype.mk_lt_mk.mpr hηδ
          have hnot_ub : ¬ (∀ y ∈ t, y ≤ η') := fun hub ↦ hη'lt.not_ge (hδlub.2 hub)
          push Not at hnot_ub
          obtain ⟨x, hxt, hηx⟩ := hnot_ub
          have hη_lt_ex : η < (e x).val := by
            have := e.strictMono hηx; rw [e.apply_symm_apply] at this; exact this
          have hαx : α < x := ((ht hxt).2.2 α).mp (hchain_mono hη_lt_ex.le (e x).property hαη)
          exact hαx.trans_le (hδlub.1 hxt)
        · exact (hchain_lim hδlim (e δ).property _).mpr
            ⟨(e α).val + 1, hδlim.add_one_lt (Subtype.coe_lt_coe.mpr
                (e.strictMono hα)), hsucc_mem α⟩
    · let step (ξ : Ω₁) : Ω₁ := succΩ₁ (max ξ (boundO (chain (e ξ).val)))
      have hstep_gt : ∀ ξ, ξ < step ξ := fun ξ ↦ (le_max_left _ _).trans_lt (lt_succΩ₁ _)
      let seq : ℕ → Ω₁ := Nat.rec (max α₀ (succΩ₁ γ₀)) fun _ cur ↦ step cur
      have hseq_strict : StrictMono seq := strictMono_nat_of_lt_succ fun n ↦ hstep_gt (seq n)
      obtain ⟨u, hu⟩ := exists_gt_of_countable_aleph_one (Set.countable_range seq)
      let S_ub : Set Ω₁ := {x | ∀ n, seq n ≤ x}
      have hSub_ne : S_ub.Nonempty := ⟨u, fun n ↦ (hu (seq n) ⟨n, rfl⟩).le⟩
      let δ : Ω₁ := WellFounded.min wellFounded_lt S_ub hSub_ne
      have hδ_ub : ∀ n, seq n ≤ δ := WellFounded.min_mem wellFounded_lt S_ub hSub_ne
      have hδ_lt : ∀ η < δ, ∃ n, η < seq n := fun η hη ↦ by
        by_contra! hle; exact WellFounded.not_lt_min wellFounded_lt S_ub hle hη
      have hδlim : Order.IsSuccLimit (e δ).val := by
        refine ⟨not_isMin_of_lt (Subtype.coe_lt_coe.mpr
            (e.strictMono ((hseq_strict Nat.zero_lt_one).trans_le (hδ_ub 1)))),
          Order.isSuccPrelimit_iff_succ_lt.mpr fun γ hγδ ↦ ?_⟩
        let γ' : Ω₁ := e.symm ⟨γ, hγδ.trans (e δ).property⟩
        have hγ'lt : γ' < δ := by
          rw [← e.lt_iff_lt, e.apply_symm_apply]; exact Subtype.mk_lt_mk.mpr hγδ
        obtain ⟨n, hn⟩ := hδ_lt γ' hγ'lt
        have hγ_lt : γ < (e (seq n)).val := by
          have := e.strictMono hn; rw [e.apply_symm_apply] at this; exact this
        have hseq_lt : seq n < δ := (hseq_strict (Nat.lt_succ_self n)).trans_le (hδ_ub (n + 1))
        exact (Order.succ_le_of_lt hγ_lt).trans_lt (Subtype.coe_lt_coe.mpr (e.strictMono hseq_lt))
      have hγ₀δ : γ₀ < δ :=
        ((lt_succΩ₁ γ₀).trans_le (le_max_right α₀ (succΩ₁ γ₀))).trans_le (hδ_ub 0)
      refine ⟨δ, ⟨hδlim, hγ₀δ, fun α ↦ ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩⟩,
        (le_max_left α₀ (succΩ₁ γ₀)).trans (hδ_ub 0)⟩
      · obtain ⟨η, hηδ, hαη⟩ := (hchain_lim hδlim (e δ).property _).mp hα
        let η' : Ω₁ := e.symm ⟨η, hηδ.trans (e δ).property⟩
        have hη'lt : η' < δ := by
          rw [← e.lt_iff_lt, e.apply_symm_apply]; exact Subtype.mk_lt_mk.mpr hηδ
        obtain ⟨n, hn⟩ := hδ_lt η' hη'lt
        have hη_lt : η < (e (seq n)).val := by
          have := e.strictMono hn; rw [e.apply_symm_apply] at this; exact this
        have hα_in : Sum.inr α ∈ chain (e (seq n)).val :=
            hchain_mono hη_lt.le (e (seq n)).property hαη
        have hα_lt_step : α < step (seq n) :=
          (hboundO _ α hα_in).trans ((le_max_right _ _).trans_lt (lt_succΩ₁ _))
        exact hα_lt_step.trans_le (hδ_ub (n + 1))
      · exact (hchain_lim hδlim (e δ).property _).mpr
          ⟨(e α).val + 1, hδlim.add_one_lt (Subtype.coe_lt_coe.mpr (e.strictMono hα)), hsucc_mem α⟩
  obtain ⟨δ, ⟨hδS, hδA⟩, hδlim, hγ₀δ, hδ_iff⟩ := hSA hE_club
  have hIio_δ_ne : (Set.Iio δ : Set Ω₁).Nonempty := ⟨γ₀, hγ₀δ⟩
  have hIio_δ_cnt : (Set.Iio δ : Set Ω₁).Countable :=
    (countable_Iic_aleph_one δ).mono fun _ h ↦ Set.mem_Iic.mpr (le_of_lt (Set.mem_Iio.mp h))
  obtain ⟨en, hen⟩ := hIio_δ_cnt.exists_eq_range hIio_δ_ne
  have hen_lt : ∀ n : ℕ, en n < δ := fun n ↦ show en n ∈ Set.Iio δ from hen.symm ▸ ⟨n, rfl⟩
  let βseq : ℕ → Ω₁ := Nat.rec (en 0) fun n cur ↦ max cur (en (n + 1))
  have hβseq_lt : ∀ n, βseq n < δ := fun n ↦ by
    induction n with
    | zero => exact hen_lt 0
    | succ n ih => exact max_lt ih (hen_lt (n + 1))
  have hβseq_cof : ∀ α < δ, ∃ n, α ≤ βseq n := fun α hα ↦ by
    obtain ⟨n, hn⟩ : α ∈ Set.range en := hen ▸ hα
    cases n with
    | zero => exact ⟨0, le_of_eq hn.symm⟩
    | succ k => exact ⟨k + 1, hn ▸ le_max_right _ _⟩
  let Z := chain (e δ).val
  have hZ_closed : stepHull Z ≤ Z := hchain_closed_step (e δ).property
  have hp₁Z : Sum.inl p₁ ∈ Z := hchain_mono (zero_le (a := (e δ).val)) (e δ).property
    (hchain_zero.symm ▸ hle_closeHull baseW (Or.inl rfl))
  have htop_lt_δ : ∀ p : SealingCond 𝒜, Sum.inl p ∈ Z → p.top < δ := fun p hpZ ↦
    (hδ_iff p.top).mp (hZ_closed (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨p, hpZ⟩, trivial, rfl⟩)))))
  -- Recursively build a descending ω-chain `(q n, α n)` inside `Z`
  let nextStep (p : SealingCond 𝒜) (β : Ω₁) : SealingCond 𝒜 × Ω₁ :=
    if hf : p.f γ₀ = some A_sub then
      let β' := (hA_cof (max p.top (max β γ₀))).choose
      have hspec := (hA_cof (max p.top (max β γ₀))).choose_spec
      let p' := (p.extendWithMem hf hspec.2
        ((le_max_left _ _).trans_lt hspec.1)
        (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hspec.1)).val
      ((hstep_C p' β).choose, (hstep_C p' β).choose_spec.2.choose)
    else (p, β)
  have hnext_props : ∀ p β, Sum.inl p ∈ Z → β < δ → p.f γ₀ = some A_sub →
      let res := nextStep p β
      res.1 ≤ p ∧ Sum.inl res.1 ∈ Z ∧ res.1.f γ₀ = some A_sub ∧
      β < res.1.top ∧ β ≤ res.2 ∧ res.2 < δ ∧ res.1 ∈ C (e res.2) := by
    intro p β hpZ hβδ hf
    dsimp only [nextStep]
    simp only [hf, ↓reduceDIte]
    have hβZ : Sum.inr β ∈ Z := (hδ_iff β).mpr hβδ
    have hspec := (hA_cof (max p.top (max β γ₀))).choose_spec
    let ext := p.extendWithMem hf hspec.2
      ((le_max_left _ _).trans_lt hspec.1)
      (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hspec.1)
    have hp'Z : Sum.inl ext.val ∈ Z := by
      have hmem : Sum.inl ext.val ∈ stepHull Z := Or.inl (Or.inr
        ⟨(⟨p, hpZ⟩, ⟨β, hβZ⟩), trivial, by simp [ext, hf]⟩)
      exact hZ_closed hmem
    let hCspec := (hstep_C ext.val β).choose_spec
    let q := (hstep_C ext.val β).choose
    let α := hCspec.2.choose
    have hqZ : Sum.inl q ∈ Z := hZ_closed (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      ⟨(⟨ext.val, hp'Z⟩, ⟨β, hβZ⟩), trivial, rfl⟩))))))
    have hαZ : Sum.inr α ∈ Z := hZ_closed (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      ⟨(⟨ext.val, hp'Z⟩, ⟨β, hβZ⟩), trivial, rfl⟩)))))
    have hqp : q ≤ p := hCspec.1.trans ext.property.1
    have hβtop : β < q.top :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hspec.1).trans_le
        (ext.property.2.1 ▸ hCspec.1.1)
    exact ⟨hqp, hqZ, hqp.2.2 γ₀ A_sub hf, hβtop, hCspec.2.choose_spec.1,
      (hδ_iff α).mp hαZ, hCspec.2.choose_spec.2⟩
  let seqPair : ℕ → SealingCond 𝒜 × Ω₁ :=
    Nat.rec (nextStep p₁ (βseq 0)) fun n cur ↦ nextStep cur.1 (βseq (n + 1))
  have hseq_prop : ∀ n,
      (seqPair n).1 ≤ p₁ ∧ Sum.inl (seqPair n).1 ∈ Z ∧ (seqPair n).1.f γ₀ = some A_sub ∧
      βseq n < (seqPair n).1.top ∧ βseq n ≤ (seqPair n).2 ∧ (seqPair n).2 < δ ∧
      (seqPair n).1 ∈ C (e (seqPair n).2) := by
    intro n
    induction n with
    | zero => exact hnext_props p₁ (βseq 0) hp₁Z (hβseq_lt 0) hp₁_f
    | succ n ih =>
      have h := hnext_props (seqPair n).1 (βseq (n + 1)) ih.2.1 (hβseq_lt (n + 1)) ih.2.2.1
      exact ⟨h.1.trans ih.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  have hseq_anti : ∀ m n, m ≤ n → (seqPair n).1 ≤ (seqPair m).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih =>
      have hstep := hnext_props (seqPair k).1 (βseq (k + 1)) (hseq_prop k).2.1
        (hβseq_lt (k + 1)) (hseq_prop k).2.2.1
      exact hstep.1.trans ih
  let lim := SealingCond.chainLimit (fun n ↦ (seqPair n).1) hseq_anti
    (hseq_prop 0).2.2.1 hγ₀δ hδA (fun n ↦ htop_lt_δ _ (hseq_prop n).2.1)
    (fun α hα ↦ let ⟨n, hn⟩ := hβseq_cof α hα; ⟨n, hn.trans_lt (hseq_prop n).2.2.2.1⟩)
  have hdense_δ : IsDenseBelow lim.val (C (e δ)) := by
    refine hC.2.2 (e δ) hδlim lim.val fun β hβδ ↦ isDenseBelow_iff.mpr fun r hr ↦ ?_
    have hβ'δ : e.symm β < δ := by
      rw [← e.lt_iff_lt, e.apply_symm_apply]; exact hβδ
    obtain ⟨n, hn⟩ := hβseq_cof (e.symm β) hβ'δ
    have hβ_le : β ≤ e (seqPair n).2 := by
      have := e.monotone (hn.trans (hseq_prop n).2.2.2.2.1)
      simpa using this
    exact ⟨r, le_rfl, Set.mem_iUnion₂.mpr ⟨e (seqPair n).2,
      ⟨hβ_le, e.strictMono (hseq_prop n).2.2.2.2.2.1⟩,
      hC.1 _ (hr.trans (lim.property n)) (hseq_prop n).2.2.2.2.2.2⟩⟩
  obtain ⟨r, hr_lim, hrC⟩ := isDenseBelow_iff.mp hdense_δ lim.val le_rfl
  exact ⟨r, hr_lim.trans ((lim.property 0).trans ((hseq_prop 0).1.trans hp₁_le)), e δ, hδS, hrC⟩

/-- **Foreman–Magidor–Shelah $\mathrm{NS}_{\omega_1}$-Saturation Theorem under `MM`**
(Foreman–Magidor–Shelah 1988, Theorem 4): in ZFC (formalized under standard Lean axioms),
`Forcing.MartinsMaximum` implies
`Order.IsAlephTwoSaturatedNSOmegaOne`. -/
theorem MartinsMaximum.isAlephTwoSaturatedNSOmegaOne_of_mm (hmm : MartinsMaximum.{u}) :
    Order.IsAlephTwoSaturatedNSOmegaOne.{u} := by
  classical
  rw [Order.isAlephTwoSaturatedNSOmegaOne_iff_le_aleph_one]
  intro 𝒜₀ hstat₀ hpair₀
  let Ω₁ := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
  have : Nonempty Ω₁ := ⟨zeroΩ₁⟩
  let fam : Set (Set (Set Ω₁)) :=
    {ℬ | 𝒜₀ ⊆ ℬ ∧ (∀ S ∈ ℬ, IsStationary S) ∧ ℬ.Pairwise fun S T ↦ ¬ IsStationary (S ∩ T)}
  have h𝒜₀_mem : 𝒜₀ ∈ fam := ⟨Set.Subset.rfl, hstat₀, hpair₀⟩
  obtain ⟨𝒜, -, h𝒜_max⟩ := zorn_subset_nonempty fam (fun c hcfam hchain hne ↦ by
    obtain ⟨B₀, hB₀c⟩ := hne
    refine ⟨⋃₀ c, ⟨(hcfam hB₀c).1.trans (Set.subset_sUnion_of_mem hB₀c),
      fun S ⟨B, hBc, hSB⟩ ↦ (hcfam hBc).2.1 S hSB,
      fun S ⟨B₁, hB₁c, hSB₁⟩ T ⟨B₂, hB₂c, hTB₂⟩ hneST ↦ ?_⟩,
      fun _ ↦ Set.subset_sUnion_of_mem⟩
    rcases eq_or_ne B₁ B₂ with rfl | hneB
    · exact (hcfam hB₁c).2.2 hSB₁ hTB₂ hneST
    · rcases hchain hB₁c hB₂c hneB with h12 | h21
      · exact (hcfam hB₂c).2.2 (h12 hSB₁) hTB₂ hneST
      · exact (hcfam hB₁c).2.2 hSB₁ (h21 hTB₂) hneST) 𝒜₀ h𝒜₀_mem
  have h𝒜_mem : 𝒜 ∈ fam := h𝒜_max.prop
  have hmax_meet : ∀ S : Set Ω₁, IsStationary S → ∃ A ∈ 𝒜, IsStationary (S ∩ A) := by
    intro S hS
    by_contra! hnone
    have hS_notMem : S ∉ 𝒜 := fun hS𝒜 ↦ by
      have h := hnone S hS𝒜
      rw [Set.inter_self] at h
      exact h hS
    have hins : insert S 𝒜 ∈ fam := by
      refine ⟨h𝒜_mem.1.trans (Set.subset_insert S 𝒜), ?_, ?_⟩
      · rintro T (rfl | hT𝒜)
        · exact hS
        · exact h𝒜_mem.2.1 T hT𝒜
      · intro T₁ hT₁ T₂ hT₂ hne
        rcases hT₁ with rfl | hT₁𝒜 <;> rcases hT₂ with rfl | hT₂𝒜
        · exact False.elim (hne rfl)
        · exact hnone T₂ hT₂𝒜
        · rw [Set.inter_comm]; exact hnone T₁ hT₁𝒜
        · exact h𝒜_mem.2.2 hT₁𝒜 hT₂𝒜 hne
    have hEq : 𝒜 = insert S 𝒜 :=
      Set.Subset.antisymm (Set.subset_insert S 𝒜) (h𝒜_max.le_of_ge hins (Set.subset_insert S 𝒜))
    exact hS_notMem (hEq ▸ Set.mem_insert S 𝒜)
  have h𝒜_ne : 𝒜.Nonempty := by
    obtain ⟨A, hA𝒜, _⟩ := hmax_meet Set.univ
      (IsClub.univ.isStationary Order.cof_aleph_one_ord_toType_ne_aleph0)
    exact ⟨A, hA𝒜⟩
  have hpres : PreservesStationaryOmegaOne (SealingCond 𝒜) :=
    preservesStationaryOmegaOne_sealingCond hmax_meet
  let D (α : Ω₁) : Set (SealingCond 𝒜) := {p | ∃ β ∈ p.s, α ≤ β}
  let 𝒟 : Set (Set (SealingCond 𝒜)) := Set.range D
  have hdense : ∀ E ∈ 𝒟, IsDense E := by
    rintro _ ⟨α, rfl⟩
    refine isDense_iff.mpr fun p ↦ ?_
    obtain ⟨A₀, hA₀⟩ := h𝒜_ne
    let addRes := p.addToFun ⟨A₀, hA₀⟩
    let γ := addRes.1
    let p₁ := addRes.2.val
    have hA₀_stat : IsStationary A₀ := h𝒜_mem.2.1 A₀ hA₀
    let bound := succΩ₁ (max p₁.top (max α γ))
    obtain ⟨β, hβA₀, hβge⟩ := hA₀_stat ⟨DirSupClosed.Ici bound, IsCofinal.Ici bound⟩
    have hptop : p₁.top < β :=
      ((le_max_left _ _).trans_lt (lt_succΩ₁ _)).trans_le hβge
    have hγβ : γ < β :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans_lt (lt_succΩ₁ _)).trans_le hβge
    have hαβ : α ≤ β :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (lt_succΩ₁ _).le).trans hβge
    let ext := p₁.extendWithMem addRes.2.property.2 hβA₀ hptop hγβ
    exact ⟨ext.val, ext.property.1.trans addRes.2.property.1, β, ext.property.2.2, hαβ⟩
  have hcard : #𝒟 ≤ Cardinal.aleph 1 := by
    calc #𝒟 ≤ #Ω₁ := Cardinal.mk_range_le
      _ = Cardinal.aleph 1 := Cardinal.mk_ord_toType _
  obtain ⟨G, hG⟩ := hmm (SealingCond 𝒜) 𝒟 hdense hcard
  let C_G : Set Ω₁ := ⋃ p ∈ (G : Set (SealingCond 𝒜)), p.s
  have hCG_club : IsClub C_G := by
    refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun {t} ht htne {δ} hδlub ↦ ?_, fun α ↦ ?_⟩
    · obtain ⟨p, ⟨β, hβs, hδβ⟩, hpG⟩ := (Order.PFilter.isGeneric_iff.mp hG) (D δ) ⟨δ, rfl⟩
      have htsub : t ⊆ p.s := fun x hxt ↦ by
        obtain ⟨q, hqG, hxq⟩ := Set.mem_iUnion₂.mp (ht hxt)
        obtain ⟨r, _, hrp, hrq⟩ := G.directed p hpG q hqG
        have hxle : x ≤ p.top := ((hδlub.1 hxt).trans hδβ).trans (p.subset_Iic hβs)
        have hxr : x ∈ r.s := (hrq.2.1 x (q.subset_Iic hxq)).mpr hxq
        exact (hrp.2.1 x hxle).mp hxr
      exact Set.mem_iUnion₂.mpr ⟨p, hpG,
        (dirSupClosed_iff_of_linearOrder.mp p.closed) htsub htne hδlub⟩
    · obtain ⟨p, ⟨β, hβs, hαβ⟩, hpG⟩ := (Order.PFilter.isGeneric_iff.mp hG) (D α) ⟨α, rfl⟩
      exact ⟨β, Set.mem_iUnion₂.mpr ⟨p, hpG, hβs⟩, hαβ⟩
  let g_val (ξ : Ω₁) : Option 𝒜 :=
    if h : ∃ p ∈ (G : Set (SealingCond 𝒜)), (p.f ξ).isSome then h.choose.f ξ else none
  have hg_compat : ∀ p ∈ (G : Set (SealingCond 𝒜)), ∀ ξ A,
      p.f ξ = some A → g_val ξ = some A := by
    intro p hpG ξ A hA
    have hex : ∃ q ∈ (G : Set (SealingCond 𝒜)), (q.f ξ).isSome := ⟨p, hpG, by simp [hA]⟩
    let q := hex.choose
    have hqG : q ∈ G := hex.choose_spec.1
    have hqsome : (q.f ξ).isSome := hex.choose_spec.2
    obtain ⟨r, _, hrp, hrq⟩ := G.directed p hpG q hqG
    cases hqf : q.f ξ with
    | none => simp [hqf] at hqsome
    | some B =>
      have hEq : B = A := Option.some.inj ((hrq.2.2 ξ B hqf).symm.trans (hrp.2.2 ξ A hA))
      dsimp only [g_val]
      simp only [hex, ↓reduceDIte]
      exact hqf.trans (congrArg some hEq)
  have h𝒜_sub_range : ∀ B : 𝒜, ∃ ξ : Ω₁, g_val ξ = some B := by
    intro B
    have hBC : IsStationary (B.val ∩ C_G) := fun D hD ↦ by
      rw [Set.inter_assoc]
      exact h𝒜_mem.2.1 B.val B.property (hCG_club.inter Order.cof_aleph_one_ord_toType_ne_aleph0 hD)
    have hex : ∀ α ∈ B.val ∩ C_G, ∃ ξ < α, ∃ A : 𝒜, g_val ξ = some A ∧ α ∈ A.val := by
      intro α ⟨_, hαC⟩
      obtain ⟨p, hpG, hαp⟩ := Set.mem_iUnion₂.mp hαC
      obtain ⟨ξ, hξα, A, hA, hαA⟩ := p.mem_diag α hαp
      exact ⟨ξ, hξα, A, hg_compat p hpG ξ A hA, hαA⟩
    let reg : Ω₁ → Ω₁ := fun α ↦ if h : α ∈ B.val ∩ C_G then (hex α h).choose else α
    have hreg : Set.IsRegressiveOn reg (B.val ∩ C_G) := fun α hα ↦ by
      simp only [reg, hα, ↓reduceDIte]; exact (hex α hα).choose_spec.1
    obtain ⟨ξ₀, hξ₀_stat⟩ := exists_isStationary_fiber_of_isRegressiveOn_aleph_one hBC hreg
    obtain ⟨α₀, ⟨hα₀BC, hreg₀⟩, -⟩ := hξ₀_stat IsClub.univ
    have hspec₀ := (hex α₀ hα₀BC).choose_spec
    have hξ₀_eq : (hex α₀ hα₀BC).choose = ξ₀ := by
      simpa only [reg, hα₀BC, ↓reduceDIte] using hreg₀
    obtain ⟨A, hA_val, _⟩ := hspec₀.2
    rw [hξ₀_eq] at hA_val
    have hBA_stat : IsStationary (B.val ∩ A.val) := by
      refine hξ₀_stat.mono fun α ⟨hαBC, hregα⟩ ↦ ⟨hαBC.1, ?_⟩
      have hspecα := (hex α hαBC).choose_spec
      have hξα_eq : (hex α hαBC).choose = ξ₀ := by
        simpa only [reg, hαBC, ↓reduceDIte] using hregα
      obtain ⟨A', hA'_val, hαA'⟩ := hspecα.2
      rw [hξα_eq] at hA'_val
      have hEq : A' = A := Option.some.inj (hA'_val.symm.trans hA_val)
      exact hEq ▸ hαA'
    have hBA_eq : B = A := by
      by_contra hne
      exact h𝒜_mem.2.2 B.property A.property (fun h ↦ hne (Subtype.ext h)) hBA_stat
    exact ⟨ξ₀, hBA_eq ▸ hA_val⟩
  let φ : 𝒜 → Ω₁ := fun B ↦ (h𝒜_sub_range B).choose
  have hφ_inj : Function.Injective φ := fun B₁ B₂ hEq ↦ by
    have h₁ := (h𝒜_sub_range B₁).choose_spec
    have h₂ := (h𝒜_sub_range B₂).choose_spec
    change g_val (φ B₁) = some B₁ at h₁
    change g_val (φ B₂) = some B₂ at h₂
    rw [hEq] at h₁
    exact Option.some.inj (h₁.symm.trans h₂)
  calc #𝒜₀ ≤ #𝒜 := Cardinal.mk_le_mk_of_subset h𝒜_mem.1
    _ ≤ #Ω₁ := Cardinal.mk_le_of_injective hφ_inj
    _ = Cardinal.aleph 1 := Cardinal.mk_ord_toType _

end SealingForcing

end Forcing

module

public import PaperLib.Order.Frame.Point
public import PaperLib.Order.Frame.Regular
public import Mathlib.Order.PrimeIdeal

/-!
# Compact Regular Frames and Localic Dualities

Develops compact frames `Order.IsCompactFrame`, closure properties of regular elements
`Order.IsRegularElement`, spatiality and compact Hausdorff spectra `Locale.PT L` for compact
regular frames, and the full subcategories and dual equivalences `Locale.SobCat ≌ Locale.SFrmCatᵒᵖ`,
`Locale.KSobCat ≌ Locale.KSFrmCatᵒᵖ`, and `CompHaus ≌ Locale.KRFrmCatᵒᵖ`.

## Main declarations

- `Order.IsCompactFrame`, `Order.isCompactFrame_iff_exists_finset_sup_eq_top`,
  `TopologicalSpace.Opens.isCompactFrame_iff_compactSpace`: compact frames, finite-subcover
  characterization, and topological correspondence.
- `Order.IsRegularElement`, `Order.IsRegularElement.inf`, `Order.isRegularElement_sSup`:
  regular elements and their closure under finite meets and arbitrary joins.
- `Order.Ideal.exists_isPrime_le_notMem`, `Order.IsCompactFrame.isSpatial_of_isRegularFrame`,
  `Locale.PT.t2Space_of_isRegularFrame`, `Locale.PT.compactSpace_of_isCompactFrame_of_isSpatial`:
  Zorn prime-ideal separation, spatiality of compact regular frames, and Hausdorff/compactness of
  localic spectra.
- `Locale.SobCat`, `Locale.KSobCat`, `Locale.SFrmCat`, `Locale.KSFrmCat`, `Locale.KRFrmCat`,
  `Locale.sobEquivSFrmOp`, `Locale.kSobEquivKSFrmOp`, `Locale.compHausEquivKRFrmOp`:
  sober/compact-sober/compact-Hausdorff and spatial/compact-spatial/compact-regular frame dual
  equivalences.

## References

* Nick Bezhanishvili, Jim de Groot, Yde Venema, *Coalgebraic Geometric Logic: Basic Theory*,
  arXiv:1903.08837 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace Order

/-! ### Compact frames and regular elements -/

/-- A frame `L` is *compact* if its top element `⊤` is compact (`IsCompactElement (⊤ : L)`). -/
class IsCompactFrame (L : Type*) [Order.Frame L] : Prop where
  /-- The top element `⊤` is compact. -/
  isCompactElement_top : IsCompactElement (⊤ : L)

attribute [simp] IsCompactFrame.isCompactElement_top

/-- Unfolding characterization of `Order.IsCompactFrame` via `IsCompactElement (⊤ : L)`. -/
theorem isCompactFrame_iff {L : Type*} [Order.Frame L] :
    IsCompactFrame L ↔ IsCompactElement (⊤ : L) :=
  ⟨fun h ↦ h.isCompactElement_top, fun h ↦ ⟨h⟩⟩

/-- Finite-subcover characterization of `Order.IsCompactFrame`: every cover `sSup S = ⊤` admits a
finite subcover `F ⊆ S` with `F.sup id = ⊤`. -/
theorem isCompactFrame_iff_exists_finset_sup_eq_top {L : Type*} [Order.Frame L] :
    IsCompactFrame L ↔
      ∀ S : Set L, sSup S = ⊤ → ∃ F : Finset L, (F : Set L) ⊆ S ∧ F.sup id = ⊤ := by
  rw [isCompactFrame_iff]
  refine ⟨fun htop S hS ↦ ?_, fun hcov D u hne hdir hlub hu ↦ ?_⟩
  · classical
    let D : Set L := {x : L | ∃ F : Finset L, (F : Set L) ⊆ S ∧ x = F.sup id}
    have hD_ne : D.Nonempty := ⟨⊥, ∅, by simp, by simp⟩
    have hD_dir : DirectedOn (· ≤ ·) D := by
      rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
      refine ⟨(F₁ ∪ F₂).sup id, ⟨F₁ ∪ F₂, ?_, rfl⟩,
        Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩
      rw [Finset.coe_union]; exact Set.union_subset hF₁ hF₂
    have hD_top : ⊤ ≤ sSup D := by
      rw [← hS]
      refine sSup_le fun s hs ↦ ?_
      exact le_sSup ⟨{s}, by simpa using hs, by simp⟩
    obtain ⟨_, ⟨F, hF, rfl⟩, htop_le⟩ := htop D (sSup D) hD_ne hD_dir (isLUB_sSup D) hD_top
    exact ⟨F, hF, top_unique htop_le⟩
  · have hSu : sSup D = ⊤ := top_unique (hlub.sSup_eq ▸ hu)
    obtain ⟨F, hFD, hFtop⟩ := hcov D hSu
    classical
    have hex : ∀ G : Finset L, (G : Set L) ⊆ D → ∃ d ∈ D, G.sup id ≤ d := by
      intro G
      induction G using Finset.induction_on with
      | empty => intro _; obtain ⟨d, hd⟩ := hne; exact ⟨d, hd, by simp⟩
      | insert a G _ ih =>
        intro hG
        obtain ⟨d₀, hd₀, hGd⟩ := ih ((Finset.coe_subset.mpr (Finset.subset_insert a G)).trans hG)
        obtain ⟨d, hd, had, hd₀d⟩ := hdir a (hG (Finset.mem_insert_self a G)) d₀ hd₀
        exact ⟨d, hd, by rw [Finset.sup_insert, id_eq]; exact sup_le had (hGd.trans hd₀d)⟩
    obtain ⟨d, hd, hFd⟩ := hex F hFD
    exact ⟨d, hd, hFtop ▸ hFd⟩

/-- Finite-subset-cover form of `Order.IsCompactFrame`. -/
theorem isCompactFrame_iff_exists_finite_sSup_eq_top {L : Type*} [Order.Frame L] :
    IsCompactFrame L ↔
      ∀ S : Set L, sSup S = ⊤ → ∃ S' : Set L, S' ⊆ S ∧ S'.Finite ∧ sSup S' = ⊤ := by
  rw [isCompactFrame_iff_exists_finset_sup_eq_top]
  refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
  · obtain ⟨F, hFS, hFtop⟩ := h S hS
    refine ⟨(F : Set L), hFS, F.finite_toSet, ?_⟩
    simpa [Finset.sup_id_eq_sSup] using hFtop
  · obtain ⟨S', hS'S, hfin, hS'top⟩ := h S hS
    refine ⟨hfin.toFinset, fun x hx ↦ hS'S (hfin.mem_toFinset.mp hx), ?_⟩
    simpa [Finset.sup_id_eq_sSup, hfin.coe_toFinset] using hS'top

/-- Every coherent frame is a compact frame. -/
instance IsCoherentFrame.toIsCompactFrame {L : Type*} [Order.Frame L] [IsCoherentFrame L] :
    IsCompactFrame L :=
  ⟨IsCoherentFrame.isCompactElement_top⟩

/-- Compactness of a frame is invariant under order isomorphisms. -/
theorem IsCompactFrame.of_orderIso {L M : Type*} [Order.Frame L] [Order.Frame M]
    (e : L ≃o M) [IsCompactFrame L] : IsCompactFrame M := by
  rw [isCompactFrame_iff_exists_finset_sup_eq_top]
  intro S hS
  have hpre : sSup (e.symm '' S) = ⊤ := by
    rw [← map_sSup e.symm, hS, map_top]
  obtain ⟨F, hFS, hFtop⟩ := isCompactFrame_iff_exists_finset_sup_eq_top.mp inferInstance _ hpre
  classical
  refine ⟨F.image e, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨s, hs, hsx⟩ := hFS hxF
    rwa [← hsx, e.apply_symm_apply]
  · rw [Finset.sup_image]
    have hcomp : F.sup (e ∘ id) = e (F.sup id) := (map_finset_sup e F id).symm
    change F.sup (e ∘ id) = ⊤
    rw [hcomp, hFtop, map_top]

/-- Positive `[Nontrivial]` witness: `Bool` is a compact frame. -/
theorem isCompactFrame_bool : IsCompactFrame Bool := ⟨.of_wellFoundedGT ⊤⟩

/-- Positive `[Nontrivial]` witness: `Fin 3` is a compact frame. -/
theorem isCompactFrame_fin_three : IsCompactFrame (Fin 3) := inferInstance

/-- Negative `[Nontrivial]` witness: `Set ℕ` is not a compact frame. -/
theorem not_isCompactFrame_set_nat : ¬ IsCompactFrame (Set ℕ) := fun h ↦ by
  let _ := h
  have htop : IsCompactElement (⊤ : Set ℕ) := IsCompactFrame.isCompactElement_top
  let D : Set (Set ℕ) := Set.range fun n : ℕ ↦ {m : ℕ | m < n}
  have hne : D.Nonempty := ⟨{m : ℕ | m < 0}, 0, rfl⟩
  have hdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
    exact ⟨{m : ℕ | m < max n₁ n₂}, ⟨max n₁ n₂, rfl⟩,
      fun _ hm ↦ lt_of_lt_of_le hm (le_max_left n₁ n₂),
      fun _ hm ↦ lt_of_lt_of_le hm (le_max_right n₁ n₂)⟩
  have hsup : ⊤ ≤ sSup D := fun m _ ↦ Set.mem_sUnion.mpr ⟨_, ⟨m + 1, rfl⟩, Nat.lt_succ_self m⟩
  obtain ⟨_, ⟨n, rfl⟩, hle⟩ := htop D (sSup D) hne hdir (isLUB_sSup D) hsup
  exact lt_irrefl n (hle (Set.mem_univ n))

end Order

namespace TopologicalSpace.Opens

/-- The open-set frame `TopologicalSpace.Opens X` is a compact frame if and only if `X` is a
compact space. -/
theorem isCompactFrame_iff_compactSpace {X : Type*} [TopologicalSpace X] :
    Order.IsCompactFrame (Opens X) ↔ CompactSpace X := by
  rw [Order.isCompactFrame_iff_exists_finset_sup_eq_top, ← isCompact_univ_iff,
    isCompact_iff_finite_subcover]
  refine ⟨fun h ι U hUo hUcov ↦ ?_, fun h S hS ↦ ?_⟩
  · let S : Set (Opens X) := Set.range fun i ↦ ⟨U i, hUo i⟩
    have hS : sSup S = ⊤ := Opens.ext (Set.eq_univ_iff_forall.mpr fun x ↦ by
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hUcov (Set.mem_univ x))
      exact Opens.mem_sSup.mpr ⟨⟨U i, hUo i⟩, ⟨i, rfl⟩, hxi⟩)
    obtain ⟨F, hFS, hFtop⟩ := h S hS
    classical
    have hpre : ∀ V ∈ F, ∃ i : ι, (⟨U i, hUo i⟩ : Opens X) = V := fun V hV ↦ hFS hV
    choose idx hidx using fun V : F ↦ hpre V.val V.property
    refine ⟨Finset.univ.image idx, fun x _ ↦ ?_⟩
    have hxF : x ∈ sSup (F : Set (Opens X)) := by
      rw [← Finset.sup_id_eq_sSup, hFtop]
      exact Opens.mem_top x
    obtain ⟨V, hVF, hxV⟩ := Opens.mem_sSup.mp hxF
    exact Set.mem_iUnion.mpr ⟨idx ⟨V, hVF⟩, Set.mem_iUnion.mpr
      ⟨Finset.mem_image_of_mem idx (Finset.mem_univ _), by
        change x ∈ (⟨U (idx ⟨V, hVF⟩), hUo (idx ⟨V, hVF⟩)⟩ : Opens X)
        rw [hidx ⟨V, hVF⟩]
        exact hxV⟩⟩
  · have hS_open : ∀ V : S, IsOpen (V.val : Set X) := fun V ↦ V.val.isOpen
    have hS_cov : Set.univ ⊆ ⋃ V : S, (V.val : Set X) := fun x _ ↦ by
      have hx : x ∈ sSup S := hS ▸ Opens.mem_top x
      obtain ⟨V, hVS, hxV⟩ := Opens.mem_sSup.mp hx
      exact Set.mem_iUnion.mpr ⟨⟨V, hVS⟩, hxV⟩
    obtain ⟨t, ht⟩ := h (fun V : S ↦ (V.val : Set X)) hS_open hS_cov
    classical
    refine ⟨t.image Subtype.val, ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
    · rintro _ hmem; obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hmem; exact V.property
    · obtain ⟨V, hVt, hxV⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      rw [Finset.sup_id_eq_sSup, Opens.mem_sSup]
      exact ⟨V.val, Finset.mem_image_of_mem Subtype.val hVt, hxV⟩

end TopologicalSpace.Opens

namespace Order

section RegularElements

variable {L : Type*} [Order.Frame L]

/-- Binary meets preserve `Order.RatherBelow`. -/
theorem RatherBelow.inf {a₁ b₁ a₂ b₂ : L} (h₁ : RatherBelow a₁ b₁) (h₂ : RatherBelow a₂ b₂) :
    RatherBelow (a₁ ⊓ a₂) (b₁ ⊓ b₂) :=
  (h₁.mono inf_le_left le_rfl).inf_right (h₂.mono inf_le_right le_rfl)

/-- Binary joins preserve `Order.RatherBelow`. -/
theorem RatherBelow.sup {a₁ b₁ a₂ b₂ : L} (h₁ : RatherBelow a₁ b₁) (h₂ : RatherBelow a₂ b₂) :
    RatherBelow (a₁ ⊔ a₂) (b₁ ⊔ b₂) :=
  (h₁.mono le_rfl le_sup_left).sup_left (h₂.mono le_rfl le_sup_right)

/-- Pseudocomplementation reverses `Order.RatherBelow`: `a ≺ b → bᶜ ≺ aᶜ`. -/
theorem RatherBelow.compl {a b : L} (h : RatherBelow a b) : RatherBelow bᶜ aᶜ := by
  rw [ratherBelow_iff] at h ⊢
  rw [sup_comm]
  exact top_unique (h ▸ sup_le_sup le_rfl _root_.le_compl_compl)

/-- The set `{x : L | RatherBelow x a}` is nonempty. -/
theorem nonempty_ratherBelow (a : L) : {x : L | RatherBelow x a}.Nonempty :=
  ⟨⊥, bot_ratherBelow a⟩

/-- The set `{x : L | RatherBelow x a}` is upward-directed. -/
theorem directedOn_ratherBelow (a : L) : DirectedOn (· ≤ ·) {x : L | RatherBelow x a} :=
  fun _ hx _ hy ↦ ⟨_, hx.sup_left hy, le_sup_left, le_sup_right⟩

/-- An element `a : L` of a frame is *regular* if `a = sSup {b : L | RatherBelow b a}`. -/
def IsRegularElement (a : L) : Prop :=
  a = sSup {b : L | RatherBelow b a}

/-- Unfolding equation for `Order.IsRegularElement`. -/
theorem isRegularElement_def (a : L) :
    IsRegularElement a = (a = sSup {b : L | RatherBelow b a}) := rfl

/-- Equivalence characterization of `Order.IsRegularElement`. -/
theorem isRegularElement_iff {a : L} :
    IsRegularElement a ↔ a = sSup {b : L | RatherBelow b a} := Iff.rfl

/-- A frame `L` is regular if and only if every element `a : L` is a regular element. -/
theorem isRegularFrame_iff_forall_isRegularElement :
    IsRegularFrame L ↔ ∀ a : L, IsRegularElement a :=
  isRegularFrame_iff

/-- Every element of a regular frame is a regular element. -/
theorem IsRegularFrame.isRegularElement [IsRegularFrame L] (a : L) : IsRegularElement a :=
  IsRegularFrame.eq_sSup_ratherBelow a

/-- `⊤` is a regular element in every frame. -/
@[simp] theorem isRegularElement_top : IsRegularElement (⊤ : L) :=
  le_antisymm (le_sSup (ratherBelow_top ⊤)) (sSup_le fun _ h ↦ h.le)

/-- `⊥` is a regular element in every frame. -/
@[simp] theorem isRegularElement_bot : IsRegularElement (⊥ : L) :=
  le_antisymm bot_le (sSup_le fun _ h ↦ h.le)

/-- Finite meets of regular elements are regular. -/
theorem IsRegularElement.inf {a b : L} (ha : IsRegularElement a) (hb : IsRegularElement b) :
    IsRegularElement (a ⊓ b) := by
  refine le_antisymm ?_ (sSup_le fun _ h ↦ h.le)
  conv_lhs => rw [ha, hb]
  rw [sSup_inf_eq]
  refine iSup₂_le fun c hc ↦ ?_
  rw [inf_sSup_eq]
  refine iSup₂_le fun d hd ↦ ?_
  exact le_sSup (hc.inf hd)

/-- Indexed finite meets of regular elements are regular. -/
theorem IsRegularElement.finset_inf {α : Type*} (s : Finset α) {f : α → L}
    (hf : ∀ x ∈ s, IsRegularElement (f x)) : IsRegularElement (s.inf f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.inf_insert]
    exact (hf a (Finset.mem_insert_self a s)).inf
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Arbitrary joins of regular elements are regular. -/
theorem isRegularElement_sSup {S : Set L} (hS : ∀ a ∈ S, IsRegularElement a) :
    IsRegularElement (sSup S) := by
  refine le_antisymm (sSup_le fun a ha ↦ ?_) (sSup_le fun _ h ↦ h.le)
  conv_lhs => rw [hS a ha]
  exact sSup_le fun c hc ↦ le_sSup (hc.mono le_rfl (le_sSup ha))

/-- Arbitrary indexed joins of regular elements are regular. -/
theorem isRegularElement_iSup {ι : Sort*} {f : ι → L} (hf : ∀ i, IsRegularElement (f i)) :
    IsRegularElement (⨆ i, f i) :=
  isRegularElement_sSup fun _ ⟨i, hi⟩ ↦ hi ▸ hf i

end RegularElements

end Order

namespace FrameHom

/-- Every frame homomorphism preserves `Order.RatherBelow`. -/
theorem map_ratherBelow {L M : Type*} [Order.Frame L] [Order.Frame M] (f : FrameHom L M)
    {a b : L} (h : Order.RatherBelow a b) : Order.RatherBelow (f a) (f b) := by
  rw [Order.ratherBelow_iff_exists] at h ⊢
  obtain ⟨c, hac, hcb⟩ := h
  exact ⟨f c, by rw [← map_inf, hac, map_bot], by rw [← map_sup, hcb, map_top]⟩

end FrameHom

namespace Order

section PrimeSeparationAndSpatiality

/-- In a bounded distributive lattice `P`, any ideal `I` omitting `x` extends to a prime ideal `J`
omitting `x`. -/
theorem Ideal.exists_isPrime_le_notMem {P : Type*} [DistribLattice P] [BoundedOrder P]
    (I : Order.Ideal P) {x : P} (hx : x ∉ I) :
    ∃ J : Order.Ideal P, I ≤ J ∧ x ∉ J ∧ J.IsPrime := by
  let 𝒮 : Set (Order.Ideal P) := {J : Order.Ideal P | I ≤ J ∧ x ∉ J}
  have hchain : ∀ C ⊆ 𝒮, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ ub ∈ 𝒮, ∀ z ∈ C, z ≤ ub := by
    intro C hCS hC y hy
    refine ⟨{ carrier := ⋃ J ∈ C, (J : Set P)
              lower' := fun _ _ hle hy' ↦ by
                rcases Set.mem_iUnion₂.mp hy' with ⟨J, hJ, hyJ⟩
                exact Set.mem_iUnion₂.mpr ⟨J, hJ, J.lower hle hyJ⟩
              nonempty' := ⟨⊥, Set.mem_iUnion₂.mpr ⟨y, hy, y.bot_mem⟩⟩
              directed' := fun a ha b hb ↦ by
                rcases Set.mem_iUnion₂.mp ha with ⟨J₁, hJ₁, haJ⟩
                rcases Set.mem_iUnion₂.mp hb with ⟨J₂, hJ₂, hbJ⟩
                rcases hC.total hJ₁ hJ₂ with h12 | h21
                · exact ⟨a ⊔ b, Set.mem_iUnion₂.mpr
                    ⟨J₂, hJ₂, Order.Ideal.sup_mem (h12 haJ) hbJ⟩, le_sup_left, le_sup_right⟩
                · exact ⟨a ⊔ b, Set.mem_iUnion₂.mpr
                    ⟨J₁, hJ₁, Order.Ideal.sup_mem haJ (h21 hbJ)⟩, le_sup_left, le_sup_right⟩ },
      ⟨fun a ha ↦ Set.mem_iUnion₂.mpr ⟨y, hy, (hCS hy).1 ha⟩,
        by rintro hmem; rcases Set.mem_iUnion₂.mp hmem with ⟨J, hJ, hxJ⟩; exact (hCS hJ).2 hxJ⟩,
      fun J hJ a ha ↦ Set.mem_iUnion₂.mpr ⟨J, hJ, ha⟩⟩
  obtain ⟨J, hIJ, hJmax⟩ := zorn_le_nonempty₀ 𝒮 hchain I ⟨le_rfl, hx⟩
  have hJS : J ∈ 𝒮 := hJmax.prop
  have hproper : J.IsProper := Order.Ideal.isProper_of_notMem hJS.2
  refine ⟨J, hIJ, hJS.2, Order.Ideal.IsPrime.of_mem_or_mem fun {u v} huv ↦ ?_⟩
  by_contra hnot
  rcases not_or.mp hnot with ⟨hu, hv⟩
  have hu_mem : x ∈ J ⊔ Order.Ideal.principal u := by
    by_contra hxJ
    have hlt := Order.Ideal.lt_sup_principal_of_notMem hu
    exact hlt.ne (hJmax.eq_of_le ⟨hJS.1.trans le_sup_left, hxJ⟩ hlt.le)
  have hv_mem : x ∈ J ⊔ Order.Ideal.principal v := by
    by_contra hxJ
    have hlt := Order.Ideal.lt_sup_principal_of_notMem hv
    exact hlt.ne (hJmax.eq_of_le ⟨hJS.1.trans le_sup_left, hxJ⟩ hlt.le)
  rw [Order.Ideal.mem_sup] at hu_mem hv_mem
  obtain ⟨j₁, hj₁, u', hu', hxu⟩ := hu_mem
  obtain ⟨j₂, hj₂, v', hv', hxv⟩ := hv_mem
  have hj : j₁ ⊔ j₂ ∈ J := Order.Ideal.sup_mem hj₁ hj₂
  have hle₁ : x ≤ (j₁ ⊔ j₂) ⊔ u := hxu.trans (sup_le_sup le_sup_left hu')
  have hle₂ : x ≤ (j₁ ⊔ j₂) ⊔ v := hxv.trans (sup_le_sup le_sup_right hv')
  have hle : x ≤ (j₁ ⊔ j₂) ⊔ (u ⊓ v) := by rw [sup_inf_left]; exact le_inf hle₁ hle₂
  exact hJS.2 (J.lower hle (Order.Ideal.sup_mem hj huv))

/-- Every compact regular frame is spatial. -/
theorem IsCompactFrame.isSpatial_of_isRegularFrame {L : Type*} [Order.Frame L]
    [IsCompactFrame L] [IsRegularFrame L] : IsSpatial L := by
  rw [isSpatial_iff]
  intro a b hab
  have ha_reg : a = sSup {x : L | RatherBelow x a} := IsRegularFrame.eq_sSup_ratherBelow a
  have hex : ∃ x : L, RatherBelow x a ∧ ¬ x ≤ b := by
    by_contra hnot
    push Not at hnot
    exact hab (ha_reg.le.trans (sSup_le hnot))
  obtain ⟨x, hxa, hxb⟩ := hex
  have hnot_mem : x ∉ Order.Ideal.principal b := fun h ↦ hxb h
  obtain ⟨J, hIJ, hxJ, hJprime⟩ :=
    Order.Ideal.exists_isPrime_le_notMem (Order.Ideal.principal b) hnot_mem
  let F := hJprime.toPrimePair.F
  have hmem_F_iff : ∀ u : L, u ∈ F ↔ u ∉ J := fun u ↦ by
    rw [← SetLike.mem_coe, ← hJprime.toPrimePair.compl_I_eq_F]; rfl
  have hxF : x ∈ F := (hmem_F_iff x).mpr hxJ
  have hbF : b ∉ F := fun hb ↦ (hmem_F_iff b).mp hb (hIJ Order.Ideal.mem_principal_self)
  have hF_sup : ∀ u v : L, u ⊔ v ∈ F → u ∈ F ∨ v ∈ F := by
    intro u v huv
    simp only [hmem_F_iff] at huv ⊢
    by_contra hnot
    rcases not_or.mp hnot with ⟨hu, hv⟩
    exact huv (Order.Ideal.sup_mem (not_not.mp hu) (not_not.mp hv))
  let Q : Set L := {z : L | ∃ y ∈ F, RatherBelow y z}
  have hQ_cp : IsCompletelyPrimeFilter Q := by
    refine ⟨⟨x, hxF, ratherBelow_top x⟩, ?_, ?_, ?_, ?_⟩
    · rintro ⟨y, hyF, hybot⟩
      exact (hmem_F_iff y).mp hyF (J.lower hybot.le J.bot_mem)
    · rintro u v ⟨y₁, hy₁, hy₁u⟩ ⟨y₂, hy₂, hy₂v⟩
      exact ⟨y₁ ⊓ y₂, F.inf_mem hy₁ hy₂, hy₁u.inf hy₂v⟩
    · rintro u v ⟨y, hyF, hyu⟩ huv
      exact ⟨y, hyF, hyu.mono le_rfl huv⟩
    · intro S ⟨y, hyF, hyS⟩
      let T : Set L := {t : L | ∃ s ∈ S, RatherBelow t s}
      have hS_sub : sSup S ≤ sSup T := sSup_le fun s hs ↦ by
        rw [IsRegularFrame.eq_sSup_ratherBelow s]
        exact sSup_le fun t ht ↦ le_sSup ⟨s, hs, ht⟩
      have hcov : yᶜ ⊔ sSup T = ⊤ := top_unique ((hyS.symm.le).trans (sup_le_sup_left hS_sub _))
      obtain ⟨F_fin, hF_sub, hF_top⟩ := isCompactFrame_iff_exists_finset_sup_eq_top.mp inferInstance
        (insert yᶜ T) (by rw [sSup_insert, hcov])
      classical
      let F_T : Finset L := F_fin.filter (· ∈ T)
      have hFT_sub : (F_T : Set L) ⊆ T := fun t ht ↦ (Finset.mem_filter.mp ht).2
      have htop_le : (⊤ : L) ≤ yᶜ ⊔ F_T.sup id := by
        rw [← hF_top]
        refine Finset.sup_le fun u hu ↦ ?_
        rcases hF_sub hu with rfl | huT
        · exact le_sup_left
        · exact le_sup_of_le_right (Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hu, huT⟩))
      have hy_le : y ≤ F_T.sup id := by
        calc y = y ⊓ ⊤ := (inf_top_eq y).symm
          _ ≤ y ⊓ (yᶜ ⊔ F_T.sup id) := inf_le_inf_left y htop_le
          _ = (y ⊓ yᶜ) ⊔ (y ⊓ F_T.sup id) := inf_sup_left y yᶜ _
          _ = y ⊓ F_T.sup id := by rw [inf_compl_eq_bot, bot_sup_eq]
          _ ≤ F_T.sup id := inf_le_right
      have hFT_mem : F_T.sup id ∈ F := Order.PFilter.mem_of_le hy_le hyF
      have hex_fin : ∀ G : Finset L, G.sup id ∈ F → ∃ t ∈ G, t ∈ F := by
        intro G
        induction G using Finset.induction_on with
        | empty =>
          intro hbot
          exact False.elim ((hmem_F_iff ⊥).mp hbot J.bot_mem)
        | insert u G _ ih =>
          rw [Finset.sup_insert, id_eq]
          intro hsup
          rcases hF_sup _ _ hsup with huF | hGF
          · exact ⟨u, Finset.mem_insert_self u G, huF⟩
          · obtain ⟨t, htG, htF⟩ := ih hGF
            exact ⟨t, Finset.mem_insert_of_mem htG, htF⟩
      obtain ⟨t, htFT, htF⟩ := hex_fin F_T hFT_mem
      obtain ⟨s, hsS, hts⟩ := hFT_sub htFT
      exact ⟨s, hsS, t, htF, hts⟩
  refine ⟨Locale.PT.ofCompletelyPrimeFilter (.ofSet Q hQ_cp), ⟨x, hxF, hxa⟩, ?_⟩
  rintro ⟨y, hyF, hyb⟩
  exact hbF (Order.PFilter.mem_of_le hyb.le hyF)

/-- Every compact regular frame is spatial (`scoped` instance). -/
scoped instance instIsSpatialOfCompactRegular {L : Type*} [Order.Frame L]
    [IsCompactFrame L] [IsRegularFrame L] : IsSpatial L :=
  IsCompactFrame.isSpatial_of_isRegularFrame

end PrimeSeparationAndSpatiality

end Order

namespace Locale.PT

/-- The localic spectrum `Locale.PT L` of any regular frame `L` is Hausdorff (`T2Space`). -/
theorem t2Space_of_isRegularFrame {L : Type*} [Order.Frame L] [Order.IsRegularFrame L] :
    T2Space (PT L) where
  t2 ξ₁ ξ₂ hne := by
    have hdiff : ∃ a : L, (ξ₁ a ∧ ¬ ξ₂ a) ∨ (ξ₂ a ∧ ¬ ξ₁ a) := by
      by_contra h
      push Not at h
      apply hne
      ext a
      exact ⟨fun h1 ↦ (h a).1 h1, fun h2 ↦ (h a).2 h2⟩
    rcases hdiff with ⟨a, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩
    · have ha : a = sSup {b : L | Order.RatherBelow b a} :=
        Order.IsRegularFrame.eq_sSup_ratherBelow a
      have h1' : ξ₁ (sSup {b : L | Order.RatherBelow b a}) := ha ▸ h1
      rw [map_sSup, sSup_Prop_eq] at h1'
      obtain ⟨_, ⟨b, hb, rfl⟩, hξ₁b⟩ := h1'
      have htop : ξ₂ (bᶜ ⊔ a) := by rw [hb, map_top]; trivial
      rw [map_sup] at htop
      have hξ₂bc : ξ₂ (bᶜ) := htop.resolve_right h2
      refine ⟨{ξ : PT L | ξ b}, {ξ : PT L | ξ bᶜ}, ⟨b, rfl⟩, ⟨bᶜ, rfl⟩, hξ₁b, hξ₂bc, ?_⟩
      rw [Set.disjoint_iff]
      rintro ξ ⟨hξb, hξbc⟩
      have hbot : ξ (b ⊓ bᶜ) := by rw [map_inf]; exact ⟨hξb, hξbc⟩
      rw [inf_compl_eq_bot, map_bot] at hbot
      exact hbot
    · have ha : a = sSup {b : L | Order.RatherBelow b a} :=
        Order.IsRegularFrame.eq_sSup_ratherBelow a
      have h2' : ξ₂ (sSup {b : L | Order.RatherBelow b a}) := ha ▸ h2
      rw [map_sSup, sSup_Prop_eq] at h2'
      obtain ⟨_, ⟨b, hb, rfl⟩, hξ₂b⟩ := h2'
      have htop : ξ₁ (bᶜ ⊔ a) := by rw [hb, map_top]; trivial
      rw [map_sup] at htop
      have hξ₁bc : ξ₁ (bᶜ) := htop.resolve_right h1
      refine ⟨{ξ : PT L | ξ bᶜ}, {ξ : PT L | ξ b}, ⟨bᶜ, rfl⟩, ⟨b, rfl⟩, hξ₁bc, hξ₂b, ?_⟩
      rw [Set.disjoint_iff]
      rintro ξ ⟨hξbc, hξb⟩
      have hbot : ξ (b ⊓ bᶜ) := by rw [map_inf]; exact ⟨hξb, hξbc⟩
      rw [inf_compl_eq_bot, map_bot] at hbot
      exact hbot

/-- The localic spectrum `Locale.PT L` of any compact spatial frame `L` is compact. -/
theorem compactSpace_of_isCompactFrame_of_isSpatial {L : Type*} [Order.Frame L]
    [Order.IsCompactFrame L] [Order.IsSpatial L] : CompactSpace (PT L) := by
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  intro ι U hUo hUcov
  have hpre : ∀ i : ι, ∃ u : L, {ξ : PT L | ξ u} = U i := fun i ↦ (PT.isOpen_iff L (U i)).mp (hUo i)
  choose u hu using hpre
  have hcov_L : ⨆ i : ι, u i = ⊤ := top_unique <| Order.IsSpatial.le_of_forall_pt fun ξ _ ↦ by
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hUcov (Set.mem_univ ξ))
    rw [← hu i] at hxi
    rw [map_iSup, iSup_Prop_eq]
    exact ⟨i, hxi⟩
  obtain ⟨F, hFS, hFtop⟩ := Order.isCompactFrame_iff_exists_finset_sup_eq_top.mp inferInstance
    (Set.range u) (by rw [sSup_range]; exact hcov_L)
  classical
  have hpreF : ∀ x : F, ∃ i : ι, u i = x.val := fun x ↦ hFS x.property
  choose idx hidx using hpreF
  refine ⟨Finset.univ.image idx, fun ξ _ ↦ ?_⟩
  have hξ_top : ξ (F.sup id) := by rw [hFtop, map_top]; trivial
  have hF_sup : F.sup id = sSup (F : Set L) := Finset.sup_id_eq_sSup F
  rw [hF_sup, map_sSup, sSup_Prop_eq] at hξ_top
  obtain ⟨_, ⟨x, hxF, rfl⟩, hξx⟩ := hξ_top
  refine Set.mem_iUnion.mpr ⟨idx ⟨x, hxF⟩, Set.mem_iUnion.mpr
    ⟨Finset.mem_image_of_mem idx (Finset.mem_univ _), ?_⟩⟩
  rw [← hu (idx ⟨x, hxF⟩), Set.mem_ofPred_eq, hidx ⟨x, hxF⟩]
  exact hξx

/-- The localic spectrum `Locale.PT L` of any compact regular frame `L` is compact. -/
theorem compactSpace_of_isCompactFrame_of_isRegularFrame {L : Type*} [Order.Frame L]
    [Order.IsCompactFrame L] [Order.IsRegularFrame L] : CompactSpace (PT L) :=
  let _ : Order.IsSpatial L := Order.IsCompactFrame.isSpatial_of_isRegularFrame
  compactSpace_of_isCompactFrame_of_isSpatial

end Locale.PT

/-! ### Categories of sober, compact sober, and compact regular spaces and frames -/

namespace Locale

open CategoryTheory Opposite TopologicalSpace

section Subcategories

/-- Object property on `TopCat` selecting sober (`T0Space ∧ QuasiSober`) spaces. -/
def SobProp : ObjectProperty TopCat.{u} := fun X ↦ T0Space X ∧ QuasiSober X

/-- Full subcategory of sober topological spaces (`TopCat`). -/
abbrev SobCat := SobProp.{u}.FullSubcategory

/-- Object property on `TopCat` selecting compact sober spaces. -/
def KSobProp : ObjectProperty TopCat.{u} := fun X ↦ CompactSpace X ∧ T0Space X ∧ QuasiSober X

/-- Full subcategory of compact sober topological spaces (`TopCat`). -/
abbrev KSobCat := KSobProp.{u}.FullSubcategory

/-- Object property on `Frm` selecting spatial frames. -/
def SFrmProp : ObjectProperty Frm.{u} := fun L ↦ Order.IsSpatial L

/-- Full subcategory of spatial frames (`Frm`). -/
abbrev SFrmCat := SFrmProp.{u}.FullSubcategory

/-- Object property on `Frm` selecting compact spatial frames. -/
def KSFrmProp : ObjectProperty Frm.{u} := fun L ↦ Order.IsCompactFrame L ∧ Order.IsSpatial L

/-- Full subcategory of compact spatial frames (`Frm`). -/
abbrev KSFrmCat := KSFrmProp.{u}.FullSubcategory

/-- Object property on `Frm` selecting compact regular frames. -/
def KRFrmProp : ObjectProperty Frm.{u} := fun L ↦ Order.IsCompactFrame L ∧ Order.IsRegularFrame L

/-- Full subcategory of compact regular frames (`Frm`). -/
abbrev KRFrmCat := KRFrmProp.{u}.FullSubcategory

/-- Every Hausdorff space is quasi-sober. -/
theorem quasiSober_of_t2Space {X : Type*} [TopologicalSpace X] [T2Space X] :
    QuasiSober X where
  sober {S} hS hSc := by
    by_cases hsub : ∃ x y : X, x ∈ S ∧ y ∈ S ∧ x ≠ y
    · obtain ⟨x, y, hx, hy, hxy⟩ := hsub
      obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hxy
      obtain ⟨z, _, hzU, hzV⟩ :=
        hS.isPreirreducible U V hUo hVo ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
      exact False.elim (Set.disjoint_left.mp hUV hzU hzV)
    · obtain ⟨x, hx⟩ := hS.nonempty
      refine ⟨x, ?_⟩
      have hS_eq : S = {x} := by
        ext y
        refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hx⟩
        by_contra hne
        exact hsub ⟨y, x, hy, hx, hne⟩
      rw [hS_eq]
      exact isClosed_singleton.closure_eq

/-- Fully faithful inclusion `CompHaus.{u} ⥤ KSobCat.{u}`. -/
@[simps]
def compHausToKSob : CompHaus.{u} ⥤ KSobCat.{u} where
  obj X := ⟨compHausToTop.obj X, inferInstance, inferInstance, quasiSober_of_t2Space⟩
  map f := ObjectProperty.homMk (compHausToTop.map f)

/-- Isomorphism in `TopCat` induced by a homeomorphism. -/
def topCatIsoOfHomeo {X Y : TopCat.{u}} (e : X ≃ₜ Y) : X ≅ Y where
  hom := TopCat.ofHom ⟨e, e.continuous⟩
  inv := TopCat.ofHom ⟨e.symm, e.symm.continuous⟩
  hom_inv_id := by
    apply ConcreteCategory.hom_ext
    intro x
    exact e.symm_apply_apply x
  inv_hom_id := by
    apply ConcreteCategory.hom_ext
    intro x
    exact e.apply_symm_apply x

/-- Contravariant open-sets functor `SobCat.{u} ⥤ SFrmCat.{u}ᵒᵖ`. -/
@[simps]
def sobToSFrmOp : SobCat.{u} ⥤ SFrmCat.{u}ᵒᵖ where
  obj X := op ⟨Frm.of (Opens X.obj), TopologicalSpace.Opens.instIsSpatial⟩
  map f := (ObjectProperty.homMk (Frm.ofHom (Opens.comap f.hom.hom))).op

/-- Contravariant points functor `SFrmCat.{u}ᵒᵖ ⥤ SobCat.{u}`. -/
@[simps]
def sFrmOpToSob : SFrmCat.{u}ᵒᵖ ⥤ SobCat.{u} where
  obj L := ⟨TopCat.of (PT L.unop.obj), inferInstance, inferInstance⟩
  map f := ObjectProperty.homMk (TopCat.ofHom ⟨fun p ↦ p.comp f.unop.hom.hom,
    continuous_def.mpr fun _ ⟨u, hu⟩ ↦ hu ▸ ⟨f.unop.hom u, rfl⟩⟩)

/-- Dual equivalence between sober spaces and spatial frames (`SobCat ≌ SFrmCatᵒᵖ`). -/
noncomputable def sobEquivSFrmOp : SobCat.{u} ≌ SFrmCat.{u}ᵒᵖ where
  functor := sobToSFrmOp
  inverse := sFrmOpToSob
  unitIso := NatIso.ofComponents
    (fun X ↦
      let _ := X.property.1
      let _ := X.property.2
      ObjectProperty.isoMk SobProp (topCatIsoOfHomeo (homeomorphPTOpens X.obj)))
    fun f ↦ by
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro x
      apply FrameHom.ext
      intro u
      rfl
  counitIso := NatIso.ofComponents
    (fun L ↦
      let _ : Order.IsSpatial L.unop.obj := L.unop.property
      (ObjectProperty.isoMk SFrmProp (Frm.Iso.mk (spatialOpenOrderIso L.unop.obj))).op)
    fun {L M} g ↦ Quiver.Hom.unop_inj (by
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro u
      rfl)
  functor_unitIso_comp X := Quiver.Hom.unop_inj (by
    let _ := X.property.1
    let _ := X.property.2
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro U
    apply Opens.ext
    ext x
    rfl)

/-- Dual equivalence `SFrmCat.{u} ≌ SobCat.{u}ᵒᵖ`. -/
noncomputable def sFrmEquivSobOp : SFrmCat.{u} ≌ SobCat.{u}ᵒᵖ :=
  (opOpEquivalence SFrmCat.{u}).symm.trans sobEquivSFrmOp.symm.op

/-- Contravariant open-sets functor `KSobCat.{u} ⥤ KSFrmCat.{u}ᵒᵖ`. -/
@[simps]
def kSobToKSFrmOp : KSobCat.{u} ⥤ KSFrmCat.{u}ᵒᵖ where
  obj X := op ⟨Frm.of (Opens X.obj),
    let _ := X.property.1
    TopologicalSpace.Opens.isCompactFrame_iff_compactSpace.mpr inferInstance,
    TopologicalSpace.Opens.instIsSpatial⟩
  map f := (ObjectProperty.homMk (Frm.ofHom (Opens.comap f.hom.hom))).op

/-- Contravariant points functor `KSFrmCat.{u}ᵒᵖ ⥤ KSobCat.{u}`. -/
@[simps]
def kSFrmOpToKSob : KSFrmCat.{u}ᵒᵖ ⥤ KSobCat.{u} where
  obj L := ⟨TopCat.of (PT L.unop.obj),
    let _ := L.unop.property.1
    let _ := L.unop.property.2
    PT.compactSpace_of_isCompactFrame_of_isSpatial,
    inferInstance, inferInstance⟩
  map f := ObjectProperty.homMk (TopCat.ofHom ⟨fun p ↦ p.comp f.unop.hom.hom,
    continuous_def.mpr fun _ ⟨u, hu⟩ ↦ hu ▸ ⟨f.unop.hom u, rfl⟩⟩)

/-- Dual equivalence between compact sober spaces and compact spatial frames
(`KSobCat ≌ KSFrmCatᵒᵖ`). -/
noncomputable def kSobEquivKSFrmOp : KSobCat.{u} ≌ KSFrmCat.{u}ᵒᵖ where
  functor := kSobToKSFrmOp
  inverse := kSFrmOpToKSob
  unitIso := NatIso.ofComponents
    (fun X ↦
      let _ := X.property.2.1
      let _ := X.property.2.2
      ObjectProperty.isoMk KSobProp (topCatIsoOfHomeo (homeomorphPTOpens X.obj)))
    fun f ↦ by
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro x
      apply FrameHom.ext
      intro u
      rfl
  counitIso := NatIso.ofComponents
    (fun L ↦
      let _ : Order.IsSpatial L.unop.obj := L.unop.property.2
      (ObjectProperty.isoMk KSFrmProp (Frm.Iso.mk (spatialOpenOrderIso L.unop.obj))).op)
    fun g ↦ Quiver.Hom.unop_inj (by
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro u
      rfl)
  functor_unitIso_comp X := Quiver.Hom.unop_inj (by
    let _ := X.property.2.1
    let _ := X.property.2.2
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro U
    apply Opens.ext
    ext x
    rfl)

/-- Dual equivalence `KSFrmCat.{u} ≌ KSobCat.{u}ᵒᵖ`. -/
noncomputable def kSFrmEquivKSobOp : KSFrmCat.{u} ≌ KSobCat.{u}ᵒᵖ :=
  (opOpEquivalence KSFrmCat.{u}).symm.trans kSobEquivKSFrmOp.symm.op

/-- Contravariant open-sets functor `CompHaus.{u} ⥤ KRFrmCat.{u}ᵒᵖ`. -/
@[simps]
def compHausToKRFrmOp : CompHaus.{u} ⥤ KRFrmCat.{u}ᵒᵖ where
  obj X := op ⟨Frm.of (Opens X),
    TopologicalSpace.Opens.isCompactFrame_iff_compactSpace.mpr inferInstance,
    TopologicalSpace.Opens.isRegularFrame_iff_regularSpace.mpr inferInstance⟩
  map f := (ObjectProperty.homMk (Frm.ofHom (Opens.comap f.hom.hom))).op

/-- Contravariant points functor `KRFrmCat.{u}ᵒᵖ ⥤ CompHaus.{u}`. -/
def kRFrmOpToCompHaus : KRFrmCat.{u}ᵒᵖ ⥤ CompHaus.{u} where
  obj L :=
    let _ := L.unop.property.1
    let _ := L.unop.property.2
    let _ : CompactSpace (PT L.unop.obj) := PT.compactSpace_of_isCompactFrame_of_isRegularFrame
    let _ : T2Space (PT L.unop.obj) := PT.t2Space_of_isRegularFrame
    CompHaus.of (PT L.unop.obj)
  map {L₁ L₂} f :=
    let _ := L₁.unop.property.1
    let _ := L₁.unop.property.2
    let _ := L₂.unop.property.1
    let _ := L₂.unop.property.2
    let _ : CompactSpace (PT L₁.unop.obj) := PT.compactSpace_of_isCompactFrame_of_isRegularFrame
    let _ : T2Space (PT L₁.unop.obj) := PT.t2Space_of_isRegularFrame
    let _ : CompactSpace (PT L₂.unop.obj) := PT.compactSpace_of_isCompactFrame_of_isRegularFrame
    let _ : T2Space (PT L₂.unop.obj) := PT.t2Space_of_isRegularFrame
    CompHausLike.ofHom _ ⟨fun p ↦ p.comp f.unop.hom.hom,
      continuous_def.mpr fun _ ⟨u, hu⟩ ↦ hu ▸ ⟨f.unop.hom u, rfl⟩⟩

/-- Isomorphism in `CompHaus` induced by a homeomorphism. -/
def compHausIsoOfHomeo {X Y : CompHaus.{u}} (e : X ≃ₜ Y) : X ≅ Y where
  hom := CompHausLike.ofHom _ ⟨e, e.continuous⟩
  inv := CompHausLike.ofHom _ ⟨e.symm, e.symm.continuous⟩
  hom_inv_id := by
    apply ConcreteCategory.hom_ext
    intro x
    exact e.symm_apply_apply x
  inv_hom_id := by
    apply ConcreteCategory.hom_ext
    intro x
    exact e.apply_symm_apply x

/-- Dual equivalence between compact Hausdorff spaces and compact regular frames
(`CompHaus ≌ KRFrmCatᵒᵖ`). -/
noncomputable def compHausEquivKRFrmOp : CompHaus.{u} ≌ KRFrmCat.{u}ᵒᵖ where
  functor := compHausToKRFrmOp
  inverse := kRFrmOpToCompHaus
  unitIso := NatIso.ofComponents
    (fun X ↦
      let _ : QuasiSober X := quasiSober_of_t2Space
      compHausIsoOfHomeo (homeomorphPTOpens X))
    fun f ↦ by
      apply ConcreteCategory.hom_ext
      intro x
      apply FrameHom.ext
      intro u
      rfl
  counitIso := NatIso.ofComponents
    (fun L ↦
      let _ := L.unop.property.1
      let _ := L.unop.property.2
      let _ : Order.IsSpatial L.unop.obj := Order.IsCompactFrame.isSpatial_of_isRegularFrame
      (ObjectProperty.isoMk KRFrmProp (Frm.Iso.mk (spatialOpenOrderIso L.unop.obj))).op)
    fun g ↦ Quiver.Hom.unop_inj (by
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro u
      rfl)
  functor_unitIso_comp X := Quiver.Hom.unop_inj (by
    let _ : QuasiSober X := quasiSober_of_t2Space
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro U
    apply Opens.ext
    ext x
    rfl)

/-- Dual equivalence `KRFrmCat.{u} ≌ CompHaus.{u}ᵒᵖ`. -/
noncomputable def kRFrmEquivCompHausOp : KRFrmCat.{u} ≌ CompHaus.{u}ᵒᵖ :=
  (opOpEquivalence KRFrmCat.{u}).symm.trans compHausEquivKRFrmOp.symm.op

end Subcategories

end Locale

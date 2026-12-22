module

public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Topology.Sym.Basic

import TauCeti.Topology.Sym.Cons

/-!
# Fibres, Properness, Diagonal Embeddings, Functoriality, and Homeomorphisms of Symmetric Powers

This module develops the topological API of the `n`-th symmetric power `Sym α n` equipped with the
quotient topology coinduced along `Sym.ofFn : (Fin n → α) → Sym α n` from
`TauCeti.Topology.Sym.Basic` and `TauCeti.Topology.Sym.Cons`.

We identify the point-fibres of `Sym.ofFn` with the finite permutation orbits in `Fin n → α`, deduce
that `Sym.ofFn`, `Sym.append`, and (over `T₁` spaces) `Sym.cons` are proper maps, analyze the
topological properties of the diagonal map `Sym.replicate` (showing that closedness of its range in
degree `n + 2` characterizes Hausdorff spaces), establish full preservation and positive-degree
reflection of topological morphism classes under `Sym.map`, and construct the structural
homeomorphisms `PaperLib.Sym.homeomorphCongr`, `PaperLib.Sym.homeomorphAutHom`,
`PaperLib.Sym.castHomeomorph`, `PaperLib.Sym.zeroHomeomorph`, and `Sym.oneHomeomorph`.

## Main declarations

- `PaperLib.Sym.preimage_ofFn_singleton`, `PaperLib.Sym.finite_preimage_ofFn_singleton`,
  `PaperLib.Sym.isCompact_preimage_ofFn_singleton`: permutation-orbit description, finiteness, and
  compactness of the point-fibres of `Sym.ofFn`.
- `PaperLib.Sym.isProperMap_ofFn`, `PaperLib.Sym.isProperMap_append`,
  `PaperLib.Sym.isClosedMap_append`, `PaperLib.Sym.isProperMap_cons`: properness of `Sym.ofFn`,
  properness and closedness of `Sym.append`, and properness of `Sym.cons` on `T₁` spaces.
- `PaperLib.Sym.replicate_eq_ofFn`, `PaperLib.Sym.map_replicate`,
  `PaperLib.Sym.continuous_replicate`, `PaperLib.Sym.isInducing_replicate`,
  `PaperLib.Sym.isEmbedding_replicate`, `PaperLib.Sym.isClosed_range_replicate`,
  `PaperLib.Sym.isClosedEmbedding_replicate`, `PaperLib.Sym.isProperMap_replicate`,
  `PaperLib.Sym.isClosed_range_replicate_succ_succ_iff`,
  `PaperLib.Sym.isClosedEmbedding_replicate_succ_succ_iff`: continuity, positive-degree topological
  embedding, Hausdorff closed-embedding/properness, and degree `≥ 2` Hausdorff characterization for
  the diagonal map `Sym.replicate`.
- `PaperLib.Sym.isInducing_map`, `PaperLib.Sym.isEmbedding_map`,
  `PaperLib.Sym.isClosedEmbedding_map`, `PaperLib.Sym.isOpenQuotientMap_map`,
  `PaperLib.Sym.isProperMap_map`, `PaperLib.Sym.continuous_map_succ_iff`,
  `PaperLib.Sym.isOpenMap_map_succ_iff`, `PaperLib.Sym.isInducing_map_succ_iff`,
  `PaperLib.Sym.isEmbedding_map_succ_iff`, `PaperLib.Sym.isOpenEmbedding_map_succ_iff`,
  `PaperLib.Sym.isClosedEmbedding_map_succ_iff`, `PaperLib.Sym.isProperMap_map_succ_iff`:
  functorial preservation of topological morphism classes under `Sym.map` in all degrees and sharp
  positive-degree equivalences without separation hypotheses.
- `PaperLib.Sym.homeomorphCongr`, `PaperLib.Sym.homeomorphAutHom`,
  `PaperLib.Sym.homeomorphAutHom_injective`, `PaperLib.Sym.castHomeomorph`,
  `PaperLib.Sym.zeroHomeomorph`, `Sym.oneHomeomorph`: functorial homeomorphisms, the
  homeomorphism-group action homomorphism `(α ≃ₜ α) →* (Sym α n ≃ₜ Sym α n)` and its
  positive-degree injectivity, degree-cast homeomorphisms, and low-degree identifications
  `Sym α 0 ≃ₜ PUnit` and `α ≃ₜ Sym α 1`.
- `PaperLib.Sym.exists_homeomorphAutHom_two_int_ne_one`,
  `PaperLib.Sym.not_isClosed_range_replicate_two_bool_top`: domain-authentic witnesses on
  `[Nontrivial]` carriers (`ℤ` with discrete topology and `Bool` with indiscrete topology `⊤`).
-/

public section

open Topology

namespace PaperLib.Sym

open _root_.Sym

/-! ### Fibres and properness of `ofFn`, `append`, and `cons` -/

section Fibres

variable {α : Type*} {n : ℕ}

/-- The fibre of `Sym.ofFn` over `Sym.ofFn f` is the permutation orbit of `f` in `Fin n → α`. -/
theorem preimage_ofFn_singleton (f : Fin n → α) :
    ofFn ⁻¹' {ofFn f} = Set.range fun σ : Equiv.Perm (Fin n) ↦ f ∘ σ := by
  ext g
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range]
  rw [eq_comm, ofFn_eq_ofFn_iff]

/-- Every point-fibre of `Sym.ofFn : (Fin n → α) → Sym α n` is finite. -/
theorem finite_preimage_ofFn_singleton (s : Sym α n) : (ofFn ⁻¹' {s}).Finite := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  rw [preimage_ofFn_singleton]
  exact Set.finite_range _

private lemma preimage_replicate_setOf_forall_mem (U : Set α) :
    (Sym.replicate (n + 1) : α → Sym α (n + 1)) ⁻¹' {s | ∀ a ∈ s, a ∈ U} = U := by
  ext a
  simp

end Fibres

section ReplicateCombinatorial

variable {α β : Type*}

/-- The diagonal unordered tuple `Sym.replicate n a` is `Sym.ofFn` applied to the constant tuple. -/
theorem replicate_eq_ofFn (n : ℕ) (a : α) :
    Sym.replicate n a = ofFn (fun _ : Fin n ↦ a) :=
  Sym.coe_injective <| by rw [Sym.coe_replicate, coe_ofFn, List.ofFn_const, Multiset.coe_replicate]

/-- Mapping a function across `Sym.replicate n a` yields `Sym.replicate n (f a)`. -/
@[simp, grind =]
theorem map_replicate (f : α → β) (n : ℕ) (a : α) :
    Sym.map f (Sym.replicate n a) = Sym.replicate n (f a) := by
  rw [replicate_eq_ofFn, replicate_eq_ofFn, map_ofFn]
  rfl

end ReplicateCombinatorial

section Proper

variable {α : Type*} [TopologicalSpace α] {m n : ℕ}

/-- Every point-fibre of `Sym.ofFn : (Fin n → α) → Sym α n` is compact. -/
theorem isCompact_preimage_ofFn_singleton (s : Sym α n) : IsCompact (ofFn ⁻¹' {s}) :=
  (finite_preimage_ofFn_singleton s).isCompact

/-- The quotient projection `Sym.ofFn : (Fin n → α) → Sym α n` is a proper map. -/
theorem isProperMap_ofFn : IsProperMap (ofFn : (Fin n → α) → Sym α n) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_ofFn, isClosedMap_ofFn, isCompact_preimage_ofFn_singleton⟩

/-- Concatenation `(s, t) ↦ s.append t` of unordered tuples is a proper map. -/
theorem isProperMap_append : IsProperMap (fun p : Sym α n × Sym α m ↦ p.1.append p.2) := by
  have hcomp : (fun p : Sym α n × Sym α m ↦ p.1.append p.2) ∘ Prod.map ofFn ofFn =
      ofFn ∘ ⇑(Fin.appendHomeomorph (X := α) n m) := by
    funext ⟨f, g⟩
    have hfin : Fin.appendHomeomorph (X := α) n m (f, g) = Fin.append f g := by
      ext i
      simp
    simp only [Function.comp_apply, Prod.map_apply, hfin, ofFn_fin_append]
  refine isProperMap_of_comp_of_surj (continuous_ofFn.prodMap continuous_ofFn) continuous_append
    ?_ (ofFn_surjective.prodMap ofFn_surjective)
  rw [hcomp]
  exact isProperMap_ofFn.comp (Fin.appendHomeomorph n m).isProperMap

/-- Concatenation `(s, t) ↦ s.append t` of unordered tuples is a closed map. -/
theorem isClosedMap_append : IsClosedMap (fun p : Sym α n × Sym α m ↦ p.1.append p.2) :=
  isProperMap_append.isClosedMap

/-- Over a `T₁` space, adjoining a fixed point `Sym.cons a : Sym α n → Sym α (n + 1)` is a proper
map. -/
theorem isProperMap_cons [T1Space α] (a : α) :
    IsProperMap (Sym.cons a : Sym α n → Sym α (n + 1)) :=
  (isClosedEmbedding_cons a).isProperMap

end Proper

/-! ### Topological properties of the diagonal map `Sym.replicate` -/

section Replicate

variable {α : Type*} [TopologicalSpace α] {n : ℕ}

/-- The diagonal map `Sym.replicate n : α → Sym α n` is continuous. -/
@[continuity, fun_prop]
theorem continuous_replicate : Continuous (Sym.replicate n : α → Sym α n) := by
  have h : (Sym.replicate n : α → Sym α n) = ofFn ∘ fun a _ ↦ a := funext (replicate_eq_ofFn n)
  rw [h]
  exact continuous_ofFn.comp (continuous_pi fun _ ↦ continuous_id)

/-- For positive degree `n + 1`, the diagonal map `Sym.replicate (n + 1) : α → Sym α (n + 1)` is
topologically inducing without any separation hypothesis on `α`. -/
theorem isInducing_replicate :
    Topology.IsInducing (Sym.replicate (n + 1) : α → Sym α (n + 1)) := by
  rw [isInducing_iff]
  ext U
  constructor
  · intro hU
    exact ⟨{s | ∀ a ∈ s, a ∈ U}, isOpen_setOf_forall_mem hU,
      preimage_replicate_setOf_forall_mem U⟩
  · rintro ⟨W, hW, rfl⟩
    exact hW.preimage continuous_replicate

/-- For positive degree `n + 1`, the diagonal map `Sym.replicate (n + 1) : α → Sym α (n + 1)` is a
topological embedding without any separation hypothesis on `α`. -/
theorem isEmbedding_replicate :
    Topology.IsEmbedding (Sym.replicate (n + 1) : α → Sym α (n + 1)) :=
  ⟨isInducing_replicate, Sym.replicate_right_injective n.succ_ne_zero⟩

/-- Over a Hausdorff space `α`, the diagonal image `Set.range (Sym.replicate n : α → Sym α n)` is
closed in `Sym α n` for every `n : ℕ`. -/
theorem isClosed_range_replicate [T2Space α] :
    IsClosed (Set.range (Sym.replicate n : α → Sym α n)) := by
  cases n with
  | zero =>
    rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
    · rw [Set.range_eq_empty]
      exact isClosed_empty
    · convert isClosed_univ using 1
      exact Set.eq_univ_of_forall fun s ↦ ⟨a₀, Subsingleton.elim _ _⟩
  | succ n =>
    rw [← isQuotientMap_ofFn.isCoinducing.isClosed_preimage]
    have hpre : ofFn ⁻¹' Set.range (Sym.replicate (n + 1) : α → Sym α (n + 1)) =
        ⋂ i : Fin (n + 1), {f : Fin (n + 1) → α | f i = f 0} := by
      ext f
      simp only [Set.mem_preimage, Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, ha⟩ i
        have hmem : ∀ b ∈ ofFn f, b = a := Sym.eq_replicate_iff.mp ha.symm
        exact (hmem (f i) (mem_ofFn.mpr ⟨i, rfl⟩)).trans
          (hmem (f 0) (mem_ofFn.mpr ⟨0, rfl⟩)).symm
      · intro hf
        refine ⟨f 0, ?_⟩
        rw [replicate_eq_ofFn]
        exact congrArg ofFn (funext fun i ↦ (hf i).symm)
    rw [hpre]
    exact isClosed_iInter fun i ↦ isClosed_eq (continuous_apply i) (continuous_apply 0)

/-- Over a Hausdorff space `α`, the positive-degree diagonal map
`Sym.replicate (n + 1) : α → Sym α (n + 1)` is a closed embedding. -/
theorem isClosedEmbedding_replicate [T2Space α] :
    Topology.IsClosedEmbedding (Sym.replicate (n + 1) : α → Sym α (n + 1)) :=
  ⟨isEmbedding_replicate, isClosed_range_replicate⟩

/-- Over a Hausdorff space `α`, the positive-degree diagonal map
`Sym.replicate (n + 1) : α → Sym α (n + 1)` is a proper map. -/
theorem isProperMap_replicate [T2Space α] :
    IsProperMap (Sym.replicate (n + 1) : α → Sym α (n + 1)) :=
  isClosedEmbedding_replicate.isProperMap

/-- In degree `n + 2`, the diagonal image `Set.range (Sym.replicate (n + 2) : α → Sym α (n + 2))`
is closed in `Sym α (n + 2)` if and only if `α` is Hausdorff. -/
theorem isClosed_range_replicate_succ_succ_iff :
    IsClosed (Set.range (Sym.replicate (n + 2) : α → Sym α (n + 2))) ↔ T2Space α := by
  refine ⟨fun h ↦ t2_iff_isClosed_diagonal.mpr ?_, fun _ ↦ isClosed_range_replicate⟩
  let φ : α × α → Fin (n + 2) → α :=
    fun p ↦ Fin.cons p.1 (Fin.cons p.2 (fun _ : Fin n ↦ p.1))
  have hφ : Continuous (ofFn ∘ φ) :=
    continuous_ofFn.comp <| continuous_pi <|
      Fin.cases continuous_fst (Fin.cases continuous_snd fun _ ↦ continuous_fst)
  have hdiag : (ofFn ∘ φ) ⁻¹' Set.range (Sym.replicate (n + 2) : α → Sym α (n + 2)) =
      Set.diagonal α := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Function.comp_apply, φ, ofFn_cons, ← replicate_eq_ofFn,
      Set.mem_range, Set.mem_diagonal_iff]
    constructor
    · rintro ⟨a, ha⟩
      have hmem : ∀ b ∈ x ::ₛ y ::ₛ Sym.replicate n x, b = a :=
        Sym.eq_replicate_iff.mp ha.symm
      have hx : x = a := hmem x (Sym.mem_cons_self _ _)
      have hy : y = a := hmem y (Sym.mem_cons_of_mem (Sym.mem_cons_self _ _))
      exact hx.trans hy.symm
    · rintro rfl
      exact ⟨x, rfl⟩
  rw [← hdiag]
  exact h.preimage hφ

/-- In degree `n + 2`, the diagonal map `Sym.replicate (n + 2) : α → Sym α (n + 2)` is a closed
embedding if and only if `α` is Hausdorff. -/
theorem isClosedEmbedding_replicate_succ_succ_iff :
    Topology.IsClosedEmbedding (Sym.replicate (n + 2) : α → Sym α (n + 2)) ↔ T2Space α :=
  ⟨fun h ↦ isClosed_range_replicate_succ_succ_iff.mp h.isClosed_range,
    fun _ ↦ isClosedEmbedding_replicate⟩

end Replicate

/-! ### Functoriality and positive-degree reflection for `Sym.map` -/

section MapFunctoriality

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {n : ℕ}

/-- The `n`-th symmetric power of a topologically inducing map is topologically inducing. -/
theorem isInducing_map {f : α → β} (hf : Topology.IsInducing f) :
    Topology.IsInducing (Sym.map f : Sym α n → Sym β n) := by
  rw [isInducing_iff]
  ext U
  constructor
  · intro hU
    obtain ⟨V₀, hV₀, hpre₀⟩ := (Topology.IsInducing.piMap fun _ : Fin n ↦ hf).isOpen_iff.mp
      (hU.preimage continuous_ofFn)
    let V : Set (Fin n → β) := ⋂ σ : Equiv.Perm (Fin n), (· ∘ σ) ⁻¹' V₀
    have hV : IsOpen V := isOpen_iInter_of_finite fun σ ↦ hV₀.preimage (Pi.continuous_precomp σ)
    have hV_sat : ofFn ⁻¹' (ofFn '' V) = V := by
      refine Set.Subset.antisymm (fun h hh ↦ ?_) (Set.subset_preimage_image ofFn V)
      obtain ⟨h', hh', hh_eq⟩ := hh
      obtain ⟨τ, rfl⟩ := ofFn_eq_ofFn_iff.mp hh_eq
      exact Set.mem_iInter.mpr fun σ ↦ Set.mem_iInter.mp hh' (σ.trans τ)
    refine ⟨ofFn '' V, isOpenMap_ofFn V hV, ofFn_surjective.preimage_injective ?_⟩
    have hcomp : ofFn ⁻¹' (Sym.map f ⁻¹' (ofFn '' V)) = (Pi.map fun _ : Fin n ↦ f) ⁻¹' V := by
      rw [← Set.preimage_comp, map_comp_ofFn, Set.preimage_comp, hV_sat]
    rw [hcomp]
    ext g
    simp only [V, Set.mem_preimage, Set.mem_iInter]
    constructor
    · intro hg
      have hg1 : g ∈ (Pi.map fun _ : Fin n ↦ f) ⁻¹' V₀ := hg (Equiv.refl (Fin n))
      rwa [hpre₀] at hg1
    · intro hg σ
      have hgσ : g ∘ σ ∈ ofFn ⁻¹' U := by
        simpa only [Set.mem_preimage, ofFn_comp_perm] using hg
      rwa [← hpre₀] at hgσ
  · rintro ⟨W, hW, rfl⟩
    exact hW.preimage (continuous_map hf.continuous)

/-- The `n`-th symmetric power of a topological embedding is a topological embedding. -/
theorem isEmbedding_map {f : α → β} (hf : Topology.IsEmbedding f) :
    Topology.IsEmbedding (Sym.map f : Sym α n → Sym β n) :=
  ⟨isInducing_map hf.isInducing, Sym.map_injective hf.injective n⟩

/-- The `n`-th symmetric power of a closed embedding is a closed embedding. -/
theorem isClosedEmbedding_map {f : α → β} (hf : Topology.IsClosedEmbedding f) :
    Topology.IsClosedEmbedding (Sym.map f : Sym α n → Sym β n) := by
  refine ⟨isEmbedding_map hf.isEmbedding, ?_⟩
  have hrange : Set.range (Sym.map f : Sym α n → Sym β n) =
      ofFn '' Set.range (Pi.map fun _ : Fin n ↦ f) := by
    rw [← Set.range_comp, ← map_comp_ofFn, ofFn_surjective.range_comp]
  rw [hrange]
  exact isClosedMap_ofFn _ (Topology.IsClosedEmbedding.piMap fun _ : Fin n ↦ hf).isClosed_range

/-- The `n`-th symmetric power of an open quotient map is an open quotient map. -/
theorem isOpenQuotientMap_map {f : α → β} (hf : IsOpenQuotientMap f) :
    IsOpenQuotientMap (Sym.map f : Sym α n → Sym β n) := by
  rw [← isOpenQuotientMap_ofFn.of_comp_iff, map_comp_ofFn]
  exact isOpenQuotientMap_ofFn.comp (IsOpenQuotientMap.piMap fun _ ↦ hf)

/-- The `n`-th symmetric power of a proper map is a proper map. -/
theorem isProperMap_map {f : α → β} (hf : IsProperMap f) :
    IsProperMap (Sym.map f : Sym α n → Sym β n) := by
  refine isProperMap_of_comp_of_surj continuous_ofFn (continuous_map hf.continuous) ?_
    ofFn_surjective
  rw [map_comp_ofFn]
  exact isProperMap_ofFn.comp (IsProperMap.pi_map fun _ ↦ hf)

/-- In positive degree `n + 1`, `Sym.map f : Sym α (n + 1) → Sym β (n + 1)` is continuous if and
only if `f` is continuous. -/
theorem continuous_map_succ_iff {f : α → β} :
    Continuous (Sym.map f : Sym α (n + 1) → Sym β (n + 1)) ↔ Continuous f := by
  refine ⟨fun h ↦ isInducing_replicate (n := n).continuous_iff.mpr ?_, continuous_map⟩
  have hcomp : (Sym.replicate (n + 1) : β → Sym β (n + 1)) ∘ f =
      Sym.map f ∘ Sym.replicate (n + 1) := funext fun a ↦ (map_replicate f (n + 1) a).symm
  rw [hcomp]
  exact h.comp continuous_replicate

/-- In positive degree `n + 1`, `Sym.map f : Sym α (n + 1) → Sym β (n + 1)` is an open map if and
only if `f` is an open map. -/
theorem isOpenMap_map_succ_iff {f : α → β} :
    IsOpenMap (Sym.map f : Sym α (n + 1) → Sym β (n + 1)) ↔ IsOpenMap f := by
  refine ⟨fun h U hU ↦ ?_, isOpenMap_map⟩
  let W : Set (Sym α (n + 1)) := {s | ∀ a ∈ s, a ∈ U}
  have hpre : (Sym.replicate (n + 1) : β → Sym β (n + 1)) ⁻¹' (Sym.map f '' W) = f '' U := by
    ext b
    simp only [W, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, hfb⟩
      obtain ⟨a, ha⟩ := Sym.exists_mem s
      have hfa : f a ∈ Sym.replicate (n + 1) b := hfb ▸ Sym.mem_map.mpr ⟨a, ha, rfl⟩
      exact ⟨a, hs a ha, (Sym.mem_replicate.mp hfa).2⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨Sym.replicate (n + 1) a,
        fun x hx ↦ (Sym.mem_replicate.mp hx).2 ▸ ha, map_replicate f (n + 1) a⟩
  rw [← hpre]
  exact (h W (isOpen_setOf_forall_mem hU)).preimage continuous_replicate

/-- In positive degree `n + 1`, `Sym.map f : Sym α (n + 1) → Sym β (n + 1)` is topologically
inducing if and only if `f` is topologically inducing. -/
theorem isInducing_map_succ_iff {f : α → β} :
    Topology.IsInducing (Sym.map f : Sym α (n + 1) → Sym β (n + 1)) ↔ Topology.IsInducing f := by
  refine ⟨fun h ↦ (isInducing_replicate (n := n)).of_comp_iff.mp ?_, isInducing_map⟩
  have hcomp : (Sym.replicate (n + 1) : β → Sym β (n + 1)) ∘ f =
      Sym.map f ∘ Sym.replicate (n + 1) := funext fun a ↦ (map_replicate f (n + 1) a).symm
  rw [hcomp]
  exact h.comp isInducing_replicate

/-- In positive degree `n + 1`, `Sym.map f : Sym α (n + 1) → Sym β (n + 1)` is a topological
embedding if and only if `f` is a topological embedding. -/
theorem isEmbedding_map_succ_iff {f : α → β} :
    Topology.IsEmbedding (Sym.map f : Sym α (n + 1) → Sym β (n + 1)) ↔ Topology.IsEmbedding f := by
  refine ⟨fun h ↦ ⟨isInducing_map_succ_iff.mp h.isInducing, fun a₁ a₂ ha ↦ ?_⟩, isEmbedding_map⟩
  refine Sym.replicate_right_injective n.succ_ne_zero (h.injective ?_)
  rw [map_replicate, map_replicate, ha]

/-- In positive degree `n + 1`, `Sym.map f : Sym α (n + 1) → Sym β (n + 1)` is an open embedding
if and only if `f` is an open embedding. -/
theorem isOpenEmbedding_map_succ_iff {f : α → β} :
    Topology.IsOpenEmbedding (Sym.map f : Sym α (n + 1) → Sym β (n + 1)) ↔
      Topology.IsOpenEmbedding f :=
  ⟨fun h ↦ .of_isEmbedding_isOpenMap (isEmbedding_map_succ_iff.mp h.isEmbedding)
      (isOpenMap_map_succ_iff.mp h.isOpenMap),
    isOpenEmbedding_map⟩

/-- In positive degree `n + 1`, `Sym.map f : Sym α (n + 1) → Sym β (n + 1)` is a closed embedding
if and only if `f` is a closed embedding. -/
theorem isClosedEmbedding_map_succ_iff {f : α → β} :
    Topology.IsClosedEmbedding (Sym.map f : Sym α (n + 1) → Sym β (n + 1)) ↔
      Topology.IsClosedEmbedding f := by
  refine ⟨fun h ↦ ⟨isEmbedding_map_succ_iff.mp h.isEmbedding, ?_⟩, isClosedEmbedding_map⟩
  have hpre : (Sym.replicate (n + 1) : β → Sym β (n + 1)) ⁻¹'
      Set.range (Sym.map f : Sym α (n + 1) → Sym β (n + 1)) = Set.range f := by
    ext b
    rw [Set.mem_preimage, mem_range_map]
    simp
  rw [← hpre]
  exact h.isClosed_range.preimage continuous_replicate

/-- In positive degree `n + 1`, `Sym.map f : Sym α (n + 1) → Sym β (n + 1)` is a proper map if and
only if `f` is a proper map. -/
theorem isProperMap_map_succ_iff {f : α → β} :
    IsProperMap (Sym.map f : Sym α (n + 1) → Sym β (n + 1)) ↔ IsProperMap f := by
  refine ⟨fun h ↦ isProperMap_iff_ultrafilter.mpr ⟨continuous_map_succ_iff.mp h.continuous,
    fun 𝒰 y hy ↦ ?_⟩, isProperMap_map⟩
  let 𝒱 : Ultrafilter (Sym α (n + 1)) := 𝒰.map (Sym.replicate (n + 1))
  have h𝒱 : Filter.Tendsto (Sym.map f) 𝒱 (𝓝 (Sym.replicate (n + 1) y)) := by
    change Filter.Tendsto (Sym.map f ∘ Sym.replicate (n + 1)) 𝒰 (𝓝 (Sym.replicate (n + 1) y))
    have hcomp : (Sym.map f : Sym α (n + 1) → Sym β (n + 1)) ∘ Sym.replicate (n + 1) =
        Sym.replicate (n + 1) ∘ f := funext (map_replicate f (n + 1))
    rw [hcomp]
    exact (continuous_replicate.tendsto y).comp hy
  obtain ⟨s, hs_eq, hs_nhds⟩ := h.ultrafilter_le_nhds_of_tendsto h𝒱
  obtain ⟨g, rfl⟩ := ofFn_surjective s
  have hex : ∃ i : Fin (n + 1), (𝒰 : Filter α) ≤ 𝓝 (g i) := by
    by_contra! H
    have hopen : ∀ i : Fin (n + 1), ∃ U : Set α, g i ∈ U ∧ IsOpen U ∧ U ∉ 𝒰 := by
      intro i
      by_contra! hi
      refine H i fun S hS ↦ ?_
      obtain ⟨U, hUS, hU_open, hgU⟩ := mem_nhds_iff.mp hS
      exact Filter.mem_of_superset (hi U hgU hU_open) hUS
    choose U hgU hU_open hU_notMem using hopen
    let V : Set α := ⋃ i : Fin (n + 1), U i
    let W : Set (Sym α (n + 1)) := {t | ∀ a ∈ t, a ∈ V}
    have hW_nhds : W ∈ 𝓝 (ofFn g) := by
      refine (isOpen_setOf_forall_mem (isOpen_iUnion hU_open)).mem_nhds fun a ha ↦ ?_
      obtain ⟨i, rfl⟩ := mem_ofFn.mp ha
      exact Set.mem_iUnion.mpr ⟨i, hgU i⟩
    have hpre_mem : (Sym.replicate (n + 1)) ⁻¹' W ∈ 𝒰 := hs_nhds hW_nhds
    rw [preimage_replicate_setOf_forall_mem] at hpre_mem
    have hbi : (⋃ i ∈ (Set.univ : Set (Fin (n + 1))), U i) ∈ 𝒰 := by
      simpa only [V, Set.biUnion_univ] using hpre_mem
    obtain ⟨i, -, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp hbi
    exact hU_notMem i hi
  obtain ⟨i, hi⟩ := hex
  refine ⟨g i, ?_, hi⟩
  have hmem : f (g i) ∈ Sym.map f (ofFn g) :=
    Sym.mem_map.mpr ⟨g i, mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩
  rw [hs_eq, Sym.mem_replicate] at hmem
  exact hmem.2

end MapFunctoriality

/-! ### Structural homeomorphisms and low-degree identifications -/

section HomeomorphCongr

variable {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ] {n : ℕ}

/-- A homeomorphism `e : α ≃ₜ β` induces a homeomorphism `Sym α n ≃ₜ Sym β n` via `Sym.map`. -/
def homeomorphCongr (e : α ≃ₜ β) : Sym α n ≃ₜ Sym β n where
  toEquiv := Sym.equivCongr e.toEquiv
  continuous_toFun := continuous_map e.continuous
  continuous_invFun := continuous_map e.continuous_symm

/-- Definitional unfolding of `PaperLib.Sym.homeomorphCongr`. -/
theorem homeomorphCongr_def (e : α ≃ₜ β) :
    homeomorphCongr (n := n) e =
      ⟨Sym.equivCongr e.toEquiv, continuous_map e.continuous,
        continuous_map e.continuous_symm⟩ := by
  rfl

/-- The underlying equivalence of `PaperLib.Sym.homeomorphCongr e` is `Sym.equivCongr e.toEquiv`. -/
@[simp, grind =]
theorem homeomorphCongr_toEquiv (e : α ≃ₜ β) :
    (homeomorphCongr (n := n) e).toEquiv = Sym.equivCongr e.toEquiv := by
  rfl

/-- Applying `PaperLib.Sym.homeomorphCongr e` evaluates `Sym.map e`. -/
@[simp, grind =]
theorem homeomorphCongr_apply (e : α ≃ₜ β) (s : Sym α n) :
    homeomorphCongr e s = Sym.map e s := by
  rfl

/-- The inverse of `PaperLib.Sym.homeomorphCongr e` is `PaperLib.Sym.homeomorphCongr e.symm`. -/
@[simp, grind =]
theorem homeomorphCongr_symm (e : α ≃ₜ β) :
    (homeomorphCongr (n := n) e).symm = homeomorphCongr e.symm := by
  rfl

/-- `PaperLib.Sym.homeomorphCongr` sends `Homeomorph.refl α` to `Homeomorph.refl (Sym α n)`. -/
@[simp]
theorem homeomorphCongr_refl :
    homeomorphCongr (Homeomorph.refl α) = Homeomorph.refl (Sym α n) :=
  Homeomorph.ext Sym.map_id'

/-- `PaperLib.Sym.homeomorphCongr` preserves composition (`Homeomorph.trans`) of
homeomorphisms. -/
@[simp]
theorem homeomorphCongr_trans (e₁ : α ≃ₜ β) (e₂ : β ≃ₜ γ) :
    homeomorphCongr (e₁.trans e₂) = (homeomorphCongr (n := n) e₁).trans (homeomorphCongr e₂) :=
  Homeomorph.ext fun s ↦ (Sym.map_map e₂ e₁ s).symm

end HomeomorphCongr

section HomeomorphAutHom

/-- The group homomorphism `(α ≃ₜ α) →* (Sym α n ≃ₜ Sym α n)` induced by
`PaperLib.Sym.homeomorphCongr`. -/
def homeomorphAutHom (α : Type*) [TopologicalSpace α] (n : ℕ) :
    (α ≃ₜ α) →* (Sym α n ≃ₜ Sym α n) where
  toFun := homeomorphCongr
  map_one' := homeomorphCongr_refl
  map_mul' e₁ e₂ := homeomorphCongr_trans e₂ e₁

/-- Definitional unfolding of `PaperLib.Sym.homeomorphAutHom`. -/
theorem homeomorphAutHom_def (α : Type*) [TopologicalSpace α] (n : ℕ) :
    homeomorphAutHom α n =
      ⟨⟨homeomorphCongr, homeomorphCongr_refl⟩, fun e₁ e₂ ↦ homeomorphCongr_trans e₂ e₁⟩ := by
  rfl

/-- Evaluating `PaperLib.Sym.homeomorphAutHom α n` at `e : α ≃ₜ α` yields
`PaperLib.Sym.homeomorphCongr e`. -/
@[simp, grind =]
theorem homeomorphAutHom_apply {α : Type*} [TopologicalSpace α] {n : ℕ} (e : α ≃ₜ α) :
    homeomorphAutHom α n e = homeomorphCongr e := by
  rfl

/-- In positive degree `n + 1`, the action homomorphism
`PaperLib.Sym.homeomorphAutHom α (n + 1) : (α ≃ₜ α) →* (Sym α (n + 1) ≃ₜ Sym α (n + 1))` is
injective. -/
theorem homeomorphAutHom_injective (α : Type*) [TopologicalSpace α] (n : ℕ) :
    Function.Injective (homeomorphAutHom α (n + 1)) := by
  intro e₁ e₂ h
  ext a
  have ha := DFunLike.congr_fun h (Sym.replicate (n + 1) a)
  simp only [homeomorphAutHom_apply, homeomorphCongr_apply, map_replicate] at ha
  exact (Sym.replicate_right_inj n.succ_ne_zero).mp ha

end HomeomorphAutHom

section CastHomeomorph

variable {α : Type*} [TopologicalSpace α] {m n k : ℕ}

/-- Degree-cast homeomorphism `Sym α m ≃ₜ Sym α n` associated with an equality `h : m = n`. -/
def castHomeomorph (h : m = n) : Sym α m ≃ₜ Sym α n where
  toEquiv := Sym.cast h
  continuous_toFun := by cases h; exact continuous_id
  continuous_invFun := by cases h; exact continuous_id

/-- Definitional unfolding of `PaperLib.Sym.castHomeomorph`. -/
theorem castHomeomorph_def (h : m = n) :
    castHomeomorph (α := α) h =
      ⟨Sym.cast h, by cases h; exact continuous_id, by cases h; exact continuous_id⟩ := by
  rfl

/-- Applying `PaperLib.Sym.castHomeomorph h` evaluates `Sym.cast h`. -/
@[simp, grind =]
theorem castHomeomorph_apply (h : m = n) (s : Sym α m) :
    castHomeomorph h s = Sym.cast h s := by
  rfl

/-- The inverse of `PaperLib.Sym.castHomeomorph h` is `PaperLib.Sym.castHomeomorph h.symm`. -/
@[simp, grind =]
theorem castHomeomorph_symm (h : m = n) :
    (castHomeomorph (α := α) h).symm = castHomeomorph h.symm := by
  rfl

/-- Casting along `rfl : n = n` yields `Homeomorph.refl (Sym α n)`. -/
@[simp]
theorem castHomeomorph_rfl :
    castHomeomorph (rfl : n = n) = Homeomorph.refl (Sym α n) :=
  Homeomorph.ext fun _ ↦ Sym.cast_rfl

/-- Composing degree-cast homeomorphisms corresponds to `Eq.trans`. -/
@[simp]
theorem castHomeomorph_trans (h₁ : m = n) (h₂ : n = k) :
    (castHomeomorph (α := α) h₁).trans (castHomeomorph h₂) = castHomeomorph (h₁.trans h₂) :=
  Homeomorph.ext fun _ ↦ Sym.cast_cast h₁ h₂

/-- The underlying equivalence of `PaperLib.Sym.castHomeomorph h` is `Sym.cast h`. -/
@[simp, grind =]
theorem castHomeomorph_toEquiv (h : m = n) :
    (castHomeomorph (α := α) h).toEquiv = Sym.cast h := by
  rfl

/-- The coerced function of `PaperLib.Sym.castHomeomorph h` is `Sym.cast h`. -/
@[simp]
theorem coe_castHomeomorph (h : m = n) :
    ⇑(castHomeomorph (α := α) h) = Sym.cast h := by
  rfl

end CastHomeomorph

section LowDegree

/-- The canonical homeomorphism `Sym α 0 ≃ₜ PUnit` identifying the zeroth symmetric power with a
point. -/
def zeroHomeomorph (α : Type*) [TopologicalSpace α] : Sym α 0 ≃ₜ PUnit where
  toFun _ := PUnit.unit
  invFun _ := Sym.nil
  left_inv s := (Sym.eq_nil_of_card_zero s).symm
  right_inv _ := rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- Definitional unfolding of `PaperLib.Sym.zeroHomeomorph`. -/
theorem zeroHomeomorph_def (α : Type*) [TopologicalSpace α] :
    zeroHomeomorph α =
      ⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ Sym.nil, fun s ↦ (Sym.eq_nil_of_card_zero s).symm,
        fun _ ↦ rfl⟩, continuous_const, continuous_const⟩ := by
  rfl

/-- `PaperLib.Sym.zeroHomeomorph α` sends every `0`-tuple to `PUnit.unit`. -/
@[simp, grind =]
theorem zeroHomeomorph_apply {α : Type*} [TopologicalSpace α] (s : Sym α 0) :
    zeroHomeomorph α s = PUnit.unit :=
  rfl

/-- The inverse of `PaperLib.Sym.zeroHomeomorph α` sends `u : PUnit` to `Sym.nil`. -/
@[simp, grind =]
theorem zeroHomeomorph_symm_apply {α : Type*} [TopologicalSpace α] (u : PUnit) :
    (zeroHomeomorph α).symm u = Sym.nil := by
  rfl

/-- The underlying equivalence of `Sym.oneHomeomorph (α := α)` is `Sym.oneEquiv`. -/
@[simp, grind =]
theorem oneHomeomorph_toEquiv (α : Type*) [TopologicalSpace α] :
    (_root_.Sym.oneHomeomorph (α := α)).toEquiv = Sym.oneEquiv :=
  Equiv.ext fun a ↦ _root_.Sym.oneHomeomorph_apply a

/-- `Sym.oneHomeomorph` sends `a : α` to the singleton unordered tuple `Sym.replicate 1 a`. -/
@[simp, grind =]
theorem oneHomeomorph_apply {α : Type*} [TopologicalSpace α] (a : α) :
    _root_.Sym.oneHomeomorph a = Sym.replicate 1 a := by
  apply Sym.coe_injective
  rw [Sym.coe_replicate, _root_.Sym.oneHomeomorph_apply, Sym.oneEquiv_apply, Sym.coe_mk]
  rfl

/-- The inverse of `Sym.oneHomeomorph` recovers `a` from `Sym.replicate 1 a`. -/
@[simp, grind =]
theorem oneHomeomorph_symm_apply {α : Type*} [TopologicalSpace α] (a : α) :
    (Sym.oneHomeomorph (α := α)).symm (Sym.replicate 1 a) = a := by
  rw [← oneHomeomorph_apply, Homeomorph.symm_apply_apply]

/-- As a map `α → Sym α 1`, `Sym.oneHomeomorph` coincides with `Sym.replicate 1`. -/
theorem oneHomeomorph_eq_replicate (α : Type*) [TopologicalSpace α] :
    (Sym.oneHomeomorph (α := α) : α → Sym α 1) = Sym.replicate 1 :=
  funext oneHomeomorph_apply

end LowDegree

/-! ### Domain-authentic non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness on `ℤ` (equipped with its discrete topology): the negation homeomorphism
acts nontrivially on `Sym ℤ 2` via `PaperLib.Sym.homeomorphAutHom ℤ 2`, sending `{1, 2}` to
`{-1, -2}` and witnessing `PaperLib.Sym.homeomorphAutHom ℤ 2 e ≠ 1`. -/
theorem exists_homeomorphAutHom_two_int_ne_one :
    ∃ e : ℤ ≃ₜ ℤ, (∀ x : ℤ, e x = -x) ∧
      homeomorphAutHom ℤ 2 e ((1 : ℤ) ::ₛ (2 : ℤ) ::ₛ Sym.nil) =
        (-1 : ℤ) ::ₛ (-2 : ℤ) ::ₛ Sym.nil ∧
      homeomorphAutHom ℤ 2 e ≠ 1 := by
  let e : ℤ ≃ₜ ℤ :=
    { toEquiv := Equiv.neg ℤ
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  refine ⟨e, fun _ ↦ rfl, rfl, fun h ↦ ?_⟩
  have he : e = 1 := homeomorphAutHom_injective ℤ 1 (by simpa only [map_one] using h)
  have h1 : e (1 : ℤ) = (1 : ℤ ≃ₜ ℤ) (1 : ℤ) := DFunLike.congr_fun he 1
  change (-1 : ℤ) = 1 at h1
  omega

/-- Negative witness on `Bool` equipped with the indiscrete topology `⊤`: `Bool` is nontrivial and
non-Hausdorff, and the diagonal image `Set.range (Sym.replicate 2 : Bool → Sym Bool 2)` is not
closed in `Sym Bool 2`, witnessing sharpness of `[T2Space α]` in
`PaperLib.Sym.isClosed_range_replicate`. -/
theorem not_isClosed_range_replicate_two_bool_top :
    ¬ @IsClosed (Sym Bool 2) (@instTopologicalSpace Bool 2 ⊤)
      (Set.range (Sym.replicate 2 : Bool → Sym Bool 2)) := by
  rw [@isClosed_range_replicate_succ_succ_iff Bool ⊤ 0]
  intro hT2
  obtain ⟨U, V, hU_open, hV_open, htrue, hfalse, hdisj⟩ :=
    (@t2Space_iff Bool ⊤).mp hT2 (by decide : (true : Bool) ≠ false)
  have hU_univ : U = Set.univ :=
    ((_root_.TopologicalSpace.isOpen_top_iff U).mp hU_open).resolve_left
      (Set.ne_empty_iff_nonempty.mpr ⟨true, htrue⟩)
  have hV_univ : V = Set.univ :=
    ((_root_.TopologicalSpace.isOpen_top_iff V).mp hV_open).resolve_left
      (Set.ne_empty_iff_nonempty.mpr ⟨false, hfalse⟩)
  rw [hU_univ, hV_univ, disjoint_self, Set.bot_eq_empty] at hdisj
  exact Set.notMem_empty true (hdisj ▸ Set.mem_univ true)

end PaperLib.Sym

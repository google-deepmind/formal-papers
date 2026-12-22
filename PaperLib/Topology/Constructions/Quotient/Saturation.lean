module

public import Mathlib.Order.Setoid.Basic

/-!
# Saturated Subsets of Equivalence Relations and Map Kernels

This module develops the set-theoretic and order-theoretic calculus of saturated subsets with
respect to equivalence relations (`Setoid`) and map kernels (`Setoid.ker`).

## Main definitions

- `PaperLib.Setoid.IsSaturated`: predicate asserting that `U : Set G` is union-of-classes saturated
  under `s : Setoid G`.
- `PaperLib.Setoid.saturatedSetOrderIso`: canonical order isomorphism
  `{U : Set G // PaperLib.Setoid.IsSaturated s U} ≃o Set (Quotient s)`.
- `PaperLib.Setoid.finThreePartitionSetoid`: concrete equivalence relation partitioning `Fin 3` into
  `{0, 1}` and `{2}`.

## Main results

- `PaperLib.Setoid.isSaturated_ker_iff_preimage_image_eq`,
  `PaperLib.Setoid.isSaturated_ker_iff_exists_preimage`,
  `PaperLib.Setoid.isSaturated_ker_iff_existsUnique_preimage_of_surjective`: preimage-image and
  preimage-realizability characterizations for `Setoid.ker f`.
- `PaperLib.Setoid.isSaturated_iff_preimage_image_eq`,
  `PaperLib.Setoid.isSaturated_iff_exists_preimage_quotientMk`,
  `PaperLib.Setoid.isSaturated_iff_existsUnique_preimage_quotientMk`: preimage-image and
  preimage-realizability characterizations for `Quotient.mk s`.
- `PaperLib.Setoid.IsSaturated.disjoint_image_iff_of_ker`,
  `PaperLib.Setoid.IsSaturated.disjoint_image_quotientMk_iff`,
  `PaperLib.Setoid.IsSaturated.image_quotientMk_compl`,
  `PaperLib.Setoid.IsSaturated.image_quotientMk_inter`: preservation of disjointness, complements,
  and binary intersections under images of saturated subsets.
- `PaperLib.Setoid.IsSaturated.anti`, `PaperLib.Setoid.isSaturated_bot`,
  `PaperLib.Setoid.isSaturated_top_iff`: antitonicity in the equivalence relation, extremal
  characterizations, and complete Boolean closure under lattice operations.
- `PaperLib.Setoid.exists_nontrivial_isSaturated`,
  `PaperLib.Setoid.exists_nontrivial_not_isSaturated`: nontrivial positive and negative saturation
  witnesses on `Fin 3`.

## References

- N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann; Addison-Wesley, 1966.
- R. Engelking, *General Topology*, Heldermann Verlag, 1989, ISBN 3-88538-006-4.
- J. R. Munkres, *Topology*, Prentice Hall, 2000, ISBN 0-13-181629-2.
-/

public section

namespace PaperLib.Setoid

section Core

variable {G : Type*}

/-- A subset $U \subseteq G$ is saturated with respect to an equivalence relation $s$ on $G$ if
membership in $U$ is invariant under $s$-equivalence: whenever $s\,x\,y$ and $x \in U$, also
$y \in U$. -/
@[expose]
def IsSaturated (s : _root_.Setoid G) (U : Set G) : Prop :=
  ∀ ⦃x y : G⦄, s x y → x ∈ U → y ∈ U

/-- Unfolding equivalence characterizing `PaperLib.Setoid.IsSaturated`. -/
@[grind =]
theorem isSaturated_iff {s : _root_.Setoid G} {U : Set G} :
    IsSaturated s U ↔ ∀ ⦃x y : G⦄, s x y → x ∈ U → y ∈ U :=
  Iff.rfl

end Core

section Kernel

variable {G H : Type*}

/-- A subset $U \subseteq G$ is saturated for $\mathrm{ker}\, f$ if and only if $f^{-1}(f(U)) = U$.
-/
theorem isSaturated_ker_iff_preimage_image_eq (f : G → H) (U : Set G) :
    IsSaturated (_root_.Setoid.ker f) U ↔ f ⁻¹' (f '' U) = U := by
  constructor
  · intro hU
    ext y
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hU hxy hx, fun hy ↦ ⟨y, hy, rfl⟩⟩
  · intro h x y hxy hx
    rw [← h]
    exact ⟨x, hx, hxy⟩

/-- If $U \subseteq G$ is saturated for $\mathrm{ker}\, f$, then $f^{-1}(f(U)) = U$. -/
theorem IsSaturated.preimage_image_of_ker {f : G → H} {U : Set G}
    (hU : IsSaturated (_root_.Setoid.ker f) U) :
    f ⁻¹' (f '' U) = U :=
  (isSaturated_ker_iff_preimage_image_eq f U).mp hU

/-- Every preimage $f^{-1}(W)$ under $f : G \to H$ is saturated for $\mathrm{ker}\, f$. -/
@[simp]
theorem isSaturated_ker_preimage (f : G → H) (W : Set H) :
    IsSaturated (_root_.Setoid.ker f) (f ⁻¹' W) := by
  intro x y hxy hx
  change f _ ∈ W at hx ⊢
  rwa [← _root_.Setoid.ker_def.mp hxy]

/-- A subset $U \subseteq G$ is saturated for $\mathrm{ker}\, f$ if and only if $U = f^{-1}(W)$ for
some subset $W \subseteq H$. -/
theorem isSaturated_ker_iff_exists_preimage (f : G → H) (U : Set G) :
    IsSaturated (_root_.Setoid.ker f) U ↔ ∃ W : Set H, f ⁻¹' W = U :=
  ⟨fun hU ↦ ⟨f '' U, hU.preimage_image_of_ker⟩, fun ⟨W, hW⟩ ↦ hW ▸ isSaturated_ker_preimage f W⟩

/-- For a surjective map $f : G \to H$, a subset $U \subseteq G$ is saturated for $\mathrm{ker}\, f$
if and only if $U = f^{-1}(W)$ for a unique subset $W \subseteq H$ (namely $W = f(U)$). -/
theorem isSaturated_ker_iff_existsUnique_preimage_of_surjective {f : G → H}
    (hf : Function.Surjective f) (U : Set G) :
    IsSaturated (_root_.Setoid.ker f) U ↔ ∃! W : Set H, f ⁻¹' W = U :=
  ⟨fun hU ↦ ⟨f '' U, hU.preimage_image_of_ker, fun W hW ↦ by
      refine Set.ext fun y ↦ ⟨fun hy ↦ ?_, fun ⟨z, hz, hzy⟩ ↦ ?_⟩
      · rcases hf y with ⟨x, rfl⟩
        exact ⟨x, hW ▸ hy, rfl⟩
      · rw [← hW] at hz
        exact hzy ▸ hz⟩,
    fun ⟨W, hW, _⟩ ↦ hW ▸ isSaturated_ker_preimage f W⟩

/-- If $U \subseteq G$ is saturated for $\mathrm{ker}\, f$ and disjoint from $V \subseteq G$, then
$f(U)$ and $f(V)$ are disjoint in $H$. -/
theorem IsSaturated.disjoint_image_of_ker {f : G → H} {U V : Set G}
    (hU : IsSaturated (_root_.Setoid.ker f) U) (hd : Disjoint U V) :
    Disjoint (f '' U) (f '' V) := by
  rw [Set.disjoint_image_right, hU.preimage_image_of_ker]
  exact hd

/-- If $U \subseteq G$ is saturated for $\mathrm{ker}\, f$, then $f(U)$ and $f(V)$ are disjoint in
$H$ if and only if $U$ and $V$ are disjoint in $G$. -/
theorem IsSaturated.disjoint_image_iff_of_ker {f : G → H} {U V : Set G}
    (hU : IsSaturated (_root_.Setoid.ker f) U) :
    Disjoint (f '' U) (f '' V) ↔ Disjoint U V := by
  rw [Set.disjoint_image_right, hU.preimage_image_of_ker]

/-- If $V \subseteq G$ is saturated for $\mathrm{ker}\, f$, then $f(U)$ and $f(V)$ are disjoint in
$H$ if and only if $U$ and $V$ are disjoint in $G$. -/
theorem IsSaturated.disjoint_image_iff_of_ker_right {f : G → H} {U V : Set G}
    (hV : IsSaturated (_root_.Setoid.ker f) V) :
    Disjoint (f '' U) (f '' V) ↔ Disjoint U V := by
  rw [disjoint_comm, hV.disjoint_image_iff_of_ker, disjoint_comm]

end Kernel

section QuotientCalculus

variable {G : Type*}

private lemma ker_quotientMk (s : _root_.Setoid G) : _root_.Setoid.ker (Quotient.mk s) = s :=
  _root_.Setoid.ext fun _ _ ↦ Quotient.eq

/-- A subset $U \subseteq G$ is $s$-saturated if and only if it coincides with the preimage under
`Quotient.mk s` of its quotient image. -/
theorem isSaturated_iff_preimage_image_eq (s : _root_.Setoid G) (U : Set G) :
    IsSaturated s U ↔ Quotient.mk s ⁻¹' (Quotient.mk s '' U) = U := by
  have h := isSaturated_ker_iff_preimage_image_eq (Quotient.mk s) U
  rwa [ker_quotientMk] at h

/-- If $U \subseteq G$ is $s$-saturated, the preimage under `Quotient.mk s` of its quotient image
equals $U$. -/
theorem IsSaturated.preimage_image_quotientMk {s : _root_.Setoid G} {U : Set G}
    (hU : IsSaturated s U) :
    Quotient.mk s ⁻¹' (Quotient.mk s '' U) = U :=
  (isSaturated_iff_preimage_image_eq s U).mp hU

/-- Every preimage under `Quotient.mk s` of a subset of `Quotient s` is $s$-saturated. -/
@[simp]
theorem isSaturated_preimage_quotientMk (s : _root_.Setoid G) (W : Set (Quotient s)) :
    IsSaturated s (Quotient.mk s ⁻¹' W) := by
  have h := isSaturated_ker_preimage (Quotient.mk s) W
  rwa [ker_quotientMk] at h

/-- A subset $U \subseteq G$ is $s$-saturated if and only if it is the preimage under
`Quotient.mk s` of some subset $W$ of `Quotient s`. -/
theorem isSaturated_iff_exists_preimage_quotientMk (s : _root_.Setoid G) (U : Set G) :
    IsSaturated s U ↔ ∃ W : Set (Quotient s), Quotient.mk s ⁻¹' W = U := by
  have h := isSaturated_ker_iff_exists_preimage (Quotient.mk s) U
  rwa [ker_quotientMk] at h

/-- A subset $U \subseteq G$ is $s$-saturated if and only if it is the preimage under
`Quotient.mk s` of a unique subset $W$ of `Quotient s`. -/
theorem isSaturated_iff_existsUnique_preimage_quotientMk (s : _root_.Setoid G) (U : Set G) :
    IsSaturated s U ↔ ∃! W : Set (Quotient s), Quotient.mk s ⁻¹' W = U := by
  have h :=
    isSaturated_ker_iff_existsUnique_preimage_of_surjective (Quotient.mk_surjective (s := s)) U
  rwa [ker_quotientMk] at h

/-- If $U \subseteq G$ is $s$-saturated and disjoint from $V \subseteq G$, then their images in
`Quotient s` are disjoint. -/
theorem IsSaturated.disjoint_image_quotientMk {s : _root_.Setoid G} {U V : Set G}
    (hU : IsSaturated s U) (hd : Disjoint U V) :
    Disjoint (Quotient.mk s '' U) (Quotient.mk s '' V) := by
  have hker : IsSaturated (_root_.Setoid.ker (Quotient.mk s)) U := by rwa [ker_quotientMk]
  exact hker.disjoint_image_of_ker hd

/-- If $U \subseteq G$ is $s$-saturated, then the quotient images of $U$ and $V$ are disjoint if and
only if $U$ and $V$ are disjoint. -/
@[simp, grind =]
theorem IsSaturated.disjoint_image_quotientMk_iff {s : _root_.Setoid G} {U V : Set G}
    (hU : IsSaturated s U) :
    Disjoint (Quotient.mk s '' U) (Quotient.mk s '' V) ↔ Disjoint U V := by
  have hker : IsSaturated (_root_.Setoid.ker (Quotient.mk s)) U := by rwa [ker_quotientMk]
  exact hker.disjoint_image_iff_of_ker

/-- For an $s$-saturated subset $U \subseteq G$, `Quotient.mk s` commutes with complementation on
$U$. -/
theorem IsSaturated.image_quotientMk_compl {s : _root_.Setoid G} {U : Set G}
    (hU : IsSaturated s U) :
    Quotient.mk s '' Uᶜ = (Quotient.mk s '' U)ᶜ := by
  refine Set.ext (Quotient.ind fun x ↦ ?_)
  simp only [Set.mem_image, Set.mem_compl_iff, not_exists, not_and]
  exact ⟨fun ⟨y, hy, hyx⟩ z hz hzx ↦ hy (hU (Quotient.eq.mp (hzx.trans hyx.symm)) hz),
    fun h ↦ ⟨x, fun hx ↦ h x hx rfl, rfl⟩⟩

/-- If $U \subseteq G$ is $s$-saturated, then `Quotient.mk s` preserves the intersection $U \cap V$
with any subset $V \subseteq G$. -/
theorem IsSaturated.image_quotientMk_inter {s : _root_.Setoid G} {U V : Set G}
    (hU : IsSaturated s U) :
    Quotient.mk s '' (U ∩ V) = Quotient.mk s '' U ∩ Quotient.mk s '' V := by
  ext q
  simp only [Set.mem_image, Set.mem_inter_iff]
  refine ⟨fun ⟨x, ⟨hxU, hxV⟩, hxq⟩ ↦ ⟨⟨x, hxU, hxq⟩, ⟨x, hxV, hxq⟩⟩, ?_⟩
  rintro ⟨⟨x, hxU, rfl⟩, ⟨y, hyV, hyx⟩⟩
  exact ⟨y, ⟨hU (Quotient.eq.mp hyx.symm) hxU, hyV⟩, hyx⟩

end QuotientCalculus

section LatticeClosure

variable {G : Type*}

/-- Saturation is antitone in the equivalence relation: if $s_1 \le s_2$, every $s_2$-saturated
subset is $s_1$-saturated. -/
theorem IsSaturated.anti {s₁ s₂ : _root_.Setoid G} {U : Set G}
    (hle : s₁ ≤ s₂) (hU : IsSaturated s₂ U) :
    IsSaturated s₁ U :=
  fun _ _ hxy hx ↦ hU (hle hxy) hx

/-- Every subset of $G$ is saturated with respect to the discrete equivalence relation $\bot$. -/
@[simp]
theorem isSaturated_bot (U : Set G) : IsSaturated (⊥ : _root_.Setoid G) U := by
  intro x y hxy hx
  rw [_root_.Setoid.bot_def] at hxy
  exact hxy ▸ hx

/-- A subset $U \subseteq G$ is saturated with respect to the indiscrete equivalence relation $\top$
if and only if $U = \emptyset$ or $U = G$. -/
theorem isSaturated_top_iff (U : Set G) :
    IsSaturated (⊤ : _root_.Setoid G) U ↔ U = ∅ ∨ U = Set.univ := by
  constructor
  · intro hU
    by_cases h : ∃ x, x ∈ U
    · rcases h with ⟨x, hx⟩
      exact Or.inr (Set.ext fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ hU trivial hx⟩)
    · exact Or.inl (Set.ext fun x ↦ ⟨fun hx ↦ False.elim (h ⟨x, hx⟩), False.elim⟩)
  · rintro (rfl | rfl) <;> intro _ _ _ hx <;> exact hx

/-- The empty subset $\emptyset \subseteq G$ is saturated for every equivalence relation $s$. -/
@[simp]
theorem isSaturated_empty (s : _root_.Setoid G) : IsSaturated s ∅ :=
  fun _ _ _ hx ↦ hx

/-- The whole carrier `Set.univ` is saturated for every equivalence relation $s$. -/
@[simp]
theorem isSaturated_univ (s : _root_.Setoid G) : IsSaturated s Set.univ :=
  fun _ _ _ hx ↦ hx

/-- The complement of an $s$-saturated subset is $s$-saturated. -/
theorem IsSaturated.compl {s : _root_.Setoid G} {U : Set G} (hU : IsSaturated s U) :
    IsSaturated s Uᶜ :=
  fun _ _ hxy hx hy ↦ hx (hU (s.symm' hxy) hy)

/-- A subset's complement $U^c$ is $s$-saturated if and only if $U$ is $s$-saturated. -/
@[simp, grind =]
theorem isSaturated_compl_iff (s : _root_.Setoid G) (U : Set G) :
    IsSaturated s Uᶜ ↔ IsSaturated s U :=
  ⟨fun h ↦ compl_compl U ▸ h.compl, IsSaturated.compl⟩

/-- Binary intersection of $s$-saturated subsets is $s$-saturated. -/
theorem IsSaturated.inter {s : _root_.Setoid G} {U V : Set G}
    (hU : IsSaturated s U) (hV : IsSaturated s V) :
    IsSaturated s (U ∩ V) :=
  fun _ _ hxy ⟨hxU, hxV⟩ ↦ ⟨hU hxy hxU, hV hxy hxV⟩

/-- Binary union of $s$-saturated subsets is $s$-saturated. -/
theorem IsSaturated.union {s : _root_.Setoid G} {U V : Set G}
    (hU : IsSaturated s U) (hV : IsSaturated s V) :
    IsSaturated s (U ∪ V) :=
  fun _ _ hxy hx ↦ hx.elim (fun hxU ↦ Or.inl (hU hxy hxU)) (fun hxV ↦ Or.inr (hV hxy hxV))

/-- Set difference of $s$-saturated subsets is $s$-saturated. -/
theorem IsSaturated.sdiff {s : _root_.Setoid G} {U V : Set G}
    (hU : IsSaturated s U) (hV : IsSaturated s V) :
    IsSaturated s (U \ V) :=
  fun _ _ hxy ⟨hxU, hxV⟩ ↦ ⟨hU hxy hxU, fun hyV ↦ hxV (hV (s.symm' hxy) hyV)⟩

/-- Arbitrary set-indexed intersection $\bigcap_0 \mathcal{A}$ of $s$-saturated subsets is
$s$-saturated. -/
theorem isSaturated_sInter (s : _root_.Setoid G) {𝒜 : Set (Set G)}
    (h𝒜 : ∀ S ∈ 𝒜, IsSaturated s S) :
    IsSaturated s (⋂₀ 𝒜) :=
  fun _ _ hxy hx S hS ↦ h𝒜 S hS hxy (hx S hS)

/-- Arbitrary set-indexed union $\bigcup_0 \mathcal{A}$ of $s$-saturated subsets is $s$-saturated.
-/
theorem isSaturated_sUnion (s : _root_.Setoid G) {𝒜 : Set (Set G)}
    (h𝒜 : ∀ S ∈ 𝒜, IsSaturated s S) :
    IsSaturated s (⋃₀ 𝒜) :=
  fun _ _ hxy ⟨S, hS, hxS⟩ ↦ ⟨S, hS, h𝒜 S hS hxy hxS⟩

/-- Arbitrary indexed intersection $\bigcap_i f_i$ of $s$-saturated subsets is $s$-saturated. -/
theorem isSaturated_iInter (s : _root_.Setoid G) {ι : Sort*} {f : ι → Set G}
    (hf : ∀ i, IsSaturated s (f i)) :
    IsSaturated s (⋂ i, f i) := by
  intro x y hxy hx
  rw [Set.mem_iInter] at hx ⊢
  exact fun i ↦ hf i hxy (hx i)

/-- Arbitrary indexed union $\bigcup_i f_i$ of $s$-saturated subsets is $s$-saturated. -/
theorem isSaturated_iUnion (s : _root_.Setoid G) {ι : Sort*} {f : ι → Set G}
    (hf : ∀ i, IsSaturated s (f i)) :
    IsSaturated s (⋃ i, f i) := by
  intro x y hxy hx
  rw [Set.mem_iUnion] at hx ⊢
  rcases hx with ⟨i, hxi⟩
  exact ⟨i, hf i hxy hxi⟩

end LatticeClosure

section OrderIso

variable {G : Type*}

/-- Canonical order isomorphism between the poset of $s$-saturated subsets of $G$ and `Set
(Quotient s)`, given forward by direct image under `Quotient.mk s` and backward by preimage. -/
def saturatedSetOrderIso (s : _root_.Setoid G) :
    {U : Set G // IsSaturated s U} ≃o Set (Quotient s) where
  toFun U := Quotient.mk s '' U.val
  invFun W := ⟨Quotient.mk s ⁻¹' W, isSaturated_preimage_quotientMk s W⟩
  left_inv U := Subtype.ext U.property.preimage_image_quotientMk
  right_inv W := Set.image_preimage_eq W Quotient.mk_surjective
  map_rel_iff' {U V} := by
    change Quotient.mk s '' U.val ⊆ Quotient.mk s '' V.val ↔ U.val ⊆ V.val
    rw [Set.image_subset_iff, V.property.preimage_image_quotientMk]

/-- Applying `PaperLib.Setoid.saturatedSetOrderIso` sends a saturated subset $U$ to
`Quotient.mk s '' U.1`. -/
@[simp, grind =]
theorem saturatedSetOrderIso_apply (s : _root_.Setoid G) (U : {U : Set G // IsSaturated s U}) :
    saturatedSetOrderIso s U = Quotient.mk s '' U.val := by
  rfl

/-- Applying `(PaperLib.Setoid.saturatedSetOrderIso s).symm` sends $W$ to the saturated preimage
subtype element `⟨Quotient.mk s ⁻¹' W, _⟩`. -/
@[grind =]
theorem saturatedSetOrderIso_symm_apply (s : _root_.Setoid G) (W : Set (Quotient s)) :
    (saturatedSetOrderIso s).symm W =
      ⟨Quotient.mk s ⁻¹' W, isSaturated_preimage_quotientMk s W⟩ := by
  rfl

/-- Underlying set of `(PaperLib.Setoid.saturatedSetOrderIso s).symm W` is
`Quotient.mk s ⁻¹' W`. -/
@[simp, grind =]
theorem coe_saturatedSetOrderIso_symm_apply (s : _root_.Setoid G) (W : Set (Quotient s)) :
    ((saturatedSetOrderIso s).symm W : Set G) = Quotient.mk s ⁻¹' W := by
  rfl

end OrderIso

section Witnesses

/-- Equivalence relation on $\mathrm{Fin}\, 3$ partitioning $\{0, 1, 2\}$ into the two classes
$\{0, 1\}$ and $\{2\}$. -/
def finThreePartitionSetoid : _root_.Setoid (Fin 3) where
  r x y := x = 2 ↔ y = 2
  iseqv := ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Relation characterization for `PaperLib.Setoid.finThreePartitionSetoid`: two elements of
$\mathrm{Fin}\, 3$ are equivalent if and only if they agree on equality with $2$. -/
@[simp, grind =]
theorem finThreePartitionSetoid_rel (x y : Fin 3) :
    finThreePartitionSetoid x y ↔ (x = 2 ↔ y = 2) :=
  Iff.rfl

/-- Elements $0$ and $2$ lie in distinct equivalence classes of
`PaperLib.Setoid.finThreePartitionSetoid`. -/
theorem not_finThreePartitionSetoid_zero_two : ¬ finThreePartitionSetoid 0 2 := by
  rw [finThreePartitionSetoid_rel]
  decide

/-- Singleton $\{2\} \subseteq \mathrm{Fin}\, 3$ is saturated under
`PaperLib.Setoid.finThreePartitionSetoid`. -/
theorem isSaturated_finThreePartitionSetoid_singleton_two :
    IsSaturated finThreePartitionSetoid ({2} : Set (Fin 3)) := by
  intro x y hxy hx
  rw [Set.mem_singleton_iff] at hx ⊢
  exact ((finThreePartitionSetoid_rel x y).mp hxy).mp hx

/-- Singleton $\{0\} \subseteq \mathrm{Fin}\, 3$ is not saturated under
`PaperLib.Setoid.finThreePartitionSetoid`, since $0$ and $1$ are equivalent while
$1 \notin \{0\}$. -/
theorem not_isSaturated_finThreePartitionSetoid_singleton_zero :
    ¬ IsSaturated finThreePartitionSetoid ({0} : Set (Fin 3)) := by
  intro h
  have h01 : finThreePartitionSetoid 0 1 := by
    rw [finThreePartitionSetoid_rel]
    decide
  have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h h01 (Set.mem_singleton 0)
  exact absurd (Set.mem_singleton_iff.mp h1) (by decide)

/-- Positive nontrivial witness for `PaperLib.Setoid.IsSaturated`: on the nontrivial carrier
$\mathrm{Fin}\, 3$, $\{2\}$ is nonempty, proper, and saturated for
`PaperLib.Setoid.finThreePartitionSetoid`. -/
theorem exists_nontrivial_isSaturated :
    ∃ (G : Type) (_ : Nontrivial G) (s : _root_.Setoid G) (U : Set G),
      U.Nonempty ∧ U ≠ Set.univ ∧ IsSaturated s U := by
  refine ⟨Fin 3, ⟨0, 2, by decide⟩, finThreePartitionSetoid, {2}, ⟨2, Set.mem_singleton 2⟩, ?_,
    isSaturated_finThreePartitionSetoid_singleton_two⟩
  intro h
  have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := h.symm ▸ Set.mem_univ 0
  exact absurd (Set.mem_singleton_iff.mp h0) (by decide)

/-- Negative nontrivial witness for `PaperLib.Setoid.IsSaturated`: on the nontrivial carrier
$\mathrm{Fin}\, 3$, $\{0\}$ is not saturated for `PaperLib.Setoid.finThreePartitionSetoid`. -/
theorem exists_nontrivial_not_isSaturated :
    ∃ (G : Type) (_ : Nontrivial G) (s : _root_.Setoid G) (U : Set G), ¬ IsSaturated s U :=
  ⟨Fin 3, ⟨0, 2, by decide⟩, finThreePartitionSetoid, {0},
    not_isSaturated_finThreePartitionSetoid_singleton_zero⟩

end Witnesses

end PaperLib.Setoid

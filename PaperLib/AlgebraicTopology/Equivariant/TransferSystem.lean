module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Order.Closure
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Max

/-!
# Equivariant Transfer Systems, Saturated Hulls, Compatible Pairs, and Chain Enumeration

Combinatorial theory of equivariant transfer systems on subgroup lattices of groups and on
meet-semilattices, Rubin's one-step saturated hull formula, compatible pairs for bi-incomplete
Tambara functors, commutative-group lattice bridges, and Catalan enumeration on finite chains.

## Literature

* J. Rubin, *Combinatorial $N_\infty$ operads*, Algebr. Geom. Topol. **21** (2021), 3513–3568.
* J. Rubin, *Detecting Steiner and linear isometries operads*, Glasg. Math. J. **63** (2021),
  307–342.
* S. Balchin, D. Barnes, and C. Roitzheim, *$N_\infty$-operads and associahedra*, Pacific J.
  Math. **315** (2021), 285–304.
* A. J. Blumberg and M. A. Hill, *Bi-incomplete Tambara functors*, London Math. Soc. Lecture
  Note Ser. **474**, Cambridge Univ. Press (2022), 276–313.
* M. A. Hill, J. Meng, and N. Li, *Counting compatible indexing systems for $C_{p^n}$*, Orbita
  Mathematicae **1** (2023), 37–58.

## Main declarations

* `AlgebraicTopology.IsTransferSystem`, `AlgebraicTopology.TransferSystem`,
  `AlgebraicTopology.TransferSystem.instCompleteLattice`,
  `AlgebraicTopology.TransferSystem.orderIsoOfMulEquiv`.
* `AlgebraicTopology.TransferSystem.IsSaturated`,
  `AlgebraicTopology.TransferSystem.saturatedHull`,
  `AlgebraicTopology.TransferSystem.saturatedHull_rel_iff`,
  `AlgebraicTopology.TransferSystem.saturatedHullClosure`,
  `AlgebraicTopology.TransferSystem.IsCompatiblePair`.
* `AlgebraicTopology.IsLatticeTransferSystem`, `AlgebraicTopology.LatticeTransferSystem`,
  `AlgebraicTopology.LatticeTransferSystem.orderIsoOfOrderIso`,
  `AlgebraicTopology.TransferSystem.orderIsoLatticeTransferSystem`,
  `AlgebraicTopology.TransferSystem.orderIsoOfSubgroupOrderIso`,
  `AlgebraicTopology.LatticeTransferSystem.isCompatiblePair_iff_saturatedHull_le`.
* `AlgebraicTopology.LatticeTransferSystem.finPivotEquiv`,
  `AlgebraicTopology.LatticeTransferSystem.finDecompEquiv`,
  `AlgebraicTopology.LatticeTransferSystem.natCard_fin`,
  `AlgebraicTopology.LatticeTransferSystem.finThreeNonSaturated`.

## References

* Kristen Mazur, Angelica M. Osorno, Constanze Roitzheim, Rekha Santhanam, Danika Van Niel, et
  al., *Uniquely compatible transfer systems for cyclic groups of order $p^rq^s$*,
  arXiv:2401.13523 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace AlgebraicTopology

/-! ### 1. Equivariant Transfer Systems on Groups -/

/-- Predicate characterizing when a binary relation `rel` on `Subgroup G` forms an equivariant
transfer system: subgroup refinement, reflexivity, transitivity, intersection restriction, and
conjugation invariance. -/
def IsTransferSystem {G : Type*} [Group G] (rel : Subgroup G → Subgroup G → Prop) : Prop :=
  (∀ {K H : Subgroup G}, rel K H → K ≤ H) ∧ (∀ H : Subgroup G, rel H H) ∧
    (∀ {L K H : Subgroup G}, rel L K → rel K H → rel L H) ∧
    (∀ {K H : Subgroup G} (L : Subgroup G), rel K H → rel (K ⊓ L) (H ⊓ L)) ∧
    (∀ {K H : Subgroup G} (g : G), rel K H →
      rel (K.map (MulAut.conj g).toMonoidHom) (H.map (MulAut.conj g).toMonoidHom))

/-- Unfolding characterization of `IsTransferSystem`. -/
theorem isTransferSystem_def {G : Type*} [Group G] (rel : Subgroup G → Subgroup G → Prop) :
    IsTransferSystem rel ↔
      (∀ {K H : Subgroup G}, rel K H → K ≤ H) ∧ (∀ H : Subgroup G, rel H H) ∧
        (∀ {L K H : Subgroup G}, rel L K → rel K H → rel L H) ∧
        (∀ {K H : Subgroup G} (L : Subgroup G), rel K H → rel (K ⊓ L) (H ⊓ L)) ∧
        (∀ {K H : Subgroup G} (g : G), rel K H →
          rel (K.map (MulAut.conj g).toMonoidHom) (H.map (MulAut.conj g).toMonoidHom)) := by rfl

/-- A transfer system on a group `G` is a wide subcategory of `Subgroup G` closed under
restriction along intersections and under conjugation. -/
@[expose] def TransferSystem (G : Type*) [Group G] : Type _ :=
  { rel : Subgroup G → Subgroup G → Prop // IsTransferSystem rel }

namespace TransferSystem

section Basic
variable {G : Type*} [Group G]

/-- Underlying binary transfer relation `K → H` on `Subgroup G`. -/
@[expose] def rel (T : TransferSystem G) : Subgroup G → Subgroup G → Prop := T.val

/-- Constructor packaging a relation on `Subgroup G` and the five transfer-system axioms. -/
def mk (rel : Subgroup G → Subgroup G → Prop)
    (le_of_rel : ∀ {K H : Subgroup G}, rel K H → K ≤ H) (refl : ∀ H : Subgroup G, rel H H)
    (trans : ∀ {L K H : Subgroup G}, rel L K → rel K H → rel L H)
    (res : ∀ {K H : Subgroup G} (L : Subgroup G), rel K H → rel (K ⊓ L) (H ⊓ L))
    (conj : ∀ {K H : Subgroup G} (g : G), rel K H →
      rel (K.map (MulAut.conj g).toMonoidHom) (H.map (MulAut.conj g).toMonoidHom)) :
    TransferSystem G := ⟨rel, by exact ⟨le_of_rel, refl, trans, res, conj⟩⟩

@[simp] theorem mk_rel (r : Subgroup G → Subgroup G → Prop) (h₁ h₂ h₃ h₄ h₅)
    {K H : Subgroup G} : (mk r h₁ h₂ h₃ h₄ h₅).rel K H ↔ r K H := by rfl

/-- Extensionality of transfer systems by pointwise equivalence of transfer relations. -/
@[ext] theorem ext {T₁ T₂ : TransferSystem G}
    (h : ∀ K H : Subgroup G, T₁.rel K H ↔ T₂.rel K H) : T₁ = T₂ :=
  Subtype.ext (funext fun K ↦ funext fun H ↦ propext (h K H))

/-- Every admissible transfer `K → H` refines subgroup inclusion `K ≤ H`. -/
theorem le_of_rel (T : TransferSystem G) {K H : Subgroup G} : T.rel K H → K ≤ H := T.property.1

/-- Reflexivity: `H → H` for every subgroup `H` of `G`. -/
theorem refl (T : TransferSystem G) (H : Subgroup G) : T.rel H H := T.property.2.1 H

/-- Transitivity: `L → K` and `K → H` compose to `L → H`. -/
theorem trans (T : TransferSystem G) {L K H : Subgroup G} :
    T.rel L K → T.rel K H → T.rel L H := T.property.2.2.1

/-- Restriction along intersections: `K → H` restricts to `K ⊓ L → H ⊓ L`. -/
theorem res (T : TransferSystem G) {K H : Subgroup G} (L : Subgroup G) :
    T.rel K H → T.rel (K ⊓ L) (H ⊓ L) := T.property.2.2.2.1 L

/-- Conjugation invariance: `K → H` maps to `g K g⁻¹ → g H g⁻¹` for every `g : G`. -/
theorem conj (T : TransferSystem G) {K H : Subgroup G} (g : G) : T.rel K H →
    T.rel (K.map (MulAut.conj g).toMonoidHom) (H.map (MulAut.conj g).toMonoidHom) :=
  T.property.2.2.2.2 g

/-- Mutual transfers between two subgroups force equality. -/
theorem antisymm {T : TransferSystem G} {K H : Subgroup G}
    (h1 : T.rel K H) (h2 : T.rel H K) : K = H :=
  le_antisymm (T.le_of_rel h1) (T.le_of_rel h2)

/-- Restricting a transfer `K → H` along `M ≤ H` yields `K ⊓ M → M`. -/
theorem res_of_le {T : TransferSystem G} {K H M : Subgroup G}
    (hM : M ≤ H) (hKH : T.rel K H) : T.rel (K ⊓ M) M := by
  have h := T.res M hKH; rwa [inf_eq_right.mpr hM] at h

/-- If `L ≤ K ≤ H` and `L → H` in `T`, then `L → K` in `T`. -/
theorem rel_of_le_of_rel {T : TransferSystem G} {L K H : Subgroup G}
    (hLK : L ≤ K) (hKH : K ≤ H) (hLH : T.rel L H) : T.rel L K := by
  have h := T.res_of_le hKH hLH; rwa [inf_eq_left.mpr hLK] at h

/-- Transfer systems on `G` are ordered by inclusion of transfer relations. -/
instance instPartialOrder : PartialOrder (TransferSystem G) where
  le T T' := ∀ ⦃K H : Subgroup G⦄, T.rel K H → T'.rel K H
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun K H ↦ ⟨@h₁ K H, @h₂ K H⟩

/-- Unfolding characterization of the partial order on `TransferSystem G`. -/
theorem le_def {T T' : TransferSystem G} :
    T ≤ T' ↔ ∀ ⦃K H : Subgroup G⦄, T.rel K H → T'.rel K H := by rfl

/-- Monotonicity of `TransferSystem.rel` in the transfer system argument. -/
theorem rel_mono {T T' : TransferSystem G} (h : T ≤ T') {K H : Subgroup G}
    (hrel : T.rel K H) : T'.rel K H := h hrel

/-- Infimum of a set of transfer systems on `G`. -/
instance instInfSet : InfSet (TransferSystem G) where
  sInf S := mk (fun K H ↦ K ≤ H ∧ ∀ T ∈ S, T.rel K H) (fun h ↦ h.1)
    (fun H ↦ ⟨le_refl H, fun T _ ↦ T.refl H⟩)
    (fun h₁ h₂ ↦ ⟨le_trans h₁.1 h₂.1, fun T hT ↦ T.trans (h₁.2 T hT) (h₂.2 T hT)⟩)
    (fun L h ↦ ⟨inf_le_inf_right L h.1, fun T hT ↦ T.res L (h.2 T hT)⟩)
    (fun g h ↦ ⟨Subgroup.map_mono h.1, fun T hT ↦ T.conj g (h.2 T hT)⟩)

/-- Transfer systems on `G` form a complete lattice under relation-wise intersection. -/
instance instCompleteLattice : CompleteLattice (TransferSystem G) where
  __ := completeLatticeOfInf (TransferSystem G) fun S ↦ by
    exact ⟨fun _ hT _ _ h ↦ h.2 _ hT, fun B hB _ _ h ↦ ⟨B.le_of_rel h, fun _ hT ↦ hB hT h⟩⟩
  top := mk (· ≤ ·) id le_refl (fun h₁ h₂ ↦ le_trans h₁ h₂)
    (fun L h ↦ inf_le_inf_right L h) (fun _ h ↦ Subgroup.map_mono h)
  bot := mk (· = ·) le_of_eq (fun _ ↦ rfl) Eq.trans (fun L h ↦ congrArg (· ⊓ L) h)
    (fun g h ↦ congrArg (Subgroup.map (MulAut.conj g).toMonoidHom) h)
  inf T₁ T₂ := mk (fun K H ↦ T₁.rel K H ∧ T₂.rel K H) (fun h ↦ T₁.le_of_rel h.1)
    (fun H ↦ ⟨T₁.refl H, T₂.refl H⟩) (fun h₁ h₂ ↦ ⟨T₁.trans h₁.1 h₂.1, T₂.trans h₁.2 h₂.2⟩)
    (fun L h ↦ ⟨T₁.res L h.1, T₂.res L h.2⟩) (fun g h ↦ ⟨T₁.conj g h.1, T₂.conj g h.2⟩)
  le_top T _ _ h := by exact T.le_of_rel h
  bot_le T _ _ h := by rw [mk_rel] at h; exact h ▸ T.refl _
  inf_le_left _ _ _ _ h := by rw [mk_rel] at h; exact h.1
  inf_le_right _ _ _ _ h := by rw [mk_rel] at h; exact h.2
  le_inf _ _ _ h₁ h₂ _ _ h := by rw [mk_rel]; exact ⟨h₁ h, h₂ h⟩

@[simp] theorem top_rel_iff {K H : Subgroup G} :
    (⊤ : TransferSystem G).rel K H ↔ K ≤ H := by rfl

@[simp] theorem bot_rel_iff {K H : Subgroup G} :
    (⊥ : TransferSystem G).rel K H ↔ K = H := by rfl

@[simp] theorem inf_rel_iff (T₁ T₂ : TransferSystem G) {K H : Subgroup G} :
    (T₁ ⊓ T₂).rel K H ↔ T₁.rel K H ∧ T₂.rel K H := by rfl

@[simp] theorem sInf_rel_iff (S : Set (TransferSystem G)) {K H : Subgroup G} :
    (sInf S).rel K H ↔ K ≤ H ∧ ∀ T ∈ S, T.rel K H := by rfl

@[simp] theorem iInf_rel_iff {ι : Sort*} (f : ι → TransferSystem G) {K H : Subgroup G} :
    (⨅ i, f i).rel K H ↔ K ≤ H ∧ ∀ i, (f i).rel K H := by simp [iInf]

/-- For a nonempty family `S`, the `K ≤ H` guard in `sInf_rel_iff` is redundant. -/
theorem sInf_rel_iff_of_nonempty {S : Set (TransferSystem G)} (hS : S.Nonempty)
    {K H : Subgroup G} : (sInf S).rel K H ↔ ∀ T ∈ S, T.rel K H := by
  rcases hS with ⟨T₀, hT₀⟩
  simp only [sInf_rel_iff, and_iff_right_iff_imp]; exact fun h ↦ T₀.le_of_rel (h T₀ hT₀)

/-- Over a nonempty index sort, `(⨅ i, f i).rel K H` holds iff each `f i` relates `K` to `H`. -/
theorem iInf_rel_iff_of_nonempty {ι : Sort*} [Nonempty ι] (f : ι → TransferSystem G)
    {K H : Subgroup G} : (⨅ i, f i).rel K H ↔ ∀ i, (f i).rel K H := by
  inhabit ι; simp only [iInf_rel_iff, and_iff_right_iff_imp]
  exact fun h ↦ (f default).le_of_rel (h default)

/-- `TransferSystem G` is inhabited by the discrete transfer system `⊥`. -/
instance instInhabited : Inhabited (TransferSystem G) := ⟨⊥⟩

/-- A finite group admits only finitely many transfer systems. -/
instance instFinite [Finite G] : Finite (TransferSystem G) := by
  have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  exact Finite.of_injective TransferSystem.rel fun _ _ h ↦
    ext fun K H ↦ by simpa using congrFun (congrFun h K) H

/-- For any nontrivial group `G`, the discrete and complete transfer systems are distinct. -/
instance instNontrivial [Nontrivial G] : Nontrivial (TransferSystem G) := by
  refine ⟨⊥, ⊤, fun h ↦ bot_ne_top (α := Subgroup G) ?_⟩
  have hrel : (⊤ : TransferSystem G).rel ⊥ ⊤ := top_rel_iff.mpr bot_le
  rwa [← h, bot_rel_iff] at hrel

end Basic

section MulEquiv
variable {G G' : Type*} [Group G] [Group G']

private lemma comap_map_conj_eq (e : G ≃* G') (K' : Subgroup G') (g' : G') :
    (K'.map (MulAut.conj g').toMonoidHom).comap e.toMonoidHom =
      (K'.comap e.toMonoidHom).map (MulAut.conj (e.symm g')).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨e.symm y, by simpa using hy, e.injective (by simp [hyx])⟩,
    fun ⟨z, hz, hzx⟩ ↦ ⟨e z, hz, by simp [← hzx]⟩⟩

private lemma comap_comap_symm_eq (e : G ≃* G') (K : Subgroup G) :
    (K.comap e.symm.toMonoidHom).comap e.toMonoidHom = K := by ext x; simp

private lemma comap_symm_comap_eq (e : G ≃* G') (K' : Subgroup G') :
    (K'.comap e.toMonoidHom).comap e.symm.toMonoidHom = K' := by ext x; simp

private def mapOfMulEquiv (e : G ≃* G') (T : TransferSystem G) : TransferSystem G' :=
  mk (fun K' H' ↦ T.rel (K'.comap e.toMonoidHom) (H'.comap e.toMonoidHom))
    (fun {K' _} h x hx ↦ by
      have hx' : e.symm x ∈ K'.comap e.toMonoidHom :=
        Subgroup.mem_comap.mpr (by rw [MulEquiv.coe_toMonoidHom, e.apply_symm_apply]; exact hx)
      have hy' := Subgroup.mem_comap.mp (T.le_of_rel h hx')
      rwa [MulEquiv.coe_toMonoidHom, e.apply_symm_apply] at hy')
    (fun H' ↦ T.refl (H'.comap e.toMonoidHom)) T.trans
    (fun L' h ↦ T.res (L'.comap e.toMonoidHom) h)
    (fun g' h ↦ by rw [comap_map_conj_eq, comap_map_conj_eq]; exact T.conj (e.symm g') h)

@[simp] private lemma mapOfMulEquiv_rel_iff (e : G ≃* G') (T : TransferSystem G)
    {K' H' : Subgroup G'} : (mapOfMulEquiv e T).rel K' H' ↔
      T.rel (K'.comap e.toMonoidHom) (H'.comap e.toMonoidHom) := by rfl

/-- A group isomorphism `G ≃* G'` induces an order isomorphism `TransferSystem G ≃o
TransferSystem G'`. -/
def orderIsoOfMulEquiv (e : G ≃* G') : TransferSystem G ≃o TransferSystem G' where
  toFun := mapOfMulEquiv e
  invFun := mapOfMulEquiv e.symm
  left_inv T := ext fun K H ↦ by simp only [mapOfMulEquiv_rel_iff, comap_comap_symm_eq]
  right_inv T' := ext fun K' H' ↦ by simp only [mapOfMulEquiv_rel_iff, comap_symm_comap_eq]
  map_rel_iff' {T₁ T₂} := by
    simp only [le_def, Equiv.coe_fn_mk, mapOfMulEquiv_rel_iff]
    exact ⟨fun h K H hKH ↦ by
      have h' := @h (K.comap e.symm.toMonoidHom) (H.comap e.symm.toMonoidHom)
      rw [comap_comap_symm_eq, comap_comap_symm_eq] at h'; exact h' hKH, fun h _ _ h' ↦ h h'⟩

@[simp] theorem orderIsoOfMulEquiv_rel_iff (e : G ≃* G') (T : TransferSystem G)
    {K' H' : Subgroup G'} : (orderIsoOfMulEquiv e T).rel K' H' ↔
      T.rel (K'.comap e.toMonoidHom) (H'.comap e.toMonoidHom) := by rfl

@[simp] theorem orderIsoOfMulEquiv_symm (e : G ≃* G') :
    (orderIsoOfMulEquiv e).symm = orderIsoOfMulEquiv e.symm := by rfl

end MulEquiv

/-! ### 2. Saturation, Rubin's Saturated Hull, and Compatible Pairs -/

section SaturationAndCompat
variable {G : Type*} [Group G]

/-- Two-out-of-three saturation on nested triples `L ≤ K ≤ H` of subgroups. -/
def IsSaturated (T : TransferSystem G) : Prop :=
  ∀ ⦃L K H : Subgroup G⦄, L ≤ K → K ≤ H →
    ((T.rel L K ∧ T.rel L H → T.rel K H) ∧ (T.rel L K ∧ T.rel K H → T.rel L H) ∧
     (T.rel L H ∧ T.rel K H → T.rel L K))

/-- Unfolding characterization of `TransferSystem.IsSaturated`. -/
theorem isSaturated_def (T : TransferSystem G) :
    T.IsSaturated ↔ ∀ ⦃L K H : Subgroup G⦄, L ≤ K → K ≤ H →
      ((T.rel L K ∧ T.rel L H → T.rel K H) ∧ (T.rel L K ∧ T.rel K H → T.rel L H) ∧
       (T.rel L H ∧ T.rel K H → T.rel L K)) := by rfl

/-- Upward cancellation characterization of `TransferSystem.IsSaturated`. -/
theorem isSaturated_iff (T : TransferSystem G) :
    T.IsSaturated ↔ ∀ ⦃L K H : Subgroup G⦄, L ≤ K → K ≤ H → T.rel L H → T.rel K H :=
  ⟨fun hSat _ _ _ hLK hKH hLH ↦ (hSat hLK hKH).1 ⟨T.rel_of_le_of_rel hLK hKH hLH, hLH⟩,
    fun h _ _ _ hLK hKH ↦ ⟨fun ⟨_, hLH⟩ ↦ h hLK hKH hLH,
      fun ⟨h₁, h₂⟩ ↦ T.trans h₁ h₂, fun ⟨hLH, _⟩ ↦ T.rel_of_le_of_rel hLK hKH hLH⟩⟩

@[simp] theorem isSaturated_top : (⊤ : TransferSystem G).IsSaturated := by
  rw [isSaturated_iff]; intro _ _ _ _ hKH _; exact top_rel_iff.mpr hKH

@[simp] theorem isSaturated_bot : (⊥ : TransferSystem G).IsSaturated := by
  rw [isSaturated_iff]; intro _ _ _ hLK hKH hLH
  exact bot_rel_iff.mpr (le_antisymm hKH ((bot_rel_iff.mp hLH) ▸ hLK))

/-- Binary intersection preserves saturation of transfer systems. -/
theorem IsSaturated.inf {T₁ T₂ : TransferSystem G}
    (h₁ : T₁.IsSaturated) (h₂ : T₂.IsSaturated) : (T₁ ⊓ T₂).IsSaturated := by
  rw [isSaturated_iff]; intro _ _ _ hLK hKH hLH; rw [inf_rel_iff] at hLH ⊢
  exact ⟨(isSaturated_iff T₁).mp h₁ hLK hKH hLH.1, (isSaturated_iff T₂).mp h₂ hLK hKH hLH.2⟩

/-- Arbitrary infima preserve saturation of transfer systems. -/
theorem IsSaturated.sInf {S : Set (TransferSystem G)}
    (hS : ∀ T ∈ S, T.IsSaturated) : (sInf S).IsSaturated := by
  rw [isSaturated_iff]; intro _ _ _ hLK hKH hLH; rw [sInf_rel_iff] at hLH ⊢
  exact ⟨hKH, fun T hT ↦ (isSaturated_iff T).mp (hS T hT) hLK hKH (hLH.2 T hT)⟩

/-- The saturated hull of `T` is the smallest saturated transfer system containing `T`. -/
def saturatedHull (T : TransferSystem G) : TransferSystem G :=
  sInf {T' : TransferSystem G | T ≤ T' ∧ T'.IsSaturated}

/-- Unfolding characterization of `TransferSystem.saturatedHull`. -/
theorem saturatedHull_def (T : TransferSystem G) :
    T.saturatedHull = sInf {T' : TransferSystem G | T ≤ T' ∧ T'.IsSaturated} := by rfl

private def hullCandidate (T : TransferSystem G) : TransferSystem G :=
  mk (fun K H ↦ K ≤ H ∧ ∃ L ≤ K, T.rel L H) (fun h ↦ h.1)
    (fun H ↦ ⟨le_refl H, H, le_refl H, T.refl H⟩)
    (fun ⟨hMK, L₁, hL₁M, hL₁K⟩ ⟨hKH, L₂, hL₂K, hL₂H⟩ ↦
      ⟨le_trans hMK hKH, L₁ ⊓ L₂, le_trans inf_le_left hL₁M,
        T.trans (T.res_of_le hL₂K hL₁K) hL₂H⟩)
    (fun M ⟨hKH, L, hLK, hLH⟩ ↦
      ⟨inf_le_inf_right M hKH, L ⊓ M, inf_le_inf_right M hLK, T.res M hLH⟩)
    (fun g ⟨hKH, L, hLK, hLH⟩ ↦
      ⟨Subgroup.map_mono hKH, L.map (MulAut.conj g).toMonoidHom,
        Subgroup.map_mono hLK, T.conj g hLH⟩)

private lemma hullCandidate_eq_saturatedHull (T : TransferSystem G) :
    T.saturatedHull = hullCandidate T :=
  le_antisymm
    (sInf_le ⟨fun K _ hKH ↦ ⟨T.le_of_rel hKH, K, le_refl K, hKH⟩,
      (isSaturated_iff _).mpr fun _ _ _ hMK hKH ⟨_, L, hLM, hLH⟩ ↦
        ⟨hKH, L, le_trans hLM hMK, hLH⟩⟩)
    (le_sInf fun T' ⟨hTT', hSat⟩ _ _ ⟨hKH, _, hLK, hLH⟩ ↦
      (isSaturated_iff T').mp hSat hLK hKH (hTT' hLH))

/-- Rubin's one-step formula: `K → H` in `T.saturatedHull` iff `K ≤ H` and `∃ L ≤ K, L → H`. -/
@[simp] theorem saturatedHull_rel_iff (T : TransferSystem G) {K H : Subgroup G} :
    T.saturatedHull.rel K H ↔ K ≤ H ∧ ∃ L ≤ K, T.rel L H := by
  rw [hullCandidate_eq_saturatedHull]; rfl

/-- Every transfer system is contained in its saturated hull. -/
theorem le_saturatedHull (T : TransferSystem G) : T ≤ T.saturatedHull :=
  fun K _ h ↦ (saturatedHull_rel_iff T).mpr ⟨T.le_of_rel h, K, le_refl K, h⟩

/-- The saturated hull of any transfer system is saturated. -/
theorem isSaturated_saturatedHull (T : TransferSystem G) : T.saturatedHull.IsSaturated :=
  IsSaturated.sInf fun _ hT ↦ hT.2

/-- Least-upper-bound property of `TransferSystem.saturatedHull`. -/
theorem saturatedHull_le {T T' : TransferSystem G} (h : T ≤ T') (hSat : T'.IsSaturated) :
    T.saturatedHull ≤ T' := sInf_le ⟨h, hSat⟩

/-- `TransferSystem.saturatedHull` is monotone. -/
theorem saturatedHull_mono : Monotone (saturatedHull : TransferSystem G → TransferSystem G) :=
  fun _ _ h ↦ saturatedHull_le (le_trans h (le_saturatedHull _)) (isSaturated_saturatedHull _)

@[simp] theorem saturatedHull_idem (T : TransferSystem G) :
    T.saturatedHull.saturatedHull = T.saturatedHull :=
  le_antisymm (saturatedHull_le le_rfl (isSaturated_saturatedHull T)) (le_saturatedHull _)

@[simp] theorem saturatedHull_eq_self {T : TransferSystem G} :
    T.saturatedHull = T ↔ T.IsSaturated :=
  ⟨fun h ↦ h ▸ isSaturated_saturatedHull T,
    fun h ↦ le_antisymm (saturatedHull_le le_rfl h) (le_saturatedHull T)⟩

@[simp] theorem saturatedHull_top : (⊤ : TransferSystem G).saturatedHull = ⊤ :=
  saturatedHull_eq_self.mpr isSaturated_top

@[simp] theorem saturatedHull_bot : (⊥ : TransferSystem G).saturatedHull = ⊥ :=
  saturatedHull_eq_self.mpr isSaturated_bot

/-- Saturated hull packaged as a `ClosureOperator` on `TransferSystem G`. -/
def saturatedHullClosure : ClosureOperator (TransferSystem G) :=
  ClosureOperator.mk' saturatedHull saturatedHull_mono le_saturatedHull
    fun T ↦ (saturatedHull_idem T).le

@[simp] theorem saturatedHullClosure_apply (T : TransferSystem G) :
    saturatedHullClosure T = T.saturatedHull := by rfl

/-- Compatibility of a pair `(T, T')` of transfer systems on `G`. -/
def IsCompatiblePair (T T' : TransferSystem G) : Prop :=
  T ≤ T' ∧ ∀ ⦃A B C : Subgroup G⦄, B ≤ A → C ≤ A → T.rel B A → T'.rel (B ⊓ C) B → T'.rel C A

/-- Unfolding characterization of `TransferSystem.IsCompatiblePair`. -/
theorem isCompatiblePair_def (T T' : TransferSystem G) :
    T.IsCompatiblePair T' ↔ T ≤ T' ∧
      ∀ ⦃A B C : Subgroup G⦄, B ≤ A → C ≤ A → T.rel B A → T'.rel (B ⊓ C) B → T'.rel C A := by
  rfl

/-- Logical equivalence for `TransferSystem.IsCompatiblePair`. -/
theorem isCompatiblePair_iff (T T' : TransferSystem G) :
    T.IsCompatiblePair T' ↔ T ≤ T' ∧
      ∀ ⦃A B C : Subgroup G⦄, B ≤ A → C ≤ A → T.rel B A → T'.rel (B ⊓ C) B → T'.rel C A := by
  rfl

/-- The first component of a compatible pair is bounded by the second. -/
theorem IsCompatiblePair.le {T T' : TransferSystem G}
    (h : T.IsCompatiblePair T') : T ≤ T' := h.1

/-- Compatibility elimination rule for `TransferSystem.IsCompatiblePair`. -/
theorem IsCompatiblePair.compat {T T' : TransferSystem G} (h : T.IsCompatiblePair T')
    {A B C : Subgroup G} (hBA : B ≤ A) (hCA : C ≤ A) (hT : T.rel B A)
    (hT' : T'.rel (B ⊓ C) B) : T'.rel C A := h.2 hBA hCA hT hT'

/-- Compatibility of `(T, T')` forces the saturated hull of `T` to lie below `T'`. -/
theorem IsCompatiblePair.saturatedHull_le {T T' : TransferSystem G}
    (h : T.IsCompatiblePair T') : T.saturatedHull ≤ T' := by
  rw [le_def]; intro C A hCA
  rcases (saturatedHull_rel_iff T).mp hCA with ⟨hCA_le, B, hBC, hTBA⟩
  exact h.compat (le_trans hBC hCA_le) hCA_le hTBA ((inf_eq_left.mpr hBC).symm ▸ T'.refl B)

end SaturationAndCompat

end TransferSystem

/-! ### 3. Meet-Semilattice Transfer Systems and Abelian Bridges -/

/-- Predicate characterizing when a binary relation `rel` on a meet-semilattice `L` forms a
lattice transfer system: order refinement, reflexivity, transitivity, and meet-restriction. -/
def IsLatticeTransferSystem {L : Type*} [SemilatticeInf L] (rel : L → L → Prop) : Prop :=
  (∀ {x y : L}, rel x y → x ≤ y) ∧ (∀ x : L, rel x x) ∧
    (∀ {x y z : L}, rel x y → rel y z → rel x z) ∧
    (∀ {x y : L} (z : L), rel x y → rel (x ⊓ z) (y ⊓ z))

/-- Unfolding characterization of `IsLatticeTransferSystem`. -/
theorem isLatticeTransferSystem_def {L : Type*} [SemilatticeInf L] (rel : L → L → Prop) :
    IsLatticeTransferSystem rel ↔
      (∀ {x y : L}, rel x y → x ≤ y) ∧ (∀ x : L, rel x x) ∧
        (∀ {x y z : L}, rel x y → rel y z → rel x z) ∧
        (∀ {x y : L} (z : L), rel x y → rel (x ⊓ z) (y ⊓ z)) := by rfl

/-- A conjugation-free transfer system on a meet-semilattice `L` is a wide subcategory of `L`
closed under meet-restriction. -/
@[expose] def LatticeTransferSystem (L : Type*) [SemilatticeInf L] : Type _ :=
  { rel : L → L → Prop // IsLatticeTransferSystem rel }

namespace LatticeTransferSystem

section Basic
variable {L : Type*} [SemilatticeInf L]

/-- Underlying binary transfer relation `x → y` on `L`. -/
@[expose] def rel (T : LatticeTransferSystem L) : L → L → Prop := T.val

/-- Constructor packaging a relation on `L` and the four lattice transfer-system axioms. -/
def mk (rel : L → L → Prop) (le_of_rel : ∀ {x y : L}, rel x y → x ≤ y)
    (refl : ∀ x : L, rel x x) (trans : ∀ {x y z : L}, rel x y → rel y z → rel x z)
    (res : ∀ {x y : L} (z : L), rel x y → rel (x ⊓ z) (y ⊓ z)) : LatticeTransferSystem L :=
  ⟨rel, by exact ⟨le_of_rel, refl, trans, res⟩⟩

@[simp] theorem mk_rel (r : L → L → Prop) (h₁ h₂ h₃ h₄) {x y : L} :
    (mk r h₁ h₂ h₃ h₄).rel x y ↔ r x y := by rfl

/-- Extensionality of lattice transfer systems by pointwise equivalence of relations. -/
@[ext] theorem ext {T₁ T₂ : LatticeTransferSystem L}
    (h : ∀ x y : L, T₁.rel x y ↔ T₂.rel x y) : T₁ = T₂ :=
  Subtype.ext (funext fun x ↦ funext fun y ↦ propext (h x y))

/-- Every transfer `x → y` refines the order `x ≤ y`. -/
theorem le_of_rel (T : LatticeTransferSystem L) {x y : L} : T.rel x y → x ≤ y := T.property.1

/-- Reflexivity: `x → x` for every `x : L`. -/
theorem refl (T : LatticeTransferSystem L) (x : L) : T.rel x x := T.property.2.1 x

/-- Transitivity: `x → y` and `y → z` compose to `x → z`. -/
theorem trans (T : LatticeTransferSystem L) {x y z : L} :
    T.rel x y → T.rel y z → T.rel x z := T.property.2.2.1

/-- Closure under restriction: `x → y` restricts to `x ⊓ z → y ⊓ z`. -/
theorem res (T : LatticeTransferSystem L) {x y : L} (z : L) :
    T.rel x y → T.rel (x ⊓ z) (y ⊓ z) := T.property.2.2.2 z

/-- Mutual transfers in `LatticeTransferSystem L` force equality. -/
theorem antisymm {T : LatticeTransferSystem L} {x y : L}
    (h1 : T.rel x y) (h2 : T.rel y x) : x = y :=
  le_antisymm (T.le_of_rel h1) (T.le_of_rel h2)

/-- Restricting `x → y` along `z ≤ y` yields `x ⊓ z → z`. -/
theorem res_of_le {T : LatticeTransferSystem L} {x y z : L}
    (hz : z ≤ y) (hxy : T.rel x y) : T.rel (x ⊓ z) z := by
  have h := T.res z hxy; rwa [inf_eq_right.mpr hz] at h

/-- If `x ≤ y ≤ z` and `x → z` in `T`, then `x → y` in `T`. -/
theorem rel_of_le_of_rel {T : LatticeTransferSystem L} {x y z : L}
    (hxy : x ≤ y) (hyz : y ≤ z) (hxz : T.rel x z) : T.rel x y := by
  have h := T.res_of_le hyz hxz; rwa [inf_eq_left.mpr hxy] at h

/-- `LatticeTransferSystem L` is partially ordered by inclusion of relations. -/
instance instPartialOrder : PartialOrder (LatticeTransferSystem L) where
  le T T' := ∀ ⦃x y : L⦄, T.rel x y → T'.rel x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun x y ↦ ⟨@h₁ x y, @h₂ x y⟩

/-- Unfolding characterization of `≤` on `LatticeTransferSystem L`. -/
theorem le_def {T T' : LatticeTransferSystem L} :
    T ≤ T' ↔ ∀ ⦃x y : L⦄, T.rel x y → T'.rel x y := by rfl

/-- Monotonicity of `LatticeTransferSystem.rel` in the transfer system argument. -/
theorem rel_mono {T T' : LatticeTransferSystem L} (h : T ≤ T') {x y : L}
    (hrel : T.rel x y) : T'.rel x y := h hrel

/-- Infimum of a set of lattice transfer systems on `L`. -/
instance instInfSet : InfSet (LatticeTransferSystem L) where
  sInf S := mk (fun x y ↦ x ≤ y ∧ ∀ T ∈ S, T.rel x y) (fun h ↦ h.1)
    (fun x ↦ ⟨le_refl x, fun T _ ↦ T.refl x⟩)
    (fun h₁ h₂ ↦ ⟨le_trans h₁.1 h₂.1, fun T hT ↦ T.trans (h₁.2 T hT) (h₂.2 T hT)⟩)
    (fun z h ↦ ⟨inf_le_inf_right z h.1, fun T hT ↦ T.res z (h.2 T hT)⟩)

/-- `LatticeTransferSystem L` forms a complete lattice under relation-wise intersection. -/
instance instCompleteLattice : CompleteLattice (LatticeTransferSystem L) where
  __ := completeLatticeOfInf (LatticeTransferSystem L) fun S ↦ by
    exact ⟨fun _ hT _ _ h ↦ h.2 _ hT, fun B hB _ _ h ↦ ⟨B.le_of_rel h, fun _ hT ↦ hB hT h⟩⟩
  top := mk (· ≤ ·) id le_refl (fun h₁ h₂ ↦ le_trans h₁ h₂) (fun z h ↦ inf_le_inf_right z h)
  bot := mk (· = ·) le_of_eq (fun _ ↦ rfl) Eq.trans (fun z h ↦ congrArg (· ⊓ z) h)
  inf T₁ T₂ := mk (fun x y ↦ T₁.rel x y ∧ T₂.rel x y) (fun h ↦ T₁.le_of_rel h.1)
    (fun x ↦ ⟨T₁.refl x, T₂.refl x⟩) (fun h₁ h₂ ↦ ⟨T₁.trans h₁.1 h₂.1, T₂.trans h₁.2 h₂.2⟩)
    (fun z h ↦ ⟨T₁.res z h.1, T₂.res z h.2⟩)
  le_top T _ _ h := by exact T.le_of_rel h
  bot_le T _ _ h := by rw [mk_rel] at h; exact h ▸ T.refl _
  inf_le_left _ _ _ _ h := by rw [mk_rel] at h; exact h.1
  inf_le_right _ _ _ _ h := by rw [mk_rel] at h; exact h.2
  le_inf _ _ _ h₁ h₂ _ _ h := by rw [mk_rel]; exact ⟨h₁ h, h₂ h⟩

@[simp] theorem top_rel_iff {x y : L} : (⊤ : LatticeTransferSystem L).rel x y ↔ x ≤ y := by rfl

@[simp] theorem bot_rel_iff {x y : L} : (⊥ : LatticeTransferSystem L).rel x y ↔ x = y := by rfl

@[simp] theorem inf_rel_iff (T₁ T₂ : LatticeTransferSystem L) {x y : L} :
    (T₁ ⊓ T₂).rel x y ↔ T₁.rel x y ∧ T₂.rel x y := by rfl

@[simp] theorem sInf_rel_iff (S : Set (LatticeTransferSystem L)) {x y : L} :
    (sInf S).rel x y ↔ x ≤ y ∧ ∀ T ∈ S, T.rel x y := by rfl

@[simp] theorem iInf_rel_iff {ι : Sort*} (f : ι → LatticeTransferSystem L) {x y : L} :
    (⨅ i, f i).rel x y ↔ x ≤ y ∧ ∀ i, (f i).rel x y := by simp [iInf]

/-- For nonempty `S`, the `x ≤ y` guard in `sInf_rel_iff` is redundant. -/
theorem sInf_rel_iff_of_nonempty {S : Set (LatticeTransferSystem L)} (hS : S.Nonempty)
    {x y : L} : (sInf S).rel x y ↔ ∀ T ∈ S, T.rel x y := by
  rcases hS with ⟨T₀, hT₀⟩
  simp only [sInf_rel_iff, and_iff_right_iff_imp]; exact fun h ↦ T₀.le_of_rel (h T₀ hT₀)

/-- Over a nonempty index sort, `(⨅ i, f i).rel x y` holds iff each `f i` relates `x` to `y`. -/
theorem iInf_rel_iff_of_nonempty {ι : Sort*} [Nonempty ι] (f : ι → LatticeTransferSystem L)
    {x y : L} : (⨅ i, f i).rel x y ↔ ∀ i, (f i).rel x y := by
  inhabit ι; simp only [iInf_rel_iff, and_iff_right_iff_imp]
  exact fun h ↦ (f default).le_of_rel (h default)

/-- `LatticeTransferSystem L` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (LatticeTransferSystem L) := ⟨⊥⟩

/-- A finite meet-semilattice admits only finitely many transfer systems. -/
instance instFinite [Finite L] : Finite (LatticeTransferSystem L) :=
  Finite.of_injective LatticeTransferSystem.rel fun _ _ h ↦
    ext fun x y ↦ by simpa using congrFun (congrFun h x) y

/-- Over any nontrivial meet-semilattice `L`, `⊥` and `⊤` are distinct transfer systems. -/
instance instNontrivial [Nontrivial L] : Nontrivial (LatticeTransferSystem L) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne L
  refine ⟨⊥, ⊤, fun h ↦ hab ?_⟩
  have ha : (⊤ : LatticeTransferSystem L).rel (a ⊓ b) a := top_rel_iff.mpr inf_le_left
  have hb : (⊤ : LatticeTransferSystem L).rel (a ⊓ b) b := top_rel_iff.mpr inf_le_right
  rw [← h, bot_rel_iff] at ha hb; exact ha.symm.trans hb

/-- Two-out-of-three saturation for `LatticeTransferSystem L`. -/
def IsSaturated (T : LatticeTransferSystem L) : Prop :=
  ∀ ⦃x y z : L⦄, x ≤ y → y ≤ z →
    ((T.rel x y ∧ T.rel x z → T.rel y z) ∧ (T.rel x y ∧ T.rel y z → T.rel x z) ∧
     (T.rel x z ∧ T.rel y z → T.rel x y))

/-- Unfolding characterization of `LatticeTransferSystem.IsSaturated`. -/
theorem isSaturated_def (T : LatticeTransferSystem L) :
    T.IsSaturated ↔ ∀ ⦃x y z : L⦄, x ≤ y → y ≤ z →
      ((T.rel x y ∧ T.rel x z → T.rel y z) ∧ (T.rel x y ∧ T.rel y z → T.rel x z) ∧
       (T.rel x z ∧ T.rel y z → T.rel x y)) := by rfl

/-- Upward cancellation characterization of `LatticeTransferSystem.IsSaturated`. -/
theorem isSaturated_iff (T : LatticeTransferSystem L) :
    T.IsSaturated ↔ ∀ ⦃x y z : L⦄, x ≤ y → y ≤ z → T.rel x z → T.rel y z :=
  ⟨fun hSat _ _ _ hxy hyz hxz ↦ (hSat hxy hyz).1 ⟨T.rel_of_le_of_rel hxy hyz hxz, hxz⟩,
    fun h _ _ _ hxy hyz ↦ ⟨fun ⟨_, hxz⟩ ↦ h hxy hyz hxz,
      fun ⟨h₁, h₂⟩ ↦ T.trans h₁ h₂, fun ⟨hxz, _⟩ ↦ T.rel_of_le_of_rel hxy hyz hxz⟩⟩

@[simp] theorem isSaturated_top : (⊤ : LatticeTransferSystem L).IsSaturated := by
  rw [isSaturated_iff]; intro _ _ _ _ hyz _; exact top_rel_iff.mpr hyz

@[simp] theorem isSaturated_bot : (⊥ : LatticeTransferSystem L).IsSaturated := by
  rw [isSaturated_iff]; intro _ _ _ hxy hyz hxz
  exact bot_rel_iff.mpr (le_antisymm hyz ((bot_rel_iff.mp hxz) ▸ hxy))

/-- Binary intersection preserves saturation in `LatticeTransferSystem L`. -/
theorem IsSaturated.inf {T₁ T₂ : LatticeTransferSystem L}
    (h₁ : T₁.IsSaturated) (h₂ : T₂.IsSaturated) : (T₁ ⊓ T₂).IsSaturated := by
  rw [isSaturated_iff]; intro _ _ _ hxy hyz hxz; rw [inf_rel_iff] at hxz ⊢
  exact ⟨(isSaturated_iff T₁).mp h₁ hxy hyz hxz.1, (isSaturated_iff T₂).mp h₂ hxy hyz hxz.2⟩

/-- Arbitrary infima preserve saturation in `LatticeTransferSystem L`. -/
theorem IsSaturated.sInf {S : Set (LatticeTransferSystem L)}
    (hS : ∀ T ∈ S, T.IsSaturated) : (sInf S).IsSaturated := by
  rw [isSaturated_iff]; intro _ _ _ hxy hyz hxz; rw [sInf_rel_iff] at hxz ⊢
  exact ⟨hyz, fun T hT ↦ (isSaturated_iff T).mp (hS T hT) hxy hyz (hxz.2 T hT)⟩

/-- The saturated hull of a lattice transfer system `T`. -/
def saturatedHull (T : LatticeTransferSystem L) : LatticeTransferSystem L :=
  sInf {T' : LatticeTransferSystem L | T ≤ T' ∧ T'.IsSaturated}

/-- Unfolding characterization of `LatticeTransferSystem.saturatedHull`. -/
theorem saturatedHull_def (T : LatticeTransferSystem L) :
    T.saturatedHull = sInf {T' : LatticeTransferSystem L | T ≤ T' ∧ T'.IsSaturated} := by rfl

private def hullCandidate (T : LatticeTransferSystem L) : LatticeTransferSystem L :=
  mk (fun y z ↦ y ≤ z ∧ ∃ x ≤ y, T.rel x z) (fun h ↦ h.1)
    (fun x ↦ ⟨le_refl x, x, le_refl x, T.refl x⟩)
    (fun ⟨hxy, u₁, hu₁x, hu₁y⟩ ⟨hyz, u₂, hu₂y, hu₂z⟩ ↦
      ⟨le_trans hxy hyz, u₁ ⊓ u₂, le_trans inf_le_left hu₁x,
        T.trans (T.res_of_le hu₂y hu₁y) hu₂z⟩)
    (fun w ⟨hyz, x, hxy, hxz⟩ ↦
      ⟨inf_le_inf_right w hyz, x ⊓ w, inf_le_inf_right w hxy, T.res w hxz⟩)

private lemma hullCandidate_eq_saturatedHull (T : LatticeTransferSystem L) :
    T.saturatedHull = hullCandidate T :=
  le_antisymm
    (sInf_le ⟨fun x _ hxy ↦ ⟨T.le_of_rel hxy, x, le_refl x, hxy⟩,
      (isSaturated_iff _).mpr fun _ _ _ hxy hyz ⟨_, u, hux, huz⟩ ↦
        ⟨hyz, u, le_trans hux hxy, huz⟩⟩)
    (le_sInf fun T' ⟨hTT', hSat⟩ _ _ ⟨hyz, _, hxy, hxz⟩ ↦
      (isSaturated_iff T').mp hSat hxy hyz (hTT' hxz))

/-- Rubin's one-step formula for the saturated hull on a meet-semilattice. -/
@[simp] theorem saturatedHull_rel_iff (T : LatticeTransferSystem L) {y z : L} :
    T.saturatedHull.rel y z ↔ y ≤ z ∧ ∃ x ≤ y, T.rel x z := by
  rw [hullCandidate_eq_saturatedHull]; rfl

/-- Every lattice transfer system lies below its saturated hull. -/
theorem le_saturatedHull (T : LatticeTransferSystem L) : T ≤ T.saturatedHull :=
  fun x _ h ↦ (saturatedHull_rel_iff T).mpr ⟨T.le_of_rel h, x, le_refl x, h⟩

/-- The saturated hull of a lattice transfer system is saturated. -/
theorem isSaturated_saturatedHull (T : LatticeTransferSystem L) : T.saturatedHull.IsSaturated :=
  IsSaturated.sInf fun _ hT ↦ hT.2

/-- Least-upper-bound property of `LatticeTransferSystem.saturatedHull`. -/
theorem saturatedHull_le {T T' : LatticeTransferSystem L} (h : T ≤ T') (hSat : T'.IsSaturated) :
    T.saturatedHull ≤ T' := sInf_le ⟨h, hSat⟩

/-- Monotonicity of `LatticeTransferSystem.saturatedHull`. -/
theorem saturatedHull_mono :
    Monotone (saturatedHull : LatticeTransferSystem L → LatticeTransferSystem L) :=
  fun _ _ h ↦ saturatedHull_le (le_trans h (le_saturatedHull _)) (isSaturated_saturatedHull _)

@[simp] theorem saturatedHull_idem (T : LatticeTransferSystem L) :
    T.saturatedHull.saturatedHull = T.saturatedHull :=
  le_antisymm (saturatedHull_le le_rfl (isSaturated_saturatedHull T)) (le_saturatedHull _)

@[simp] theorem saturatedHull_eq_self {T : LatticeTransferSystem L} :
    T.saturatedHull = T ↔ T.IsSaturated :=
  ⟨fun h ↦ h ▸ isSaturated_saturatedHull T,
    fun h ↦ le_antisymm (saturatedHull_le le_rfl h) (le_saturatedHull T)⟩

@[simp] theorem saturatedHull_top : (⊤ : LatticeTransferSystem L).saturatedHull = ⊤ :=
  saturatedHull_eq_self.mpr isSaturated_top

@[simp] theorem saturatedHull_bot : (⊥ : LatticeTransferSystem L).saturatedHull = ⊥ :=
  saturatedHull_eq_self.mpr isSaturated_bot

/-- Saturated hull packaged as a `ClosureOperator` on `LatticeTransferSystem L`. -/
def saturatedHullClosure : ClosureOperator (LatticeTransferSystem L) :=
  ClosureOperator.mk' saturatedHull saturatedHull_mono le_saturatedHull
    fun T ↦ (saturatedHull_idem T).le

/-- Compatibility of a pair `(T, T')` of lattice transfer systems. -/
def IsCompatiblePair (T T' : LatticeTransferSystem L) : Prop :=
  T ≤ T' ∧ ∀ ⦃a b c : L⦄, b ≤ a → c ≤ a → T.rel b a → T'.rel (b ⊓ c) b → T'.rel c a

/-- Unfolding characterization of `LatticeTransferSystem.IsCompatiblePair`. -/
theorem isCompatiblePair_def (T T' : LatticeTransferSystem L) :
    T.IsCompatiblePair T' ↔
      T ≤ T' ∧ ∀ ⦃a b c : L⦄, b ≤ a → c ≤ a → T.rel b a → T'.rel (b ⊓ c) b → T'.rel c a := by
  rfl

/-- Logical equivalence for `LatticeTransferSystem.IsCompatiblePair`. -/
theorem isCompatiblePair_iff (T T' : LatticeTransferSystem L) :
    T.IsCompatiblePair T' ↔
      T ≤ T' ∧ ∀ ⦃a b c : L⦄, b ≤ a → c ≤ a → T.rel b a → T'.rel (b ⊓ c) b → T'.rel c a := by
  rfl

/-- First-projection bound for `LatticeTransferSystem.IsCompatiblePair`. -/
theorem IsCompatiblePair.le {T T' : LatticeTransferSystem L}
    (h : T.IsCompatiblePair T') : T ≤ T' := h.1

/-- Compatibility elimination rule for `LatticeTransferSystem.IsCompatiblePair`. -/
theorem IsCompatiblePair.compat {T T' : LatticeTransferSystem L} (h : T.IsCompatiblePair T')
    {a b c : L} (hba : b ≤ a) (hca : c ≤ a) (hT : T.rel b a)
    (hT' : T'.rel (b ⊓ c) b) : T'.rel c a := h.2 hba hca hT hT'

/-- Compatibility of `(T, T')` forces `T.saturatedHull ≤ T'` on any meet-semilattice. -/
theorem IsCompatiblePair.saturatedHull_le {T T' : LatticeTransferSystem L}
    (h : T.IsCompatiblePair T') : T.saturatedHull ≤ T' := by
  rw [le_def]; intro c a hca
  rcases (saturatedHull_rel_iff T).mp hca with ⟨hca_le, b, hbc, hTba⟩
  exact h.compat (le_trans hbc hca_le) hca_le hTba ((inf_eq_left.mpr hbc).symm ▸ T'.refl b)

end Basic

section OrderIso
variable {L L' : Type*} [SemilatticeInf L] [SemilatticeInf L']

/-- An order isomorphism `L ≃o L'` between meet-semilattices induces an order isomorphism
`LatticeTransferSystem L ≃o LatticeTransferSystem L'`. -/
def orderIsoOfOrderIso (e : L ≃o L') :
    LatticeTransferSystem L ≃o LatticeTransferSystem L' where
  toFun T := mk (fun x' y' ↦ T.rel (e.symm x') (e.symm y'))
    (fun h ↦ e.symm.le_iff_le.mp (T.le_of_rel h)) (fun x' ↦ T.refl (e.symm x')) T.trans
    (fun z' h ↦ by rw [e.symm.map_inf, e.symm.map_inf]; exact T.res (e.symm z') h)
  invFun T' := mk (fun x y ↦ T'.rel (e x) (e y))
    (fun h ↦ e.le_iff_le.mp (T'.le_of_rel h)) (fun x ↦ T'.refl (e x)) T'.trans
    (fun z h ↦ by rw [e.map_inf, e.map_inf]; exact T'.res (e z) h)
  left_inv T := ext fun x y ↦ by simp
  right_inv T' := ext fun x' y' ↦ by simp
  map_rel_iff' {T₁ T₂} :=
    ⟨fun h x y hxy ↦ by simpa using @h (e x) (e y) (by simpa using hxy), fun h _ _ hxy ↦ h hxy⟩

@[simp] theorem orderIsoOfOrderIso_rel_iff (e : L ≃o L') (T : LatticeTransferSystem L)
    {x' y' : L'} : (orderIsoOfOrderIso e T).rel x' y' ↔ T.rel (e.symm x') (e.symm y') := by rfl

@[simp] theorem orderIsoOfOrderIso_symm (e : L ≃o L') :
    (orderIsoOfOrderIso e).symm = orderIsoOfOrderIso e.symm := by rfl

/-- `orderIsoOfOrderIso` preserves `⊤`. -/
theorem orderIsoOfOrderIso_top (e : L ≃o L') : orderIsoOfOrderIso e ⊤ = ⊤ :=
  OrderIso.map_top (orderIsoOfOrderIso e)

/-- `orderIsoOfOrderIso` preserves `⊥`. -/
theorem orderIsoOfOrderIso_bot (e : L ≃o L') : orderIsoOfOrderIso e ⊥ = ⊥ :=
  OrderIso.map_bot (orderIsoOfOrderIso e)

@[simp] theorem isSaturated_orderIsoOfOrderIso_iff (e : L ≃o L')
    (T : LatticeTransferSystem L) : (orderIsoOfOrderIso e T).IsSaturated ↔ T.IsSaturated := by
  simp only [isSaturated_iff, orderIsoOfOrderIso_rel_iff]
  exact ⟨fun h x y z hxy hyz hxz ↦ by
      simpa using h (e.le_iff_le.mpr hxy) (e.le_iff_le.mpr hyz) (by simpa using hxz),
    fun h _ _ _ hxy hyz hxz ↦
      h (e.symm.le_iff_le.mpr hxy) (e.symm.le_iff_le.mpr hyz) hxz⟩

@[simp] theorem orderIsoOfOrderIso_saturatedHull (e : L ≃o L') (T : LatticeTransferSystem L) :
    orderIsoOfOrderIso e T.saturatedHull = (orderIsoOfOrderIso e T).saturatedHull := by
  ext x' y'; simp only [orderIsoOfOrderIso_rel_iff, saturatedHull_rel_iff]
  exact ⟨fun ⟨hxy, u, hu, hTu⟩ ↦
      ⟨e.symm.le_iff_le.mp hxy, e u, e.le_symm_apply.mp hu, by simpa using hTu⟩,
    fun ⟨hxy, u', hu', hTu'⟩ ↦
      ⟨e.symm.le_iff_le.mpr hxy, e.symm u', e.symm.le_iff_le.mpr hu', hTu'⟩⟩

@[simp] theorem isCompatiblePair_orderIsoOfOrderIso_iff (e : L ≃o L')
    (T T' : LatticeTransferSystem L) :
    (orderIsoOfOrderIso e T).IsCompatiblePair (orderIsoOfOrderIso e T') ↔
      T.IsCompatiblePair T' := by
  simp only [isCompatiblePair_iff, OrderIso.le_iff_le, orderIsoOfOrderIso_rel_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h a b c hba hca hT hT' ↦ ?_, fun h a' b' c' hba hca hT hT' ↦ ?_⟩
  · have h' := @h (e a) (e b) (e c) (e.le_iff_le.mpr hba) (e.le_iff_le.mpr hca)
    rw [← e.map_inf] at h'; simpa using h' (by simpa using hT) (by simpa using hT')
  · rw [e.symm.map_inf] at hT'
    exact h (e.symm.le_iff_le.mpr hba) (e.symm.le_iff_le.mpr hca) hT hT'

end OrderIso

section LinearOrder

/-- Over a linearly ordered poset `L`, a pair `(T, T')` of transfer systems is compatible if and
only if `T.saturatedHull ≤ T'`. -/
theorem isCompatiblePair_iff_saturatedHull_le {L : Type*} [LinearOrder L]
    {T T' : LatticeTransferSystem L} : T.IsCompatiblePair T' ↔ T.saturatedHull ≤ T' := by
  refine ⟨IsCompatiblePair.saturatedHull_le, fun hHull ↦ ?_⟩
  have hle : T ≤ T' := le_trans (le_saturatedHull T) hHull
  refine ⟨hle, fun a b c _ hca hTba hT'inf ↦ ?_⟩
  rcases le_total b c with hbc | hcb
  · exact rel_mono hHull ((saturatedHull_rel_iff T).mpr ⟨hca, b, hbc, hTba⟩)
  · rw [inf_eq_right.mpr hcb] at hT'inf; exact T'.trans hT'inf (rel_mono hle hTba)

end LinearOrder

end LatticeTransferSystem

section CommutativeGroupBridge
variable {G : Type*} [Group G] [IsMulCommutative G] {L : Type*} [SemilatticeInf L]

private lemma map_conj_eq_self_of_isMulCommutative (K : Subgroup G) (g : G) :
    K.map (MulAut.conj g).toMonoidHom = K := by
  ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨?_, fun hx ↦ ⟨x, hx, by rw [mul_comm' g x, mul_inv_cancel_right]⟩⟩
  rintro ⟨y, hy, rfl⟩; rwa [mul_comm' g y, mul_inv_cancel_right]

variable (G) in
/-- For a commutative group `G`, conjugation is trivial on subgroups, identifying
`TransferSystem G` order-isomorphically with `LatticeTransferSystem (Subgroup G)`. -/
def TransferSystem.orderIsoLatticeTransferSystem :
    TransferSystem G ≃o LatticeTransferSystem (Subgroup G) where
  toFun T := LatticeTransferSystem.mk T.rel T.le_of_rel T.refl T.trans T.res
  invFun T := TransferSystem.mk T.rel T.le_of_rel T.refl T.trans T.res fun g h ↦ by
    rw [map_conj_eq_self_of_isMulCommutative, map_conj_eq_self_of_isMulCommutative]; exact h
  left_inv _ := TransferSystem.ext fun _ _ ↦ Iff.rfl
  right_inv _ := LatticeTransferSystem.ext fun _ _ ↦ Iff.rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem TransferSystem.orderIsoLatticeTransferSystem_rel_iff
    (T : TransferSystem G) {K H : Subgroup G} :
    (orderIsoLatticeTransferSystem G T).rel K H ↔ T.rel K H := by rfl

@[simp] theorem TransferSystem.orderIsoLatticeTransferSystem_symm_rel_iff
    (T : LatticeTransferSystem (Subgroup G)) {K H : Subgroup G} :
    ((orderIsoLatticeTransferSystem G).symm T).rel K H ↔ T.rel K H := by rfl

variable (G) in
/-- `orderIsoLatticeTransferSystem` preserves `⊤`. -/
theorem TransferSystem.orderIsoLatticeTransferSystem_top :
    orderIsoLatticeTransferSystem G ⊤ = ⊤ := OrderIso.map_top (orderIsoLatticeTransferSystem G)

variable (G) in
/-- `orderIsoLatticeTransferSystem` preserves `⊥`. -/
theorem TransferSystem.orderIsoLatticeTransferSystem_bot :
    orderIsoLatticeTransferSystem G ⊥ = ⊥ := OrderIso.map_bot (orderIsoLatticeTransferSystem G)

@[simp] theorem TransferSystem.isSaturated_orderIsoLatticeTransferSystem_iff
    (T : TransferSystem G) :
    (orderIsoLatticeTransferSystem G T).IsSaturated ↔ T.IsSaturated := by
  simp [LatticeTransferSystem.isSaturated_iff, TransferSystem.isSaturated_iff]

@[simp] theorem TransferSystem.orderIsoLatticeTransferSystem_saturatedHull
    (T : TransferSystem G) : orderIsoLatticeTransferSystem G T.saturatedHull =
      (orderIsoLatticeTransferSystem G T).saturatedHull := by ext K H; simp

@[simp] theorem TransferSystem.isCompatiblePair_orderIsoLatticeTransferSystem_iff
    (T T' : TransferSystem G) :
    (orderIsoLatticeTransferSystem G T).IsCompatiblePair (orderIsoLatticeTransferSystem G T') ↔
      T.IsCompatiblePair T' := by
  simp [LatticeTransferSystem.isCompatiblePair_iff, TransferSystem.isCompatiblePair_iff,
    TransferSystem.le_def]

/-- Composing `TransferSystem.orderIsoLatticeTransferSystem` with an order isomorphism
`Subgroup G ≃o L` identifies `TransferSystem G` with `LatticeTransferSystem L`. -/
def TransferSystem.orderIsoOfSubgroupOrderIso (e : Subgroup G ≃o L) :
    TransferSystem G ≃o LatticeTransferSystem L :=
  (orderIsoLatticeTransferSystem G).trans (LatticeTransferSystem.orderIsoOfOrderIso e)

@[simp] theorem TransferSystem.orderIsoOfSubgroupOrderIso_rel_iff
    (e : Subgroup G ≃o L) (T : TransferSystem G) {x y : L} :
    (orderIsoOfSubgroupOrderIso e T).rel x y ↔ T.rel (e.symm x) (e.symm y) := by rfl

@[simp] theorem TransferSystem.orderIsoOfSubgroupOrderIso_symm_rel_iff
    (e : Subgroup G ≃o L) (T : LatticeTransferSystem L) {K H : Subgroup G} :
    ((orderIsoOfSubgroupOrderIso e).symm T).rel K H ↔ T.rel (e K) (e H) := by rfl

/-- `orderIsoOfSubgroupOrderIso` preserves `⊤`. -/
theorem TransferSystem.orderIsoOfSubgroupOrderIso_top (e : Subgroup G ≃o L) :
    orderIsoOfSubgroupOrderIso e ⊤ = ⊤ := OrderIso.map_top (orderIsoOfSubgroupOrderIso e)

/-- `orderIsoOfSubgroupOrderIso` preserves `⊥`. -/
theorem TransferSystem.orderIsoOfSubgroupOrderIso_bot (e : Subgroup G ≃o L) :
    orderIsoOfSubgroupOrderIso e ⊥ = ⊥ := OrderIso.map_bot (orderIsoOfSubgroupOrderIso e)

@[simp] theorem TransferSystem.isSaturated_orderIsoOfSubgroupOrderIso_iff
    (e : Subgroup G ≃o L) (T : TransferSystem G) :
    (orderIsoOfSubgroupOrderIso e T).IsSaturated ↔ T.IsSaturated := by
  simp [orderIsoOfSubgroupOrderIso]

@[simp] theorem TransferSystem.orderIsoOfSubgroupOrderIso_saturatedHull
    (e : Subgroup G ≃o L) (T : TransferSystem G) :
    orderIsoOfSubgroupOrderIso e T.saturatedHull =
      (orderIsoOfSubgroupOrderIso e T).saturatedHull := by simp [orderIsoOfSubgroupOrderIso]

@[simp] theorem TransferSystem.isCompatiblePair_orderIsoOfSubgroupOrderIso_iff
    (e : Subgroup G ≃o L) (T T' : TransferSystem G) :
    (orderIsoOfSubgroupOrderIso e T).IsCompatiblePair (orderIsoOfSubgroupOrderIso e T') ↔
      T.IsCompatiblePair T' := by simp [orderIsoOfSubgroupOrderIso]

end CommutativeGroupBridge

/-! ### 4. Catalan Enumeration of Transfer Systems on Finite Chains -/

namespace LatticeTransferSystem

section ChainEnumeration

private lemma fin_succ_mono (n : ℕ) : Monotone (Fin.succ : Fin (n + 1) → Fin (n + 2)) :=
  fun _ _ ↦ Fin.succ_le_succ_iff.mpr

/-- Transfer systems on `Fin (n + 2)` containing the longest arrow `0 → n + 1` correspond
bijectively to transfer systems on `Fin (n + 1)` via restriction along `Fin.succ`. -/
def finPivotEquiv (n : ℕ) :
    { T : LatticeTransferSystem (Fin (n + 2)) // T.rel 0 (Fin.last (n + 1)) } ≃
      LatticeTransferSystem (Fin (n + 1)) where
  toFun T := mk (fun a b ↦ T.val.rel a.succ b.succ)
    (fun h ↦ Fin.succ_le_succ_iff.mp (T.val.le_of_rel h)) (fun a ↦ T.val.refl a.succ) T.val.trans
    (fun c h ↦ by
      rw [(fin_succ_mono n).map_inf, (fin_succ_mono n).map_inf]; exact T.val.res c.succ h)
  invFun T' :=
    ⟨mk (fun x y ↦ x = 0 ∨ ∃ a b : Fin (n + 1), x = a.succ ∧ y = b.succ ∧ T'.rel a b)
       (by rintro x y (rfl | ⟨a, b, rfl, rfl, h⟩)
           · exact Fin.zero_le y
           · exact Fin.succ_le_succ_iff.mpr (T'.le_of_rel h))
       (fun x ↦ Fin.cases (Or.inl rfl) (fun a ↦ Or.inr ⟨a, a, rfl, rfl, T'.refl a⟩) x)
       (by rintro x y z (rfl | ⟨a, b, rfl, rfl, hab⟩) hyz
           · exact Or.inl rfl
           · rcases hyz with h0 | ⟨b', c, hbb', rfl, hbc⟩
             · exact absurd h0 (Fin.succ_ne_zero b)
             · cases Fin.succ_injective _ hbb'
               exact Or.inr ⟨a, c, rfl, rfl, T'.trans hab hbc⟩)
       (by intro x y z hxy
           refine Fin.cases (Or.inl (le_antisymm inf_le_right (Fin.zero_le _))) (fun c ↦ ?_) z
           rcases hxy with rfl | ⟨a, b, rfl, rfl, hab⟩
           · exact Or.inl (le_antisymm inf_le_left (Fin.zero_le _))
           · rw [← (fin_succ_mono n).map_inf, ← (fin_succ_mono n).map_inf]
             exact Or.inr ⟨a ⊓ c, b ⊓ c, rfl, rfl, T'.res c hab⟩), Or.inl rfl⟩
  left_inv := by
    rintro ⟨T, h0last⟩; apply Subtype.ext; ext x y; simp only [mk_rel]
    refine ⟨?_, Fin.cases (fun _ ↦ Or.inl rfl) (fun a ↦ Fin.cases
      (fun h ↦ absurd (T.le_of_rel h) (by simp)) (fun b h ↦ Or.inr ⟨a, b, rfl, rfl, h⟩) y) x⟩
    rintro (rfl | ⟨a, b, rfl, rfl, h⟩)
    · exact T.rel_of_le_of_rel (Fin.zero_le y) (Fin.le_last y) h0last
    · exact h
  right_inv T' := ext fun a b ↦ by
    simp only [mk_rel, Fin.succ_ne_zero, false_or, Fin.succ_inj]
    exact ⟨fun ⟨_, _, rfl, rfl, h⟩ ↦ h, fun h ↦ ⟨a, b, rfl, rfl, h⟩⟩

private def lowerEmb {n : ℕ} (i : Fin (n + 2)) (a : Fin i) : Fin (n + 2) := ⟨a.val + 1, by omega⟩

private def upperEmb {n : ℕ} (i : Fin (n + 2)) (c : Fin (n + 1 - i)) : Fin (n + 2) :=
  ⟨i.val + 1 + c.val, by omega⟩

private lemma lowerEmb_injective {n : ℕ} (i : Fin (n + 2)) : Function.Injective (lowerEmb i) :=
  fun _ _ h ↦ Fin.ext (by simpa [lowerEmb] using congrArg Fin.val h)

private lemma upperEmb_injective {n : ℕ} (i : Fin (n + 2)) : Function.Injective (upperEmb i) :=
  fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [upperEmb] at this; omega)

private lemma lowerEmb_mono {n : ℕ} (i : Fin (n + 2)) : Monotone (lowerEmb i) :=
  fun _ _ h ↦ Fin.le_iff_val_le_val.mpr
    (by have := Fin.le_iff_val_le_val.mp h; simp [lowerEmb]; omega)

private lemma upperEmb_mono {n : ℕ} (i : Fin (n + 2)) : Monotone (upperEmb i) :=
  fun _ _ h ↦ Fin.le_iff_val_le_val.mpr
    (by have := Fin.le_iff_val_le_val.mp h; simp [upperEmb]; omega)

private lemma exists_lowerEmb {n : ℕ} {i x : Fin (n + 2)} (hx0 : x ≠ 0) (hxi : x ≤ i) :
    ∃ a : Fin i, x = lowerEmb i a := by
  have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h)
  exact ⟨⟨x.val - 1, by have := Fin.le_iff_val_le_val.mp hxi; omega⟩,
    Fin.ext (by dsimp [lowerEmb]; omega)⟩

private lemma exists_upperEmb {n : ℕ} {i x : Fin (n + 2)} (hxi : ¬ x ≤ i) :
    ∃ c : Fin (n + 1 - i), x = upperEmb i c := by
  have hix : i.val < x.val := Nat.lt_of_not_ge (mt Fin.le_iff_val_le_val.mpr hxi)
  exact ⟨⟨x.val - (i.val + 1), by omega⟩, Fin.ext (by dsimp [upperEmb]; omega)⟩

private noncomputable def pivot {n : ℕ}
    (T : LatticeTransferSystem (Fin (n + 2))) : Fin (n + 2) := by
  classical
  exact (Finset.univ.filter (fun j : Fin (n + 2) ↦ T.rel 0 j)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, T.refl 0⟩⟩

private lemma rel_zero_iff_le_pivot {n : ℕ} (T : LatticeTransferSystem (Fin (n + 2)))
    (j : Fin (n + 2)) : T.rel 0 j ↔ j ≤ pivot T := by
  classical
  let S := Finset.univ.filter (fun m : Fin (n + 2) ↦ T.rel 0 m)
  have hS : ∀ k : Fin (n + 2), k ∈ S ↔ T.rel 0 k := by simp [S]
  have hpiv : pivot T = S.max' ⟨0, (hS 0).mpr (T.refl 0)⟩ := by simp only [pivot, S]
  rw [hpiv]
  exact ⟨fun hj ↦ Finset.le_max' S j ((hS j).mpr hj),
    fun hj ↦ T.rel_of_le_of_rel (Fin.zero_le j) hj ((hS _).mp (Finset.max'_mem S _))⟩

private noncomputable def lowerPiece {n : ℕ}
    (T : LatticeTransferSystem (Fin (n + 2))) : LatticeTransferSystem (Fin (pivot T)) :=
  mk (fun a b ↦ T.rel (lowerEmb (pivot T) a) (lowerEmb (pivot T) b))
    (fun h ↦ Fin.le_iff_val_le_val.mpr
      (by have := Fin.le_iff_val_le_val.mp (T.le_of_rel h); dsimp [lowerEmb] at this; omega))
    (fun _ ↦ T.refl _) T.trans
    (fun _ h ↦ by
      rw [(lowerEmb_mono _).map_inf, (lowerEmb_mono _).map_inf]; exact T.res _ h)

private noncomputable def upperPiece {n : ℕ}
    (T : LatticeTransferSystem (Fin (n + 2))) : LatticeTransferSystem (Fin (n + 1 - pivot T)) :=
  mk (fun c d ↦ T.rel (upperEmb (pivot T) c) (upperEmb (pivot T) d))
    (fun h ↦ Fin.le_iff_val_le_val.mpr
      (by have := Fin.le_iff_val_le_val.mp (T.le_of_rel h); dsimp [upperEmb] at this; omega))
    (fun _ ↦ T.refl _) T.trans
    (fun _ h ↦ by
      rw [(upperEmb_mono _).map_inf, (upperEmb_mono _).map_inf]; exact T.res _ h)

private lemma assemble_refl {n : ℕ} (i : Fin (n + 2))
    (T₁ : LatticeTransferSystem (Fin i)) (T₂ : LatticeTransferSystem (Fin (n + 1 - i)))
    (x : Fin (n + 2)) : (x = 0 ∧ x ≤ i) ∨
      (∃ a b : Fin i, x = lowerEmb i a ∧ x = lowerEmb i b ∧ T₁.rel a b) ∨
      (∃ c d : Fin (n + 1 - i), x = upperEmb i c ∧ x = upperEmb i d ∧ T₂.rel c d) := by
  by_cases hx0 : x = 0
  · exact Or.inl ⟨hx0, hx0 ▸ Fin.zero_le i⟩
  · by_cases hxi : x ≤ i
    · obtain ⟨a, rfl⟩ := exists_lowerEmb hx0 hxi
      exact Or.inr (Or.inl ⟨a, a, rfl, rfl, T₁.refl a⟩)
    · obtain ⟨c, rfl⟩ := exists_upperEmb hxi; exact Or.inr (Or.inr ⟨c, c, rfl, rfl, T₂.refl c⟩)

private def assemble {n : ℕ} (i : Fin (n + 2))
    (T₁ : LatticeTransferSystem (Fin i))
    (T₂ : LatticeTransferSystem (Fin (n + 1 - i))) : LatticeTransferSystem (Fin (n + 2)) :=
  mk (fun x y ↦ (x = 0 ∧ y ≤ i) ∨
      (∃ a b : Fin i, x = lowerEmb i a ∧ y = lowerEmb i b ∧ T₁.rel a b) ∨
      (∃ c d : Fin (n + 1 - i), x = upperEmb i c ∧ y = upperEmb i d ∧ T₂.rel c d))
    (by rintro x y (⟨rfl, _⟩ | ⟨a, b, rfl, rfl, hab⟩ | ⟨c, d, rfl, rfl, hcd⟩)
        · exact Fin.zero_le y
        · exact lowerEmb_mono i (T₁.le_of_rel hab)
        · exact upperEmb_mono i (T₂.le_of_rel hcd))
    (assemble_refl i T₁ T₂)
    (by rintro x y z (⟨rfl, hyi⟩ | ⟨a, b, rfl, rfl, hab⟩ | ⟨c, d, rfl, rfl, hcd⟩) hyz
        · rcases hyz with ⟨_, hzi⟩ | ⟨_, b', _, rfl, _⟩ | ⟨_, _, rfl, _, _⟩
          · exact Or.inl ⟨rfl, hzi⟩
          · exact Or.inl ⟨rfl, Fin.le_iff_val_le_val.mpr (by dsimp [lowerEmb]; omega)⟩
          · exfalso; have := Fin.le_iff_val_le_val.mp hyi; dsimp [upperEmb] at this; omega
        · rcases hyz with ⟨hy0, _⟩ | ⟨b', e, hbb', rfl, hbe⟩ | ⟨_, _, hbc', _, _⟩
          · exact absurd (congrArg Fin.val hy0) (by dsimp [lowerEmb]; omega)
          · cases lowerEmb_injective i hbb'
            exact Or.inr (Or.inl ⟨a, e, rfl, rfl, T₁.trans hab hbe⟩)
          · exfalso; have := congrArg Fin.val hbc'; dsimp [lowerEmb, upperEmb] at this; omega
        · rcases hyz with ⟨hy0, _⟩ | ⟨_, _, hdb', _, _⟩ | ⟨d', e, hdd', rfl, hde⟩
          · exact absurd (congrArg Fin.val hy0) (by dsimp [upperEmb]; omega)
          · exfalso; have := congrArg Fin.val hdb'; dsimp [lowerEmb, upperEmb] at this; omega
          · cases upperEmb_injective i hdd'
            exact Or.inr (Or.inr ⟨c, e, rfl, rfl, T₂.trans hcd hde⟩))
    (by rintro x y z (⟨rfl, hyi⟩ | ⟨a, b, rfl, rfl, hab⟩ | ⟨c, d, rfl, rfl, hcd⟩)
        · exact Or.inl ⟨le_antisymm inf_le_left (Fin.zero_le _), le_trans inf_le_left hyi⟩
        · by_cases hz0 : z = 0
          · subst hz0
            exact Or.inl ⟨le_antisymm inf_le_right (Fin.zero_le _),
              le_trans inf_le_right (Fin.zero_le i)⟩
          · by_cases hzi : z ≤ i
            · obtain ⟨e, rfl⟩ := exists_lowerEmb hz0 hzi
              rw [← (lowerEmb_mono i).map_inf, ← (lowerEmb_mono i).map_inf]
              exact Or.inr (Or.inl ⟨a ⊓ e, b ⊓ e, rfl, rfl, T₁.res e hab⟩)
            · have hiz : i.val < z.val := Nat.lt_of_not_ge (mt Fin.le_iff_val_le_val.mpr hzi)
              rw [inf_eq_left.mpr (Fin.le_iff_val_le_val.mpr (by dsimp [lowerEmb]; omega)),
                inf_eq_left.mpr (Fin.le_iff_val_le_val.mpr (by dsimp [lowerEmb]; omega))]
              exact Or.inr (Or.inl ⟨a, b, rfl, rfl, hab⟩)
        · by_cases hzi : z ≤ i
          · have hle := Fin.le_iff_val_le_val.mp hzi
            rw [inf_eq_right.mpr (Fin.le_iff_val_le_val.mpr (by dsimp [upperEmb]; omega)),
              inf_eq_right.mpr (Fin.le_iff_val_le_val.mpr (by dsimp [upperEmb]; omega))]
            exact assemble_refl i T₁ T₂ z
          · obtain ⟨e, rfl⟩ := exists_upperEmb hzi
            rw [← (upperEmb_mono i).map_inf, ← (upperEmb_mono i).map_inf]
            exact Or.inr (Or.inr ⟨c ⊓ e, d ⊓ e, rfl, rfl, T₂.res e hcd⟩))

private lemma assemble_rel_zero_iff {n : ℕ} (i : Fin (n + 2))
    (T₁ : LatticeTransferSystem (Fin i))
    (T₂ : LatticeTransferSystem (Fin (n + 1 - i))) (j : Fin (n + 2)) :
    (assemble i T₁ T₂).rel 0 j ↔ j ≤ i := by
  dsimp [assemble, mk, rel]; refine ⟨?_, fun h ↦ Or.inl ⟨rfl, h⟩⟩
  rintro (⟨_, h⟩ | ⟨_, _, h0, _, _⟩ | ⟨_, _, h0, _, _⟩)
  · exact h
  · exact absurd (congrArg Fin.val h0) (by dsimp [lowerEmb]; omega)
  · exact absurd (congrArg Fin.val h0) (by dsimp [upperEmb]; omega)

private lemma assemble_rel_lowerEmb_iff {n : ℕ} (i : Fin (n + 2))
    (T₁ : LatticeTransferSystem (Fin i))
    (T₂ : LatticeTransferSystem (Fin (n + 1 - i))) (a b : Fin i) :
    (assemble i T₁ T₂).rel (lowerEmb i a) (lowerEmb i b) ↔ T₁.rel a b := by
  simp only [assemble, mk_rel]; refine ⟨?_, fun h ↦ Or.inr (Or.inl ⟨a, b, rfl, rfl, h⟩)⟩
  rintro (⟨h0, _⟩ | ⟨a', b', ha, hb, h⟩ | ⟨_, _, hc, _, _⟩)
  · exact absurd (congrArg Fin.val h0) (by dsimp [lowerEmb]; omega)
  · cases lowerEmb_injective i ha; cases lowerEmb_injective i hb; exact h
  · exfalso; have := congrArg Fin.val hc; dsimp [lowerEmb, upperEmb] at this; omega

private lemma assemble_rel_upperEmb_iff {n : ℕ} (i : Fin (n + 2))
    (T₁ : LatticeTransferSystem (Fin i))
    (T₂ : LatticeTransferSystem (Fin (n + 1 - i))) (c d : Fin (n + 1 - i)) :
    (assemble i T₁ T₂).rel (upperEmb i c) (upperEmb i d) ↔ T₂.rel c d := by
  simp only [assemble, mk_rel]; refine ⟨?_, fun h ↦ Or.inr (Or.inr ⟨c, d, rfl, rfl, h⟩)⟩
  rintro (⟨h0, _⟩ | ⟨_, _, ha, _, _⟩ | ⟨c', d', hc, hd, h⟩)
  · exact absurd (congrArg Fin.val h0) (by dsimp [upperEmb]; omega)
  · exfalso; have := congrArg Fin.val ha; dsimp [lowerEmb, upperEmb] at this; omega
  · cases upperEmb_injective i hc; cases upperEmb_injective i hd; exact h

private lemma sigma_mk_eq_of_eq {n : ℕ} {i j : Fin (n + 2)} (hij : i = j)
    {A : LatticeTransferSystem (Fin i) × LatticeTransferSystem (Fin (n + 1 - i))}
    {B : LatticeTransferSystem (Fin j) × LatticeTransferSystem (Fin (n + 1 - j))}
    (h1 : ∀ a b : Fin i, A.1.rel a b ↔
      B.1.rel (a.cast (by rw [hij])) (b.cast (by rw [hij])))
    (h2 : ∀ c d : Fin (n + 1 - i), A.2.rel c d ↔
      B.2.rel (c.cast (by rw [hij])) (d.cast (by rw [hij]))) :
    (⟨i, A⟩ : Σ k : Fin (n + 2),
      LatticeTransferSystem (Fin k) × LatticeTransferSystem (Fin (n + 1 - k))) = ⟨j, B⟩ := by
  subst hij; congr 1; exact Prod.ext (ext h1) (ext h2)

/-- Catalanian pivot decomposition of transfer systems on `Fin (n + 2)` at the largest element
`i` satisfying `0 → i`. -/
noncomputable def finDecompEquiv (n : ℕ) :
    LatticeTransferSystem (Fin (n + 2)) ≃
      Σ i : Fin (n + 2),
        LatticeTransferSystem (Fin i) × LatticeTransferSystem (Fin (n + 1 - i)) where
  toFun T := ⟨pivot T, lowerPiece T, upperPiece T⟩
  invFun S := assemble S.1 S.2.1 S.2.2
  left_inv T := ext fun x y ↦ by
    simp only [assemble, lowerPiece, upperPiece, mk_rel]
    refine ⟨?_, fun hxy ↦ ?_⟩
    · rintro (⟨rfl, hyi⟩ | ⟨a, b, rfl, rfl, hab⟩ | ⟨c, d, rfl, rfl, hcd⟩)
      · exact (rel_zero_iff_le_pivot T y).mpr hyi
      · exact hab
      · exact hcd
    · by_cases hx0 : x = 0
      · subst hx0; exact Or.inl ⟨rfl, (rel_zero_iff_le_pivot T y).mp hxy⟩
      · by_cases hxi : x ≤ pivot T
        · have hyi : y ≤ pivot T := (rel_zero_iff_le_pivot T y).mp
            (T.trans ((rel_zero_iff_le_pivot T x).mpr hxi) hxy)
          have hy0 : y ≠ 0 := fun hy ↦ hx0 (le_antisymm (hy ▸ T.le_of_rel hxy) (Fin.zero_le x))
          obtain ⟨a, rfl⟩ := exists_lowerEmb hx0 hxi
          obtain ⟨b, rfl⟩ := exists_lowerEmb hy0 hyi
          exact Or.inr (Or.inl ⟨a, b, rfl, rfl, hxy⟩)
        · have hyi : ¬ y ≤ pivot T := fun hy ↦ hxi (le_trans (T.le_of_rel hxy) hy)
          obtain ⟨c, rfl⟩ := exists_upperEmb hxi
          obtain ⟨d, rfl⟩ := exists_upperEmb hyi
          exact Or.inr (Or.inr ⟨c, d, rfl, rfl, hxy⟩)
  right_inv := by
    rintro ⟨i, T₁, T₂⟩
    have hpiv : pivot (assemble i T₁ T₂) = i := le_antisymm
      ((assemble_rel_zero_iff i T₁ T₂ _).mp
        ((rel_zero_iff_le_pivot (assemble i T₁ T₂) _).mpr le_rfl))
      ((rel_zero_iff_le_pivot (assemble i T₁ T₂) i).mp
        ((assemble_rel_zero_iff i T₁ T₂ i).mpr le_rfl))
    refine sigma_mk_eq_of_eq hpiv (fun a b ↦ ?_) (fun c d ↦ ?_)
    · change (assemble i T₁ T₂).rel (lowerEmb _ a) (lowerEmb _ b) ↔ _
      have ha : lowerEmb (pivot (assemble i T₁ T₂)) a =
        lowerEmb i (a.cast (by rw [hpiv])) := rfl
      have hb : lowerEmb (pivot (assemble i T₁ T₂)) b =
        lowerEmb i (b.cast (by rw [hpiv])) := rfl
      rw [ha, hb]; exact assemble_rel_lowerEmb_iff i T₁ T₂ _ _
    · change (assemble i T₁ T₂).rel (upperEmb _ c) (upperEmb _ d) ↔ _
      have hc : upperEmb (pivot (assemble i T₁ T₂)) c =
          upperEmb i (c.cast (by rw [hpiv])) := Fin.ext (by simp [upperEmb, hpiv])
      have hd : upperEmb (pivot (assemble i T₁ T₂)) d =
          upperEmb i (d.cast (by rw [hpiv])) := Fin.ext (by simp [upperEmb, hpiv])
      rw [hc, hd]; exact assemble_rel_upperEmb_iff i T₁ T₂ _ _

private theorem natCard_fin_aux (k : ℕ) :
    Nat.card (LatticeTransferSystem (Fin k)) = catalan k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      have : Unique (LatticeTransferSystem (Fin 0)) := ⟨⟨⊥⟩, fun T ↦ ext fun x ↦ Fin.elim0 x⟩
      simp
    | 1 =>
      have : Unique (LatticeTransferSystem (Fin 1)) :=
        ⟨⟨⊥⟩, fun T ↦ ext fun x y ↦ by cases Subsingleton.elim x y; simp [T.refl x]⟩
      simp [catalan_succ]
    | n + 2 =>
      rw [Nat.card_congr (finDecompEquiv n), Nat.card_sigma, catalan_succ (n + 1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.card_prod, ih i.val (by omega), ih (n + 1 - i.val) (by omega)]

/-- The number of transfer systems on the finite chain `Fin (n + 1)` equals the `(n + 1)`-st
Catalan number `catalan (n + 1)`. -/
theorem natCard_fin (n : ℕ) :
    Nat.card (LatticeTransferSystem (Fin (n + 1))) = catalan (n + 1) := natCard_fin_aux (n + 1)

/-- On the singleton chain `Fin 1`, there is `1` transfer system. -/
theorem natCard_fin_one : Nat.card (LatticeTransferSystem (Fin 1)) = 1 :=
  (natCard_fin 0).trans catalan_one

/-- On the two-element chain `Fin 2`, there are `2` transfer systems. -/
theorem natCard_fin_two : Nat.card (LatticeTransferSystem (Fin 2)) = 2 :=
  (natCard_fin 1).trans catalan_two

/-- On the three-element chain `Fin 3`, there are `5` transfer systems. -/
theorem natCard_fin_three : Nat.card (LatticeTransferSystem (Fin 3)) = 5 :=
  (natCard_fin 2).trans catalan_three

/-- Explicit non-saturated transfer system on `Fin 3` with nontrivial transfers `0 → 1` and
`0 → 2`, omitting `1 → 2`. -/
def finThreeNonSaturated : LatticeTransferSystem (Fin 3) := ((finPivotEquiv 1).symm ⊥).val

@[simp] theorem finThreeNonSaturated_rel_iff {x y : Fin 3} :
    finThreeNonSaturated.rel x y ↔ x = 0 ∨ x = y := by
  simp only [finThreeNonSaturated, finPivotEquiv, Equiv.coe_fn_symm_mk, mk_rel]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨a, b, rfl, rfl, hab⟩)
    · exact Or.inl rfl
    · exact Or.inr (congrArg Fin.succ (bot_rel_iff.mp hab))
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Fin.cases (Or.inl rfl) (fun a ↦ Or.inr ⟨a, a, rfl, rfl, bot_rel_iff.mpr rfl⟩) x

/-- In `finThreeNonSaturated`, `0 → 1` holds. -/
theorem finThreeNonSaturated_rel_zero_one : finThreeNonSaturated.rel 0 1 := by simp

/-- In `finThreeNonSaturated`, `0 → 2` holds. -/
theorem finThreeNonSaturated_rel_zero_two : finThreeNonSaturated.rel 0 2 := by simp

/-- In `finThreeNonSaturated`, `1 → 2` does not hold. -/
theorem not_finThreeNonSaturated_rel_one_two : ¬ finThreeNonSaturated.rel 1 2 := by simp

/-- `finThreeNonSaturated` is not saturated on `Fin 3`, witnessing that two-out-of-three
saturation is nontrivial on chains of length at least three. -/
theorem not_isSaturated_finThreeNonSaturated : ¬ finThreeNonSaturated.IsSaturated := by
  rw [isSaturated_iff]; intro h
  exact not_finThreeNonSaturated_rel_one_two
    (h (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
      finThreeNonSaturated_rel_zero_two)

/-- The saturated hull of `finThreeNonSaturated` is the complete transfer system `⊤`. -/
theorem saturatedHull_finThreeNonSaturated : finThreeNonSaturated.saturatedHull = ⊤ := by
  ext x y; simp only [saturatedHull_rel_iff, top_rel_iff, finThreeNonSaturated_rel_iff]
  exact ⟨fun h ↦ h.1, fun hxy ↦ ⟨hxy, 0, Fin.zero_le x, Or.inl rfl⟩⟩

end ChainEnumeration

end LatticeTransferSystem

end AlgebraicTopology

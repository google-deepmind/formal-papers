module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability

/-!
# Non-Pure Shellable Simplicial Complexes and Cone Invariance

Combinatorial theory of non-pure shellability (in the sense of Björner and Wachs) for
`PreAbstractSimplicialComplex` and `AbstractSimplicialComplex`: non-pure shelling orders whose
facets form an antichain of nonempty finite vertex sets, prefix-attachment characterization of
dimension `card (F j) - 2`, pure specialization (`IsPure d → (IsNonpureShellable ↔ IsShellable d)`),
injective vertex-map transport, cone-vertex insertion and erasure invariance, and non-pure
shellable versus non-shellable witnesses.

## Main declarations

- `PreAbstractSimplicialComplex.IsNonpureShellingOrder`,
  `PreAbstractSimplicialComplex.IsNonpureShellable`,
  `AbstractSimplicialComplex.IsNonpureShellable`.
- `PreAbstractSimplicialComplex.IsNonpureShellingOrder.nonempty`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.injective`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.maximal_mem_ofFacets`,
  `PreAbstractSimplicialComplex.isNonpureShellingOrder_iff_prefix_inf`.
- `PreAbstractSimplicialComplex.IsShellingOrder.isNonpureShellingOrder`,
  `PreAbstractSimplicialComplex.IsNonpureShellingOrder.isShellingOrder_of_card`,
  `PreAbstractSimplicialComplex.IsPure.isNonpureShellable_iff_isShellable`,
  `AbstractSimplicialComplex.IsPure.isNonpureShellable_iff_isShellable`.
- `PreAbstractSimplicialComplex.IsNonpureShellingOrder.image`,
  `PreAbstractSimplicialComplex.isNonpureShellable_map_iff`,
  `PreAbstractSimplicialComplex.isNonpureShellingOrder_insert_iff`,
  `PreAbstractSimplicialComplex.isNonpureShellingOrder_erase_iff`.
- `PreAbstractSimplicialComplex.triangleUnionEdge`,
  `PreAbstractSimplicialComplex.isNonpureShellable_triangleUnionEdge`,
  `PreAbstractSimplicialComplex.not_isPure_triangleUnionEdge`,
  `PreAbstractSimplicialComplex.not_isNonpureShellable_disjointTwoEdges`.
-/

public section

namespace PreAbstractSimplicialComplex

/-! ### 1. Non-pure shelling orders and non-pure shellability -/

section Definitions

variable {ι : Type*}

/-- A family `F : Fin m → Finset ι` is a non-pure shelling order if each `F j` is nonempty,
no `F j₁` is contained in another `F j₂` (`F j₁ ⊆ F j₂ → j₁ = j₂`), and for all `i < j` there
exist `k < j` and `x ∈ F j` with `F i ∩ F j ⊆ F k ∩ F j = F j \ {x}`. -/
def IsNonpureShellingOrder {m : ℕ} (F : Fin m → Finset ι) : Prop :=
  (∀ j : Fin m, (F j).Nonempty) ∧
  (∀ j₁ j₂ : Fin m, F j₁ ⊆ F j₂ → j₁ = j₂) ∧
  ∀ ⦃i j : Fin m⦄, i < j →
    ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧
      ((F i : Set ι) ∩ (F j : Set ι) ⊆ (F k : Set ι) ∩ (F j : Set ι)) ∧
      ((F k : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x})

/-- Definitional characterization of `IsNonpureShellingOrder F`. -/
theorem isNonpureShellingOrder_def {m : ℕ} (F : Fin m → Finset ι) :
    IsNonpureShellingOrder F ↔
      (∀ j : Fin m, (F j).Nonempty) ∧
      (∀ j₁ j₂ : Fin m, F j₁ ⊆ F j₂ → j₁ = j₂) ∧
      ∀ ⦃i j : Fin m⦄, i < j →
        ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧
          ((F i : Set ι) ∩ (F j : Set ι) ⊆ (F k : Set ι) ∩ (F j : Set ι)) ∧
          ((F k : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x}) := by rfl

/-- Explicit-quantifier characterization of `IsNonpureShellingOrder F`. -/
theorem isNonpureShellingOrder_iff {m : ℕ} {F : Fin m → Finset ι} :
    IsNonpureShellingOrder F ↔
      (∀ j : Fin m, (F j).Nonempty) ∧
      (∀ j₁ j₂ : Fin m, F j₁ ⊆ F j₂ → j₁ = j₂) ∧
      ∀ i j : Fin m, i < j →
        ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧
          ((F i : Set ι) ∩ (F j : Set ι) ⊆ (F k : Set ι) ∩ (F j : Set ι)) ∧
          ((F k : Set ι) ∩ (F j : Set ι) = (F j : Set ι) \ {x}) := by
  rw [isNonpureShellingOrder_def]

/-- Under `[DecidableEq ι]`, `IsNonpureShellingOrder F` is characterized via `Finset`
intersections and `Finset.erase`. -/
theorem isNonpureShellingOrder_iff_finset [DecidableEq ι] {m : ℕ} {F : Fin m → Finset ι} :
    IsNonpureShellingOrder F ↔
      (∀ j : Fin m, (F j).Nonempty) ∧
      (∀ j₁ j₂ : Fin m, F j₁ ⊆ F j₂ → j₁ = j₂) ∧
      ∀ i j : Fin m, i < j →
        ∃ (k : Fin m) (x : ι), k < j ∧ x ∈ F j ∧
          F i ∩ F j ⊆ F k ∩ F j ∧ F k ∩ F j = (F j).erase x := by
  rw [isNonpureShellingOrder_iff]
  refine and_congr_right' (and_congr_right' (forall₃_congr fun _ _ _ ↦
    exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right' (and_congr_right' ?_)))
  rw [← Finset.coe_inter, ← Finset.coe_inter, Finset.coe_subset, ← Finset.coe_erase,
    Finset.coe_inj]

/-- Every facet in a non-pure shelling order is nonempty. -/
theorem IsNonpureShellingOrder.nonempty {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) (j : Fin m) : (F j).Nonempty :=
  hF.1 j

/-- Every non-pure shelling order `F : Fin m → Finset ι` is injective. -/
theorem IsNonpureShellingOrder.injective {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) : Function.Injective F := fun j₁ j₂ h ↦
  hF.2.1 j₁ j₂ h.subset

/-- Every indexed set `F j` in a non-pure shelling order is a facet (maximal face) of
`ofFacets F`. -/
theorem IsNonpureShellingOrder.maximal_mem_ofFacets {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) (j : Fin m) : Maximal (· ∈ ofFacets F) (F j) := by
  refine ⟨mem_ofFacets_iff.mpr ⟨hF.nonempty j, j, Finset.Subset.rfl⟩, fun τ hτ hsub ↦ ?_⟩
  obtain ⟨_, j₂, hj₂⟩ := mem_ofFacets_iff.mp hτ
  obtain rfl := hF.2.1 j j₂ (hsub.trans hj₂)
  exact hj₂

/-- A simplicial precomplex `K` is non-pure shellable if `K = ofFacets F` for some non-pure
shelling order `F : Fin m → Finset ι`. -/
def IsNonpureShellable (K : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ (m : ℕ) (F : Fin m → Finset ι), IsNonpureShellingOrder F ∧ K = ofFacets F

/-- Definitional characterization of `K.IsNonpureShellable`. -/
theorem isNonpureShellable_def (K : PreAbstractSimplicialComplex ι) :
    K.IsNonpureShellable ↔
      ∃ (m : ℕ) (F : Fin m → Finset ι), IsNonpureShellingOrder F ∧ K = ofFacets F := by rfl

/-- Unfolding equivalence for `K.IsNonpureShellable`. -/
theorem isNonpureShellable_iff {K : PreAbstractSimplicialComplex ι} :
    K.IsNonpureShellable ↔
      ∃ (m : ℕ) (F : Fin m → Finset ι), IsNonpureShellingOrder F ∧ K = ofFacets F := by rfl

/-- Every non-pure shellable precomplex has finitely many faces. -/
theorem IsNonpureShellable.finite_faces {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsNonpureShellable) : K.faces.Finite := by
  obtain ⟨_, F, _, rfl⟩ := isNonpureShellable_iff.mp hK
  exact finite_faces_ofFacets F

end Definitions

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- An abstract simplicial complex `K` is non-pure shellable if its underlying simplicial
precomplex is non-pure shellable. -/
def IsNonpureShellable (K : AbstractSimplicialComplex ι) : Prop :=
  K.toPreAbstractSimplicialComplex.IsNonpureShellable

/-- Definitional bridge from `AbstractSimplicialComplex.IsNonpureShellable` to
`PreAbstractSimplicialComplex.IsNonpureShellable`. -/
theorem isNonpureShellable_def (K : AbstractSimplicialComplex ι) :
    K.IsNonpureShellable ↔ K.toPreAbstractSimplicialComplex.IsNonpureShellable := by rfl

/-- Explicit shelling-order characterization of `K.IsNonpureShellable`. -/
theorem isNonpureShellable_iff {K : AbstractSimplicialComplex ι} :
    K.IsNonpureShellable ↔
      ∃ (m : ℕ) (F : Fin m → Finset ι),
        PreAbstractSimplicialComplex.IsNonpureShellingOrder F ∧
        K.toPreAbstractSimplicialComplex = PreAbstractSimplicialComplex.ofFacets F := by
  rw [isNonpureShellable_def, PreAbstractSimplicialComplex.isNonpureShellable_iff]

/-- The underlying precomplex of `K` is non-pure shellable iff `K` is. -/
@[simp, grind =]
theorem toPreAbstractSimplicialComplex_isNonpureShellable (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.IsNonpureShellable ↔ K.IsNonpureShellable := by rfl

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

/-! ### 2. Prefix attachment characterization and pure equivalence -/

section PrefixAndPure

variable {ι : Type*}

/-- Prefix-attachment characterization of non-pure shelling orders: an antichain family
`F : Fin m → Finset ι` of nonempty sets is a non-pure shelling order iff for every `j` with
`0 < j.1` and `2 ≤ (F j).card`, `ofFacetsPrefix F j ⊓ simplex (F j)` is nonvoid and pure of
dimension `(F j).card - 2`. -/
theorem isNonpureShellingOrder_iff_prefix_inf {m : ℕ} {F : Fin m → Finset ι}
    (hne : ∀ j : Fin m, (F j).Nonempty)
    (hanti : ∀ j₁ j₂ : Fin m, F j₁ ⊆ F j₂ → j₁ = j₂) :
    IsNonpureShellingOrder F ↔ ∀ j : Fin m, 0 < j.1 → 2 ≤ (F j).card →
      ofFacetsPrefix F j ⊓ simplex (F j) ≠ ⊥ ∧
      (ofFacetsPrefix F j ⊓ simplex (F j)).IsPure ((F j).card - 2) := by
  classical
  constructor
  · intro hF j hj hcard
    obtain ⟨_, _, hshell⟩ := isNonpureShellingOrder_iff_finset.mp hF
    obtain ⟨k₀, x₀, hk₀j, hx₀j, _, hk₀er⟩ := hshell ⟨0, hj.trans j.2⟩ j hj
    have hne_inf : ofFacetsPrefix F j ⊓ simplex (F j) ≠ ⊥ := fun hbot ↦ by
      have hρne : ((F j).erase x₀).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hx₀j]; omega)
      have hρmem : (F j).erase x₀ ∈ ofFacetsPrefix F j ⊓ simplex (F j) :=
        mem_inf.mpr ⟨mem_ofFacetsPrefix_iff.mpr ⟨hρne, k₀, hk₀j, hk₀er ▸ Finset.inter_subset_left⟩,
          mem_simplex.mpr ⟨hρne, Finset.erase_subset x₀ (F j)⟩⟩
      rw [hbot] at hρmem; exact hρmem.elim
    refine ⟨hne_inf, isPure_iff.mpr fun τ hτ ↦ ?_⟩
    obtain ⟨hτpre, hτsim⟩ := mem_inf.mp hτ
    obtain ⟨hτne, i, hij, hτi⟩ := mem_ofFacetsPrefix_iff.mp hτpre
    obtain ⟨k, x, hkj, hxj, hsub, hker⟩ := hshell i j hij
    have hτρ : τ ⊆ (F j).erase x := by
      rw [← hker]; exact (Finset.subset_inter hτi (mem_simplex.mp hτsim).2).trans hsub
    refine ⟨(F j).erase x, mem_inf.mpr ⟨mem_ofFacetsPrefix_iff.mpr
      ⟨hτne.mono hτρ, k, hkj, hker ▸ Finset.inter_subset_left⟩,
      mem_simplex.mpr ⟨hτne.mono hτρ, Finset.erase_subset x (F j)⟩⟩, hτρ, ?_⟩
    rw [Finset.card_erase_of_mem hxj]; omega
  · intro hatt
    refine isNonpureShellingOrder_iff_finset.mpr ⟨hne, hanti, fun i j hij ↦ ?_⟩
    by_cases hcard : 2 ≤ (F j).card
    · obtain ⟨hne_inf, hpure⟩ := hatt j (Nat.zero_lt_of_lt hij) hcard
      have hexτ : ∃ τ ∈ ofFacetsPrefix F j ⊓ simplex (F j), F i ∩ F j ⊆ τ := by
        rcases (F i ∩ F j).eq_empty_or_nonempty with hemp | hne_inter
        · have hexL : ∃ τ, τ ∈ ofFacetsPrefix F j ⊓ simplex (F j) := by
            by_contra hall; push Not at hall
            exact hne_inf (SetLike.ext fun τ ↦ ⟨fun h ↦ False.elim (hall τ h), False.elim⟩)
          obtain ⟨τ, hτ⟩ := hexL; exact ⟨τ, hτ, hemp ▸ Finset.empty_subset τ⟩
        · exact ⟨F i ∩ F j, mem_inf.mpr ⟨mem_ofFacetsPrefix_iff.mpr
            ⟨hne_inter, i, hij, Finset.inter_subset_left⟩,
            mem_simplex.mpr ⟨hne_inter, Finset.inter_subset_right⟩⟩, Finset.Subset.rfl⟩
      obtain ⟨τ, hτL, hsubτ⟩ := hexτ
      obtain ⟨ρ, hρL, hτρ, hρcard⟩ := isPure_iff.mp hpure τ hτL
      obtain ⟨hρpre, hρsim⟩ := mem_inf.mp hρL
      obtain ⟨_, k, hkj, hρk⟩ := mem_ofFacetsPrefix_iff.mp hρpre
      have hρj : ρ ⊆ F j := (mem_simplex.mp hρsim).2
      obtain ⟨x, hxj, hxρ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
        ⟨hρj, fun heq ↦ by rw [heq] at hρcard; omega⟩)
      have hρeq : ρ = (F j).erase x := Finset.eq_of_subset_of_card_le
        (Finset.subset_erase.mpr ⟨hρj, hxρ⟩)
        (by rw [Finset.card_erase_of_mem hxj, hρcard]; omega)
      have hxnotk : x ∉ F k ∩ F j := fun hxk ↦ by
        have hsub_jk : F j ⊆ F k := by
          rw [← Finset.insert_erase hxj, ← hρeq]
          exact Finset.insert_subset (Finset.mem_inter.mp hxk).1 hρk
        exact hkj.ne' (hanti j k hsub_jk)
      have hker : F k ∩ F j = (F j).erase x := Finset.Subset.antisymm
        (Finset.subset_erase.mpr ⟨Finset.inter_subset_right, hxnotk⟩)
        (hρeq ▸ Finset.subset_inter hρk hρj)
      exact ⟨k, x, hkj, hxj, (hsubτ.trans hτρ).trans (by rw [hρeq, hker]), hker⟩
    · have hcard1 : (F j).card = 1 := by
        have hpos : 0 < (F j).card := Finset.card_pos.mpr (hne j)
        omega
      obtain ⟨x, hFx⟩ := Finset.card_eq_one.mp hcard1
      have hxnoti : x ∉ F i := fun hxi ↦
        hij.ne' (hanti j i (by rw [hFx, Finset.singleton_subset_iff]; exact hxi))
      refine ⟨i, x, hij, hFx ▸ Finset.mem_singleton_self x, Finset.Subset.rfl, ?_⟩
      rw [hFx]; simp [hxnoti]

/-- Every pure shelling order `IsShellingOrder d F` is a non-pure shelling order. -/
theorem IsShellingOrder.isNonpureShellingOrder {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) : IsNonpureShellingOrder F := by
  have hFdef := isShellingOrder_def d F |>.mp hF
  refine ⟨fun j ↦ Finset.card_pos.mp (by rw [hFdef.1 j]; omega), fun j₁ j₂ hsub ↦ ?_, hFdef.2⟩
  exact hF.injective (Finset.eq_of_subset_of_card_le hsub (by rw [hFdef.1 j₁, hFdef.1 j₂]))

/-- A non-pure shelling order whose facets all have cardinality `d + 1` is a pure shelling order
of dimension `d`. -/
theorem IsNonpureShellingOrder.isShellingOrder_of_card {d m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) (hcard : ∀ j : Fin m, (F j).card = d + 1) :
    IsShellingOrder d F :=
  (isShellingOrder_def d F).mpr ⟨hcard, hF.2.2⟩

/-- Every shellable precomplex of dimension `d` is non-pure shellable. -/
theorem IsNonpureShellable.of_isShellable {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsShellable d) : K.IsNonpureShellable := by
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.mp hK
  exact isNonpureShellable_iff.mpr ⟨m, F, hF.isNonpureShellingOrder, rfl⟩

/-- A pure `d`-dimensional simplicial precomplex is non-pure shellable iff it is shellable of
dimension `d`. -/
theorem IsPure.isNonpureShellable_iff_isShellable {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hpure : K.IsPure d) : K.IsNonpureShellable ↔ K.IsShellable d := by
  refine ⟨fun hnp ↦ ?_, IsNonpureShellable.of_isShellable⟩
  obtain ⟨m, F, hF, hEq⟩ := isNonpureShellable_iff.mp hnp
  refine isShellable_iff.mpr ⟨m, F, hF.isShellingOrder_of_card fun j ↦ ?_, hEq⟩
  have hmax := hF.maximal_mem_ofFacets j
  rw [← hEq] at hmax
  exact hpure.card_eq_of_maximal hmax

end PrefixAndPure

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- Every shellable abstract simplicial complex of dimension `d` is non-pure shellable. -/
theorem IsNonpureShellable.of_isShellable {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsShellable d) : K.IsNonpureShellable :=
  PreAbstractSimplicialComplex.IsNonpureShellable.of_isShellable
    ((isShellable_def K d).mp hK)

/-- A pure `d`-dimensional abstract simplicial complex is non-pure shellable iff it is shellable
of dimension `d`. -/
theorem IsPure.isNonpureShellable_iff_isShellable {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hpure : K.toPreAbstractSimplicialComplex.IsPure d) :
    K.IsNonpureShellable ↔ K.IsShellable d := by
  rw [isNonpureShellable_def, isShellable_def]
  exact hpure.isNonpureShellable_iff_isShellable

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

/-! ### 3. Relabeling transport and cone-vertex invariance -/

section TransportAndCone

variable {ι κ : Type*}

private theorem ofFacets_image_nonpure [DecidableEq κ] {m : ℕ} (F : Fin m → Finset ι)
    (f : ι → κ) : (ofFacets F).map f = ofFacets (fun j ↦ (F j).image f) := by
  classical
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_map_iff, mem_ofFacets_iff]
  refine ⟨fun ⟨σ, hσ, hEq⟩ ↦ let ⟨hσne, j, hσj⟩ := mem_ofFacets_iff.mp hσ
      ⟨hEq ▸ hσne.image f, j, hEq ▸ Finset.image_subset_image hσj⟩,
    fun ⟨hτne, j, hτj⟩ ↦ ?_⟩
  let σ : Finset ι := (F j).filter fun x ↦ f x ∈ τ
  have himg : σ.image f = τ := by
    ext y; simp only [σ, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, ⟨_, hy⟩, heq⟩ ↦ heq ▸ hy, fun hy ↦ by
      obtain ⟨x, hxFj, rfl⟩ := Finset.mem_image.mp (hτj hy); exact ⟨x, ⟨hxFj, hy⟩, rfl⟩⟩
  obtain ⟨y, hy⟩ := hτne; obtain ⟨x, hx, _⟩ := Finset.mem_image.mp (himg.symm ▸ hy)
  exact ⟨σ, mem_ofFacets_iff.mpr ⟨⟨x, hx⟩, j, Finset.filter_subset _ _⟩, himg⟩

/-- Pushing a non-pure shelling order forward along an injective map `f : ι → κ` yields a
non-pure shelling order. -/
theorem IsNonpureShellingOrder.image [DecidableEq κ] {m : ℕ} {F : Fin m → Finset ι}
    (hF : IsNonpureShellingOrder F) {f : ι → κ} (hf : Function.Injective f) :
    IsNonpureShellingOrder (fun j ↦ (F j).image f) := by
  classical
  obtain ⟨hne, hanti, hshell⟩ := isNonpureShellingOrder_iff_finset.mp hF
  refine isNonpureShellingOrder_iff_finset.mpr
    ⟨fun j ↦ (hne j).image f,
     fun j₁ j₂ hsub ↦ hanti j₁ j₂ ((Finset.image_subset_image_iff hf).mp hsub),
     fun i j hij ↦ ?_⟩
  obtain ⟨k, x, hkj, hxj, hsub, hker⟩ := hshell i j hij
  exact ⟨k, f x, hkj, Finset.mem_image_of_mem f hxj,
    by rw [← Finset.image_inter _ _ hf, ← Finset.image_inter _ _ hf]
       exact Finset.image_subset_image hsub,
    by rw [← Finset.image_inter _ _ hf, hker, Finset.image_erase hf]⟩

/-- Injective vertex relabeling preserves and reflects non-pure shellability. -/
theorem isNonpureShellable_map_iff [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
    {f : ι → κ} (hf : Function.Injective f) :
    (K.map f).IsNonpureShellable ↔ K.IsNonpureShellable := by
  classical
  rw [isNonpureShellable_iff, isNonpureShellable_iff]
  refine ⟨fun ⟨m, G, hG, hEq⟩ ↦ ?_,
    fun ⟨m, F, hF, hEq⟩ ↦ ⟨m, fun j ↦ (F j).image f, hF.image hf, hEq ▸ ofFacets_image_nonpure F f⟩⟩
  obtain ⟨hne, hanti, hshell⟩ := isNonpureShellingOrder_iff_finset.mp hG
  choose F hFK hFimg using fun j : Fin m ↦ mem_map_iff.mp (hEq ▸ mem_ofFacets_iff.mpr
    ⟨hne j, j, Finset.Subset.rfl⟩)
  have hFshell : IsNonpureShellingOrder F := by
    refine isNonpureShellingOrder_iff_finset.mpr ⟨fun j ↦ ?_, fun j₁ j₂ hsub ↦ ?_, fun i j hij ↦ ?_⟩
    · obtain ⟨y, hy⟩ := hne j
      obtain ⟨x, hx, _⟩ := Finset.mem_image.mp (hFimg j ▸ hy)
      exact ⟨x, hx⟩
    · exact hanti j₁ j₂ (by rw [← hFimg j₁, ← hFimg j₂]; exact Finset.image_subset_image hsub)
    · obtain ⟨k, y, hkj, hyj, hsub, hker⟩ := hshell i j hij
      obtain ⟨x, hxFj, rfl⟩ := Finset.mem_image.mp (hFimg j ▸ hyj)
      refine ⟨k, x, hkj, hxFj, ?_, Finset.image_injective hf ?_⟩
      · rw [← Finset.image_subset_image_iff hf, Finset.image_inter _ _ hf,
          Finset.image_inter _ _ hf, hFimg i, hFimg j, hFimg k]; exact hsub
      · rw [Finset.image_inter _ _ hf, Finset.image_erase hf, hFimg k, hFimg j]; exact hker
  have hmap : K.map f = (ofFacets F).map f := by
    rw [hEq, ofFacets_image_nonpure]; simp only [hFimg]
  refine ⟨m, F, hFshell, SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩⟩
  · obtain ⟨σ', hσ', heq⟩ := mem_map_iff.mp (hmap ▸ mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
    exact (Finset.image_injective hf heq) ▸ hσ'
  · obtain ⟨σ', hσ', heq⟩ := mem_map_iff.mp (hmap.symm ▸ mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
    exact (Finset.image_injective hf heq) ▸ hσ'

/-- Inserting a fresh cone vertex `v` (`∀ j, v ∉ F j`) into every facet of a family of nonempty
sets preserves and reflects non-pure shelling orders. -/
theorem isNonpureShellingOrder_insert_iff [DecidableEq ι] {m : ℕ} (F : Fin m → Finset ι)
    (hne : ∀ j : Fin m, (F j).Nonempty) {v : ι} (hv : ∀ j : Fin m, v ∉ F j) :
    IsNonpureShellingOrder (fun j ↦ insert v (F j)) ↔ IsNonpureShellingOrder F := by
  simp only [isNonpureShellingOrder_iff_finset]
  constructor
  · rintro ⟨_, hanti, hshell⟩
    refine ⟨hne, fun j₁ j₂ hsub ↦ hanti j₁ j₂ (Finset.insert_subset_insert v hsub),
      fun i j hij ↦ ?_⟩
    obtain ⟨k, x, hkj, hxj, hsub, hker⟩ := hshell i j hij
    have hne_vx : x ≠ v := fun heq ↦ by
      have hv_mem : v ∈ insert v (F i) ∩ insert v (F j) :=
        Finset.mem_inter.mpr ⟨Finset.mem_insert_self v _, Finset.mem_insert_self v _⟩
      have hv_sub := hsub hv_mem
      rw [hker, heq] at hv_sub
      exact Finset.notMem_erase v _ hv_sub
    have hxFj : x ∈ F j := Finset.mem_of_mem_insert_of_ne hxj hne_vx
    refine ⟨k, x, hkj, hxFj, fun y hy ↦ ?_, ?_⟩
    · have hy' : y ∈ insert v (F i) ∩ insert v (F j) :=
        Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1,
          Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).2⟩
      have hyk := hsub hy'
      have hyne : y ≠ v := fun heq ↦ hv j (heq ▸ (Finset.mem_inter.mp hy).2)
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_of_mem_insert_of_ne (Finset.mem_inter.mp hyk).1 hyne,
          (Finset.mem_inter.mp hy).2⟩
    · ext y
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨hyk, hyj⟩
        have hy' : y ∈ insert v (F k) ∩ insert v (F j) :=
          Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hyk, Finset.mem_insert_of_mem hyj⟩
        rw [hker] at hy'
        exact ⟨(Finset.mem_erase.mp hy').1, hyj⟩
      · rintro ⟨hyx, hyj⟩
        have hy' : y ∈ (insert v (F j)).erase x :=
          Finset.mem_erase.mpr ⟨hyx, Finset.mem_insert_of_mem hyj⟩
        rw [← hker] at hy'
        have hyne : y ≠ v := fun heq ↦ hv j (heq ▸ hyj)
        exact ⟨Finset.mem_of_mem_insert_of_ne (Finset.mem_inter.mp hy').1 hyne, hyj⟩
  · rintro ⟨_, hanti, hshell⟩
    refine ⟨fun j ↦ Finset.insert_nonempty v (F j), fun j₁ j₂ hsub ↦ hanti j₁ j₂ ?_,
      fun i j hij ↦ ?_⟩
    · intro y hy
      have hyne : y ≠ v := fun heq ↦ hv j₁ (heq ▸ hy)
      exact Finset.mem_of_mem_insert_of_ne (hsub (Finset.mem_insert_of_mem hy)) hyne
    · obtain ⟨k, x, hkj, hxj, hsub, hker⟩ := hshell i j hij
      have hne_xv : x ≠ v := fun heq ↦ hv j (heq ▸ hxj)
      refine ⟨k, x, hkj, Finset.mem_insert_of_mem hxj, fun y hy ↦ ?_, ?_⟩
      · rcases eq_or_ne y v with heq | hyne
        · subst heq
          exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self y _, Finset.mem_insert_self y _⟩
        · have hyij : y ∈ F i ∩ F j := Finset.mem_inter.mpr
            ⟨Finset.mem_of_mem_insert_of_ne (Finset.mem_inter.mp hy).1 hyne,
              Finset.mem_of_mem_insert_of_ne (Finset.mem_inter.mp hy).2 hyne⟩
          have hykj := hsub hyij
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hykj).1,
              Finset.mem_insert_of_mem (Finset.mem_inter.mp hykj).2⟩
      · ext y
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hyk | hyk, hyj | hyj⟩
          · exact ⟨hyk ▸ hne_xv.symm, Or.inl hyk⟩
          · exact absurd (hyk ▸ hyj) (hv j)
          · exact absurd (hyj ▸ hyk) (hv k)
          · have hy' : y ∈ F k ∩ F j := Finset.mem_inter.mpr ⟨hyk, hyj⟩
            rw [hker] at hy'
            exact ⟨(Finset.mem_erase.mp hy').1, Or.inr hyj⟩
        · rintro ⟨hyx, hyj | hyj⟩
          · exact ⟨Or.inl hyj, Or.inl hyj⟩
          · have hy' : y ∈ (F j).erase x := Finset.mem_erase.mpr ⟨hyx, hyj⟩
            rw [← hker] at hy'
            exact ⟨Or.inr (Finset.mem_inter.mp hy').1, Or.inr hyj⟩

/-- Erasing a cone vertex `v` contained in every facet (assuming each erased facet stays nonempty)
preserves and reflects non-pure shelling orders. -/
theorem isNonpureShellingOrder_erase_iff [DecidableEq ι] {m : ℕ} (G : Fin m → Finset ι)
    {v : ι} (hv : ∀ j : Fin m, v ∈ G j) (hnonempty : ∀ j : Fin m, ((G j).erase v).Nonempty) :
    IsNonpureShellingOrder (fun j ↦ (G j).erase v) ↔ IsNonpureShellingOrder G := by
  have hnot : ∀ j : Fin m, v ∉ (G j).erase v := fun j ↦ Finset.notMem_erase v (G j)
  have heq : (fun j ↦ insert v ((G j).erase v)) = G := funext fun j ↦ Finset.insert_erase (hv j)
  rw [← isNonpureShellingOrder_insert_iff (fun j ↦ (G j).erase v) hnonempty hnot, heq]

end TransportAndCone

/-! ### 4. Non-pure shellable and non-shellable witnesses -/

section Witnesses

variable {ι : Type*}

/-- Non-pure witness on `Fin 4`: a triangle `{0, 1, 2}` glued at vertex `2` to an edge `{2, 3}`,
which is non-pure shellable yet not pure of any dimension. -/
def triangleUnionEdge : PreAbstractSimplicialComplex (Fin 4) :=
  simplex ({0, 1, 2} : Finset (Fin 4)) ⊔ simplex {2, 3}

/-- Definitional formula for `triangleUnionEdge`. -/
theorem triangleUnionEdge_def :
    triangleUnionEdge = simplex ({0, 1, 2} : Finset (Fin 4)) ⊔ simplex {2, 3} := by rfl

/-- Membership characterization for `triangleUnionEdge`. -/
@[simp, grind =]
theorem mem_triangleUnionEdge {σ : Finset (Fin 4)} :
    σ ∈ triangleUnionEdge ↔ σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {2, 3}) := by
  rw [triangleUnionEdge_def, mem_sup, mem_simplex, mem_simplex, and_or_left]

/-- `triangleUnionEdge` is non-pure shellable via `F = ![{0, 1, 2}, {2, 3}]`. -/
theorem isNonpureShellable_triangleUnionEdge : triangleUnionEdge.IsNonpureShellable := by
  let F : Fin 2 → Finset (Fin 4) := ![{0, 1, 2}, {2, 3}]
  refine ⟨2, F, isNonpureShellingOrder_iff_finset.mpr ⟨fun j ↦ ?_, fun j₁ j₂ hsub ↦ ?_,
    fun i j hij ↦ ?_⟩, SetLike.ext fun σ ↦ ?_⟩
  · fin_cases j <;> decide
  · fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exact absurd hsub (by decide)
    · exact absurd hsub (by decide)
    · rfl
  · obtain rfl : i = 0 := Fin.ext (by have := i.2; have := j.2; omega)
    obtain rfl : j = 1 := Fin.ext (by have := j.2; omega)
    exact ⟨0, 3, by decide, by decide, Finset.Subset.rfl, by decide⟩
  · rw [mem_triangleUnionEdge, mem_ofFacets_iff]
    refine ⟨fun ⟨hσ, hsub⟩ ↦ ⟨hσ, hsub.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)⟩,
      fun ⟨hσ, j, hj⟩ ↦ ⟨hσ, ?_⟩⟩
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj

/-- `triangleUnionEdge` is not pure of any dimension `d`. -/
theorem not_isPure_triangleUnionEdge (d : ℕ) : ¬ triangleUnionEdge.IsPure d := by
  intro hpure
  have hmax1 : Maximal (· ∈ triangleUnionEdge) ({0, 1, 2} : Finset (Fin 4)) := by
    refine ⟨mem_triangleUnionEdge.mpr ⟨by decide, Or.inl Finset.Subset.rfl⟩, fun τ hτ hsub ↦ ?_⟩
    obtain ⟨_, hτ0 | hτ1⟩ := mem_triangleUnionEdge.mp hτ
    · exact hτ0
    · exact False.elim (by have : (0 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) := hτ1 (hsub (by decide))
                           simp at this)
  have hmax2 : Maximal (· ∈ triangleUnionEdge) ({2, 3} : Finset (Fin 4)) := by
    refine ⟨mem_triangleUnionEdge.mpr ⟨by decide, Or.inr Finset.Subset.rfl⟩, fun τ hτ hsub ↦ ?_⟩
    obtain ⟨_, hτ0 | hτ1⟩ := mem_triangleUnionEdge.mp hτ
    · exact False.elim (by have : (3 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) :=
                             hτ0 (hsub (by decide))
                           simp at this)
    · exact hτ1
  have hc1 := hpure.card_eq_of_maximal hmax1
  have hc2 := hpure.card_eq_of_maximal hmax2
  simp at hc1 hc2
  omega

/-- The disconnected pure one-complex `disjointTwoEdges` on `Fin 4` is not non-pure shellable. -/
theorem not_isNonpureShellable_disjointTwoEdges : ¬ disjointTwoEdges.IsNonpureShellable := by
  intro hnp
  exact not_isShellable_disjointTwoEdges
    ((isPure_disjointTwoEdges.isNonpureShellable_iff_isShellable).mp hnp)

end Witnesses

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- Non-vacuity positive witness: there exists a non-pure shellable abstract simplicial complex
on `Fin 4`. -/
theorem exists_isNonpureShellable_fin_four :
    ∃ K : AbstractSimplicialComplex (Fin 4), K.IsNonpureShellable := by
  let L : PreAbstractSimplicialComplex (Fin 4) := PreAbstractSimplicialComplex.triangleUnionEdge
  have hv : ∀ v : Fin 4, ({v} : Finset (Fin 4)) ∈ L.faces := fun v ↦ by
    fin_cases v <;> exact PreAbstractSimplicialComplex.mem_triangleUnionEdge.mpr
      ⟨by simp, by decide⟩
  exact ⟨⟨L, hv⟩, PreAbstractSimplicialComplex.isNonpureShellable_triangleUnionEdge⟩

/-- Non-tautology negative witness: there exists a finite abstract simplicial complex on `Fin 4`
that is not non-pure shellable. -/
theorem exists_not_isNonpureShellable_fin_four :
    ∃ K : AbstractSimplicialComplex (Fin 4), ¬ K.IsNonpureShellable := by
  let D : PreAbstractSimplicialComplex (Fin 4) := PreAbstractSimplicialComplex.disjointTwoEdges
  have hv : ∀ v : Fin 4, ({v} : Finset (Fin 4)) ∈ D.faces := fun v ↦ by
    fin_cases v <;> exact PreAbstractSimplicialComplex.mem_disjointTwoEdges.mpr
      ⟨by simp, by decide⟩
  exact ⟨⟨D, hv⟩, PreAbstractSimplicialComplex.not_isNonpureShellable_disjointTwoEdges⟩

end AbstractSimplicialComplex

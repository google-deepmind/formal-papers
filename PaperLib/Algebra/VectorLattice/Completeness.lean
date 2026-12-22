module

public import PaperLib.Algebra.VectorLattice.OrderCauchy
public import PaperLib.Analysis.BanachLattice.LocallySolid.Sublattice

/-!
# Order Density, Uniform Completeness, and Dedekind Completeness in Vector Lattices

Reusable Riesz-space completeness and subspace density theory built on
`PaperLib.Algebra.VectorLattice.Band`, `PaperLib.Algebra.VectorLattice.OrderCauchy`, and
`PaperLib.Analysis.BanachLattice.LocallySolid.Sublattice`, proved unconditionally under standard
Lean axioms:

1. **Order-dense sublattices and majorization**: `PaperLib.VectorLattice.IsSublattice`,
   `PaperLib.VectorLattice.Majorizes`, supremum preservation
   `PaperLib.VectorLattice.isLUB_of_isOrderDense_isSublattice`, and double-disjoint-complement
   inclusion.
2. **Relatively uniform convergence and completeness**:
   `PaperLib.VectorLattice.IsUniformlyConvergentWithin`,
   `PaperLib.VectorLattice.IsUniformlyCauchyWithin`,
   `PaperLib.VectorLattice.IsRelUniformlyComplete`, equivalence with strictly positive regulators,
   product closure, and witnesses (`ℝ`, `ℝ × ℝ`, `ι →₀ ℝ`).
3. **Dedekind completeness**: Archimedean consequence of
   `PaperLib.VectorLattice.IsDedekindComplete`, Aliprantis–Burkinshaw increasing-net criterion,
   increasing-net Riesz decomposition, additivity of suprema for increasing nets on a directed set,
   product closure, and non-vacuity/separation witnesses.

## Main definitions

- `PaperLib.VectorLattice.IsSublattice`: subset of a lattice closed under `⊔` and `⊓`.
- `PaperLib.VectorLattice.Majorizes`: subset of a preorder bounding every element from above.
- `PaperLib.VectorLattice.IsUniformlyConvergentWithin`: `u`-uniform convergence of a sequence
  (`0 ≤ u` and eventually `|x n - a| ≤ ε • u`).
- `PaperLib.VectorLattice.IsUniformlyCauchyWithin`: `u`-uniform Cauchy property of a sequence
  (`0 ≤ u` and eventually `|x m - x n| ≤ ε • u`).
- `PaperLib.VectorLattice.IsRelUniformlyComplete`: relative uniform completeness of a real vector
  lattice.

## Main results

- `PaperLib.VectorLattice.IsOrderIdeal.isSublattice`,
  `PaperLib.VectorLattice.isLUB_of_isOrderDense_isSublattice`,
  `PaperLib.VectorLattice.disjointComplement_disjointComplement_subset_of_isOrderDense`,
  `PaperLib.VectorLattice.majorizes_iff_nonneg`
- `PaperLib.VectorLattice.isRelUniformlyComplete_iff_pos`,
  `PaperLib.VectorLattice.IsRelUniformlyComplete.prod`,
  `PaperLib.VectorLattice.isRelUniformlyComplete_of_orderLinearEquiv`,
  `PaperLib.VectorLattice.isRelUniformlyComplete_real`,
  `PaperLib.VectorLattice.isRelUniformlyComplete_real_prod`,
  `PaperLib.VectorLattice.isRelUniformlyComplete_finsupp`
- `PaperLib.VectorLattice.IsDedekindComplete.prod`,
  `PaperLib.VectorLattice.IsDedekindComplete.isArchimedeanLatticeGroup`,
  `PaperLib.VectorLattice.isDedekindComplete_of_orderIso`,
  `PaperLib.VectorLattice.isDedekindComplete_of_isOrderIdeal_range`,
  `PaperLib.VectorLattice.exists_decomp_monotone_net`,
  `PaperLib.VectorLattice.isLUB_add_of_monotone_net`,
  `PaperLib.VectorLattice.isDedekindComplete_iff_monotone_net`,
  `PaperLib.VectorLattice.not_isDedekindComplete_realLexProd`

## References

- C. D. Aliprantis and O. Burkinshaw, *Locally Solid Riesz Spaces with Applications to
  Economics*, 2nd ed., Mathematical Surveys and Monographs, Vol. 105, American Mathematical
  Society, Providence, RI, 2003 (`doi:10.1090/surv/105`).
- C. D. Aliprantis and O. Burkinshaw, *Positive Operators*, Springer, Dordrecht, 2006
  (`doi:10.1007/978-1-4020-5008-4`).
- W. A. J. Luxemburg and A. C. Zaanen, *Riesz Spaces I*, North-Holland Mathematical Library,
  North-Holland, Amsterdam, 1971 (`ISBN 978-0-7204-2451-5`).
- H. H. Schaefer, *Banach Lattices and Positive Operators*, Grundlehren der mathematischen
  Wissenschaften, Vol. 215, Springer-Verlag, Berlin, 1974 (`doi:10.1007/978-3-642-65970-6`).
* Mohamed Habibi, Hamza Hafsi, *On the Transfer of Completeness and Projection Properties in
  Truncated Vector Lattices*, arXiv:2505.24484 (2025) (source licensed under CC BY 4.0).

## Tags

vector lattice, Riesz space, order-dense sublattice, majorizing subset,
relatively uniform completeness, Dedekind complete, monotone net
-/

public section

namespace PaperLib.VectorLattice

open _root_.VectorLattice

/-! ### Order-Dense Sublattices and Majorization -/

section OrderDenseAndMajorizes

section LatticeSubset
variable {M : Type*} [Lattice M]

/-- A subset `S : Set M` of a lattice is a *sublattice* if it is closed under `⊔` and `⊓`. -/
@[expose] def IsSublattice (S : Set M) : Prop :=
  ∀ ⦃x y : M⦄, x ∈ S → y ∈ S → x ⊔ y ∈ S ∧ x ⊓ y ∈ S

lemma isSublattice_def (S : Set M) :
    IsSublattice S = (∀ ⦃x y : M⦄, x ∈ S → y ∈ S → x ⊔ y ∈ S ∧ x ⊓ y ∈ S) := rfl

@[grind =]
lemma isSublattice_iff {S : Set M} :
    IsSublattice S ↔ ∀ ⦃x y : M⦄, x ∈ S → y ∈ S → x ⊔ y ∈ S ∧ x ⊓ y ∈ S := Iff.rfl

theorem IsSublattice.sup_mem {S : Set M} (hS : IsSublattice S) {x y : M}
    (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S := (hS hx hy).1

theorem IsSublattice.inf_mem {S : Set M} (hS : IsSublattice S) {x y : M}
    (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S := (hS hx hy).2

end LatticeSubset

section MajorizesDef
variable {M : Type*} [Preorder M]

/-- A subset `S : Set M` *majorizes* `M` if every element of `M` is bounded above by an element
of `S`. -/
@[expose] def Majorizes (S : Set M) : Prop := ∀ x : M, ∃ y ∈ S, x ≤ y

lemma majorizes_def (S : Set M) : Majorizes S = (∀ x : M, ∃ y ∈ S, x ≤ y) := rfl

@[grind =]
lemma majorizes_iff {S : Set M} : Majorizes S ↔ ∀ x : M, ∃ y ∈ S, x ≤ y := Iff.rfl

end MajorizesDef

section RieszSubspaceOrderDense
variable {M : Type*} [AddCommGroup M] [Lattice M] [IsOrderedAddMonoid M]

/-- An order ideal is automatically a sublattice. -/
theorem IsOrderIdeal.isSublattice [Module ℝ M] {I : Submodule ℝ M} (hI : IsOrderIdeal I) :
    IsSublattice (I : Set M) := fun _ _ hx hy ↦ ⟨hI.sup_mem hx hy, hI.inf_mem hx hy⟩

/-- Every order-dense Riesz subspace preserves existing subset suprema. -/
theorem isLUB_of_isOrderDense_isSublattice [Module ℝ M] {E : Submodule ℝ M}
    (hdense : IsOrderDense E) {A : Set M} {a : M}
    (haE : a ∈ E) (ha_ub : ∀ x ∈ A, x ≤ a)
    (ha_least : ∀ b ∈ E, (∀ x ∈ A, x ≤ b) → a ≤ b) : IsLUB A a := by
  refine ⟨ha_ub, fun y hy ↦ ?_⟩
  by_contra hnot
  have hpos : 0 < (a - y)⁺ := by
    refine lt_of_le_of_ne (posPart_nonneg _) fun h0 ↦ hnot ?_
    exact sub_nonpos.mp (posPart_eq_zero.mp h0.symm)
  obtain ⟨u, huE, hu0, hu_le⟩ := hdense hpos
  have hau : ∀ x ∈ A, x ≤ a - u := fun x hx ↦ by
    have h1 : a - y ≤ a - x := sub_le_sub_left (hy hx) a
    have h2 : (a - y)⁺ ≤ a - x := sup_le h1 (sub_nonneg.mpr (ha_ub x hx))
    exact le_sub_comm.mpr (hu_le.trans h2)
  have hle : a ≤ a - u := ha_least (a - u) (E.sub_mem haE huE) hau
  have hle0 : u ≤ 0 := by simpa using sub_le_sub_left hle a
  exact (not_le_of_gt hu0) hle0

/-- In an order-dense Riesz subspace `E`, the double disjoint complement taken in `E` is
contained in the double disjoint complement taken in `M`. -/
theorem disjointComplement_disjointComplement_subset_of_isOrderDense [Module ℝ M]
    {E : Submodule ℝ M} (hdense : IsOrderDense E) {S : Set M} {a : M}
    (haDD : ∀ y ∈ E, (∀ s ∈ S, Disjoint y s) → Disjoint a y) :
    a ∈ disjointComplement (disjointComplement S) := by
  intro m hm
  by_contra hnot
  have hpos : 0 < |a| ⊓ |m| :=
    lt_of_le_of_ne (le_inf (abs_nonneg a) (abs_nonneg m)) (fun h ↦ hnot h.symm)
  obtain ⟨u, huE, hu0, hu_le⟩ := hdense hpos
  have huSd : ∀ s ∈ S, Disjoint u s := fun s hs ↦ by
    refine disjoint_of_abs_le_left ?_ (hm s hs)
    rw [abs_of_nonneg hu0.le]
    exact hu_le.trans inf_le_right
  have hau : Disjoint a u := haDD u huE huSd
  have hu_le_a : |u| ≤ |a| := by
    rw [abs_of_nonneg hu0.le]
    exact hu_le.trans inf_le_left
  have hu0' : u = 0 := disjoint_self_iff.mp (disjoint_of_abs_le_left hu_le_a hau)
  exact hu0.ne' hu0'

end RieszSubspaceOrderDense

/-- A subset `S : Set M` majorizes an ordered group `M` if and only if it majorizes the
positive cone. -/
theorem majorizes_iff_nonneg {M : Type*} [AddCommGroup M] [Lattice M] {S : Set M} :
    Majorizes S ↔ ∀ x : M, 0 ≤ x → ∃ y ∈ S, x ≤ y := by
  refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  obtain ⟨y, hyS, hxy⟩ := h x⁺ (posPart_nonneg x)
  exact ⟨y, hyS, (le_posPart x).trans hxy⟩

end OrderDenseAndMajorizes

/-! ### Relatively Uniform Convergence and Completeness -/

section UniformCompleteness

section UniformDefs
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- A sequence `x : ℕ → E` converges `u`-uniformly to `a` (`0 ≤ u`) if for every `ε > 0`,
`|x n - a| ≤ ε • u` eventually. -/
@[expose] def IsUniformlyConvergentWithin (x : ℕ → E) (a u : E) : Prop :=
  0 ≤ u ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |x n - a| ≤ ε • u

lemma isUniformlyConvergentWithin_def (x : ℕ → E) (a u : E) :
    IsUniformlyConvergentWithin x a u =
      (0 ≤ u ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |x n - a| ≤ ε • u) := rfl

@[grind =]
lemma isUniformlyConvergentWithin_iff {x : ℕ → E} {a u : E} :
    IsUniformlyConvergentWithin x a u ↔
      0 ≤ u ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |x n - a| ≤ ε • u := Iff.rfl

/-- A sequence `x : ℕ → E` is `u`-uniformly Cauchy (`0 ≤ u`) if for every `ε > 0`,
`|x m - x n| ≤ ε • u` for all sufficiently large `m, n`. -/
@[expose] def IsUniformlyCauchyWithin (x : ℕ → E) (u : E) : Prop :=
  0 ≤ u ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |x m - x n| ≤ ε • u

lemma isUniformlyCauchyWithin_def (x : ℕ → E) (u : E) :
    IsUniformlyCauchyWithin x u =
      (0 ≤ u ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |x m - x n| ≤ ε • u) := rfl

@[grind =]
lemma isUniformlyCauchyWithin_iff {x : ℕ → E} {u : E} :
    IsUniformlyCauchyWithin x u ↔
      0 ≤ u ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |x m - x n| ≤ ε • u := Iff.rfl

variable (E) in
/-- A real vector lattice `E` is *relatively uniformly complete* if for every `u ∈ E⁺`, every
`u`-uniform Cauchy sequence has a `u`-uniform limit in `E`. -/
@[expose] def IsRelUniformlyComplete : Prop :=
  ∀ (x : ℕ → E) (u : E), IsUniformlyCauchyWithin x u → ∃ a : E, IsUniformlyConvergentWithin x a u

lemma isRelUniformlyComplete_def :
    IsRelUniformlyComplete E =
      (∀ (x : ℕ → E) (u : E), IsUniformlyCauchyWithin x u →
        ∃ a : E, IsUniformlyConvergentWithin x a u) := rfl

@[grind =]
lemma isRelUniformlyComplete_iff :
    IsRelUniformlyComplete E ↔
      ∀ (x : ℕ → E) (u : E), IsUniformlyCauchyWithin x u →
        ∃ a : E, IsUniformlyConvergentWithin x a u := Iff.rfl

end UniformDefs

section UniformLemmas
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- Relative uniform completeness is equivalent to restricting the regulator `u` to `0 < u`. -/
theorem isRelUniformlyComplete_iff_pos [IsOrderedAddMonoid E] :
    IsRelUniformlyComplete E ↔
      ∀ (x : ℕ → E) (u : E), 0 < u → IsUniformlyCauchyWithin x u →
        ∃ a : E, IsUniformlyConvergentWithin x a u := by
  refine ⟨fun h x u _ hC ↦ h x u hC, fun h x u hC ↦ ?_⟩
  rcases hC.1.eq_or_lt with rfl | hpos
  · obtain ⟨N, hN⟩ := hC.2 1 one_pos
    refine ⟨x N, le_rfl, fun ε _ ↦ ⟨N, fun n hn ↦ ?_⟩⟩
    have h0 : |x n - x N| ≤ 0 := by simpa using hN n hn N le_rfl
    have h0' : |x n - x N| = 0 := le_antisymm h0 (abs_nonneg _)
    simp [h0']
  · exact h x u hpos hC

/-- The product of two relatively uniformly complete real vector lattices is relatively uniformly
complete. -/
theorem IsRelUniformlyComplete.prod {F : Type*} [AddCommGroup F] [Lattice F] [Module ℝ F]
    (hE : IsRelUniformlyComplete E) (hF : IsRelUniformlyComplete F) :
    IsRelUniformlyComplete (E × F) := by
  intro x u ⟨hu0, hC⟩
  have hCE : IsUniformlyCauchyWithin (fun n ↦ (x n).1) u.1 :=
    ⟨hu0.1, fun ε hε ↦ (hC ε hε).imp fun N hN m hm n hn ↦ (hN m hm n hn).1⟩
  have hCF : IsUniformlyCauchyWithin (fun n ↦ (x n).2) u.2 :=
    ⟨hu0.2, fun ε hε ↦ (hC ε hε).imp fun N hN m hm n hn ↦ (hN m hm n hn).2⟩
  obtain ⟨a, ha0, ha⟩ := hE _ _ hCE
  obtain ⟨b, hb0, hb⟩ := hF _ _ hCF
  refine ⟨(a, b), ⟨ha0, hb0⟩, fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := ha ε hε
  obtain ⟨N₂, hN₂⟩ := hb ε hε
  refine ⟨max N₁ N₂, fun n hn ↦ ⟨?_, ?_⟩⟩
  · exact hN₁ n ((le_max_left _ _).trans hn)
  · exact hN₂ n ((le_max_right _ _).trans hn)

/-- Order-linear equivalence transfers `IsRelUniformlyComplete`. -/
theorem isRelUniformlyComplete_of_orderLinearEquiv {F : Type*} [AddCommGroup F] [Lattice F]
    [Module ℝ F] (e : E ≃ₗ[ℝ] F) (he : ∀ {x y : E}, x ≤ y ↔ e x ≤ e y)
    (hE : IsRelUniformlyComplete E) : IsRelUniformlyComplete F := by
  have he_abs : ∀ x : E, e |x| = |e x| := fun x ↦ by
    have hsup : ∀ a b : E, e (a ⊔ b) = e a ⊔ e b := fun a b ↦ by
      refine le_antisymm ?_ (sup_le (he.mp le_sup_left) (he.mp le_sup_right))
      have h1 : a ≤ e.symm (e a ⊔ e b) :=
        he.mpr (le_sup_left.trans_eq (e.apply_symm_apply _).symm)
      have h2 : b ≤ e.symm (e a ⊔ e b) :=
        he.mpr (le_sup_right.trans_eq (e.apply_symm_apply _).symm)
      have h3 := he.mp (sup_le h1 h2)
      rwa [e.apply_symm_apply] at h3
    change e (x ⊔ -x) = e x ⊔ -(e x)
    rw [hsup, map_neg]
  intro y v ⟨hv0, hCy⟩
  have hx_cauchy : IsUniformlyCauchyWithin (fun n ↦ e.symm (y n)) (e.symm v) := by
    refine ⟨?_, fun ε hε ↦ ?_⟩
    · rw [he, e.apply_symm_apply, map_zero]; exact hv0
    · obtain ⟨N, hN⟩ := hCy ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [he, he_abs, map_sub, e.apply_symm_apply, e.apply_symm_apply, map_smul,
        e.apply_symm_apply]
      exact hN m hm n hn
  obtain ⟨a, _, ha⟩ := hE _ _ hx_cauchy
  refine ⟨e a, hv0, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle := he.mp (hN n hn)
  rwa [he_abs, map_sub, e.apply_symm_apply, map_smul, e.apply_symm_apply] at hle

end UniformLemmas

end UniformCompleteness

/-! ### Dedekind Completeness and Increasing Nets -/

section DedekindCompleteness

section BasicDedekind
variable {E : Type*}

/-- The product of two Dedekind complete partially ordered types is Dedekind complete. -/
theorem IsDedekindComplete.prod {F : Type*} [PartialOrder E] [PartialOrder F]
    (hE : IsDedekindComplete E) (hF : IsDedekindComplete F) : IsDedekindComplete (E × F) :=
  @instIsDedekindCompleteProd E F _ _ hE hF

/-- Every Dedekind complete lattice-ordered abelian group is Archimedean. -/
theorem IsDedekindComplete.isArchimedeanLatticeGroup [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] (hD : IsDedekindComplete E) : IsArchimedeanLatticeGroup E := by
  rw [isArchimedeanLatticeGroup_iff]
  intro x y hx _ hb
  let S : Set E := {z : E | ∃ n : ℕ, z = n • x}
  obtain ⟨s, hs⟩ := hD.exists_isLUB (S := S) ⟨0, 0, by simp⟩ ⟨y, by rintro _ ⟨n, rfl⟩; exact hb n⟩
  have hsx : s ≤ s - x := by
    refine hs.2 ?_
    rintro _ ⟨n, rfl⟩
    exact le_sub_iff_add_le.mpr ((succ_nsmul x n).symm.trans_le (hs.1 ⟨n + 1, rfl⟩))
  have hx0 : x ≤ 0 := by simpa using sub_le_sub_left hsx s
  exact le_antisymm hx0 hx

/-- Order isomorphism transfers `IsDedekindComplete`. -/
theorem isDedekindComplete_of_orderIso {F : Type*} [PartialOrder E] [PartialOrder F] (e : E ≃o F)
    (hE : IsDedekindComplete E) : IsDedekindComplete F := by
  refine ⟨fun S hne ⟨u, hu⟩ ↦ ?_⟩
  obtain ⟨s, hs⟩ := hE.exists_isLUB (hne.image e.symm) ⟨e.symm u, by
    rintro _ ⟨y, hy, rfl⟩; exact e.symm.monotone (hu hy)⟩
  refine ⟨e s, ?_⟩
  have himg : e '' (e.symm '' S) = S := by
    ext y; simp
  rw [← himg]
  exact (e.isLUB_image').mpr hs

/-- An order-linear embedding whose image is an order ideal inherits Dedekind completeness. -/
theorem isDedekindComplete_of_isOrderIdeal_range {F : Type*} [AddCommGroup E] [Lattice E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    [Module ℝ F] (ι : E →ₗ[ℝ] F) (hι_le : ∀ {x y : E}, x ≤ y ↔ ι x ≤ ι y)
    (hι_sup : ∀ x y : E, ι (x ⊔ y) = ι x ⊔ ι y)
    (hIdeal : IsOrderIdeal (LinearMap.range ι)) (hF : IsDedekindComplete F) :
    IsDedekindComplete E := by
  have hι_abs : ∀ x : E, ι |x| = |ι x| := fun x ↦ by
    change ι (x ⊔ -x) = ι x ⊔ -(ι x)
    rw [hι_sup, map_neg]
  refine ⟨fun S ⟨s₀, hs₀⟩ ⟨u, hu⟩ ↦ ?_⟩
  obtain ⟨m, hm⟩ := hF.exists_isLUB (S := ι '' S) ⟨ι s₀, s₀, hs₀, rfl⟩
    ⟨ι u, by rintro _ ⟨y, hy, rfl⟩; exact hι_le.mp (hu hy)⟩
  have hle_abs : |m| ≤ ι (|s₀| ⊔ |u|) := by
    rw [hι_sup, hι_abs, hι_abs]
    refine sup_le ?_ ?_
    · exact (hm.2 (by rintro _ ⟨y, hy, rfl⟩; exact hι_le.mp (hu hy))).trans
        (le_sup_of_le_right (le_abs_self (ι u)))
    · exact (neg_le_neg (hm.1 ⟨s₀, hs₀, rfl⟩)).trans
        (le_sup_of_le_left (neg_le_abs (ι s₀)))
  have hm_mem : |m| ∈ LinearMap.range ι :=
    hIdeal.mem_of_nonneg_of_le (abs_nonneg m) hle_abs ⟨|s₀| ⊔ |u|, rfl⟩
  rw [hIdeal.abs_mem_iff] at hm_mem
  obtain ⟨a, rfl⟩ := hm_mem
  exact ⟨a, fun y hy ↦ hι_le.mpr (hm.1 ⟨y, hy, rfl⟩),
    fun w hw ↦ hι_le.mpr (hm.2 (by rintro _ ⟨y, hy, rfl⟩; exact hι_le.mp (hw hy)))⟩

end BasicDedekind

section MonotoneNets
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- **Increasing-net Riesz decomposition**: an increasing nonnegative net bounded by `u + v` splits
into two increasing nonnegative nets bounded by `|u|` and `|v|`. -/
theorem exists_decomp_monotone_net {Γ : Type*} [Preorder Γ] {x : Γ → E} {u v : E}
    (hx0 : ∀ α, 0 ≤ x α) (hxmono : Monotone x) (hxle : ∀ α, x α ≤ u + v) :
    ∃ (uNet vNet : Γ → E), (∀ α, x α = uNet α + vNet α) ∧
      (∀ α, 0 ≤ uNet α) ∧ Monotone uNet ∧ (∀ α, uNet α ≤ |u|) ∧
      (∀ α, 0 ≤ vNet α) ∧ Monotone vNet ∧ (∀ α, vNet α ≤ |v|) := by
  let uNet : Γ → E := fun α ↦ (x α ⊔ (-|u|)) ⊓ |u|
  let vNet : Γ → E := fun α ↦ x α - uNet α
  have hv_eq : ∀ γ, vNet γ = (0 ⊓ (x γ + |u|)) ⊔ (x γ - |u|) := fun γ ↦ by
    have hu_eq : uNet γ = x γ ⊓ |u| := by
      dsimp [uNet]
      rw [sup_eq_left.mpr ((neg_nonpos.mpr (abs_nonneg u)).trans (hx0 γ))]
    dsimp [vNet]
    rw [hu_eq, sub_inf, sub_self, inf_eq_left.mpr (add_nonneg (hx0 γ) (abs_nonneg u))]
  refine ⟨uNet, vNet, fun α ↦ by simp [vNet], fun α ↦ ?_, fun α β hαβ ↦ ?_, fun α ↦ ?_,
    fun α ↦ ?_, fun α β hαβ ↦ ?_, fun α ↦ ?_⟩
  · exact le_inf (le_sup_of_le_left (hx0 α)) (abs_nonneg u)
  · exact inf_le_inf_right |u| (sup_le_sup_right (hxmono hαβ) (-|u|))
  · exact inf_le_right
  · have hle : uNet α ≤ x α := inf_le_left.trans_eq (sup_eq_left.mpr
      ((neg_nonpos.mpr (abs_nonneg u)).trans (hx0 α)))
    exact sub_nonneg.mpr hle
  · rw [hv_eq α, hv_eq β]
    exact sup_le_sup (inf_le_inf_left 0 (add_le_add (hxmono hαβ) le_rfl))
      (sub_le_sub_right (hxmono hαβ) |u|)
  · rw [hv_eq α]
    refine sup_le (inf_le_left.trans (abs_nonneg v)) ?_
    have hle : x α ≤ |u| + |v| := (hxle α).trans (add_le_add (le_abs_self u) (le_abs_self v))
    exact sub_le_iff_le_add'.mpr hle

/-- The supremum of the sum of two increasing nets on the same directed index set equals the sum
of their suprema. -/
theorem isLUB_add_of_monotone_net {Γ : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    {x y : Γ → E} {a b : E} (hx : Monotone x) (hy : Monotone y)
    (hxa : IsLUB (Set.range x) a) (hyb : IsLUB (Set.range y) b) :
    IsLUB (Set.range (fun α ↦ x α + y α)) (a + b) := by
  refine ⟨by rintro _ ⟨α, rfl⟩; exact add_le_add (hxa.1 ⟨α, rfl⟩) (hyb.1 ⟨α, rfl⟩),
    fun u hu ↦ ?_⟩
  have hxa' : ∀ α : Γ, a ≤ u - y α := fun α ↦ hxa.2 (by
    rintro _ ⟨β, rfl⟩
    obtain ⟨γ, hβγ, hαγ⟩ := exists_ge_ge β α
    exact le_sub_iff_add_le.mpr ((add_le_add (hx hβγ) (hy hαγ)).trans (hu ⟨γ, rfl⟩)))
  have hyb' : b ≤ u - a := hyb.2 (by
    rintro _ ⟨α, rfl⟩
    exact le_sub_iff_add_le'.mpr (le_sub_iff_add_le.mp (hxa' α)))
  exact add_le_of_le_sub_left hyb'

end MonotoneNets

/-- **Dedekind completeness via increasing bounded nets** (Aliprantis–Burkinshaw): `E` is Dedekind
complete if and only if every increasing nonnegative net bounded above in `E` admits a supremum in
`E`. -/
theorem isDedekindComplete_iff_monotone_net.{u} {E : Type u} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] :
    IsDedekindComplete E ↔
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → E) (v : E),
        (∀ α, 0 ≤ x α) → Monotone x → (∀ α, x α ≤ v) → ∃ a : E, IsLUB (Set.range x) a := by
  classical
  refine ⟨fun hD Γ _ _ _ x v _ _ hxv ↦ hD.exists_isLUB (Set.range_nonempty x)
    ⟨v, by rintro _ ⟨α, rfl⟩; exact hxv α⟩, fun hNet ↦ ⟨fun S hSne ⟨v, hv⟩ ↦ ?_⟩⟩
  obtain ⟨s₀, hs₀⟩ := hSne
  let T : Set E := {y : E | ∃ F : Finset S, F.Nonempty ∧
    ∃ hF : F.Nonempty, y = F.sup' hF (fun z ↦ (z : E) - s₀) ⊔ 0}
  have h0T : (0 : E) ∈ T := ⟨{⟨s₀, hs₀⟩}, Finset.singleton_nonempty _, Finset.singleton_nonempty _,
    by simp⟩
  let _ : Preorder (↥T) := inferInstance
  have hneT : Nonempty (↥T) := ⟨⟨0, h0T⟩⟩
  have hdirT : IsDirectedOrder (↥T) := ⟨fun ⟨y₁, F₁, hF₁, _, hy₁⟩ ⟨y₂, F₂, hF₂, _, hy₂⟩ ↦ by
    let y₃ : E := (F₁ ∪ F₂).sup' hF₁.inl (fun z ↦ (z : E) - s₀) ⊔ 0
    have hy₃T : y₃ ∈ T := ⟨F₁ ∪ F₂, hF₁.inl, hF₁.inl, rfl⟩
    refine ⟨⟨y₃, hy₃T⟩, ?_, ?_⟩
    · change y₁ ≤ y₃
      rw [hy₁]
      refine sup_le (le_sup_of_le_left ?_) le_sup_right
      exact Finset.sup'_le hF₁ _ fun z hz ↦ Finset.le_sup' (fun z : S ↦ (z : E) - s₀)
        (Finset.mem_union_left F₂ hz)
    · change y₂ ≤ y₃
      rw [hy₂]
      refine sup_le (le_sup_of_le_left ?_) le_sup_right
      exact Finset.sup'_le hF₂ _ fun z hz ↦ Finset.le_sup' (fun z : S ↦ (z : E) - s₀)
        (Finset.mem_union_right F₁ hz)⟩
  let x : ↥T → E := Subtype.val
  have hx0 : ∀ α : ↥T, 0 ≤ x α := fun ⟨_, _, _, _, hy⟩ ↦ hy ▸ le_sup_right
  have hx_le : ∀ α : ↥T, x α ≤ (v - s₀)⁺ := fun ⟨_, F, hF, _, hy⟩ ↦ by
    dsimp [x]
    rw [hy]
    exact sup_le_sup_right (Finset.sup'_le hF _ fun z _ ↦ sub_le_sub_right (hv z.property) s₀) 0
  obtain ⟨a, ha⟩ := hNet x (v - s₀)⁺ hx0 (fun _ _ h ↦ h) hx_le
  refine ⟨a + s₀, ?_, ?_⟩
  · intro s hs
    have hs_mem : (s - s₀) ⊔ 0 ∈ T :=
      ⟨{⟨s, hs⟩}, Finset.singleton_nonempty _, Finset.singleton_nonempty _, by simp⟩
    have hle : s - s₀ ≤ a := le_sup_left.trans (ha.1 ⟨⟨(s - s₀) ⊔ 0, hs_mem⟩, rfl⟩)
    exact sub_le_iff_le_add.mp hle
  · intro w hw
    refine add_le_of_le_sub_right (ha.2 ?_)
    rintro _ ⟨⟨_, F, hF, _, rfl⟩, rfl⟩
    exact sup_le (Finset.sup'_le hF _ fun z _ ↦ sub_le_sub_right (hw z.property) s₀)
      (sub_nonneg.mpr (hw hs₀))

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: `ℝ` is relatively uniformly complete. -/
theorem isRelUniformlyComplete_real : IsRelUniformlyComplete ℝ := by
  intro x u ⟨hu0, hC⟩
  have hCauchy : CauchySeq x := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    rcases hu0.eq_or_lt with rfl | hu_pos
    · obtain ⟨N, hN⟩ := hC 1 one_pos
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hm0 : |x m - x n| ≤ 0 := by simpa using hN m hm n hn
      simpa [Real.dist_eq] using hm0.trans_lt hε
    · obtain ⟨N, hN⟩ := hC (ε / (2 * u)) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hle : |x m - x n| ≤ (ε / (2 * u)) * u := hN m hm n hn
      have hval : (ε / (2 * u)) * u = ε / 2 := by field_simp
      rw [Real.dist_eq]
      exact hle.trans_lt (hval ▸ half_lt_self hε)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨a, hu0, fun ε hε ↦ ?_⟩
  rcases hu0.eq_or_lt with rfl | hu_pos
  · obtain ⟨N, hN⟩ := hC 1 one_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hconst : ∀ m ≥ N, x m = x N := fun m hm ↦ by
      have h0 : |x m - x N| ≤ 0 := by simpa using hN m hm N le_rfl
      have h0' : |x m - x N| = 0 := le_antisymm h0 (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp h0')
    have ha_eq : a = x N := tendsto_nhds_unique ha
      (tendsto_atTop_of_eventually_const (i₀ := N) hconst)
    rw [hconst n hn, ha_eq, sub_self, abs_zero, smul_zero]
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha (ε * u) (mul_pos hε hu_pos)
    exact ⟨N, fun n hn ↦ le_of_lt (by simpa [Real.dist_eq] using hN n hn)⟩

/-- Positive witness: `ℝ × ℝ` is relatively uniformly complete. -/
theorem isRelUniformlyComplete_real_prod : IsRelUniformlyComplete (ℝ × ℝ) :=
  isRelUniformlyComplete_real.prod isRelUniformlyComplete_real

/-- Positive witness: `ι →₀ ℝ` (including `c₀₀ = ℕ →₀ ℝ`) is relatively uniformly complete. -/
theorem isRelUniformlyComplete_finsupp {ι : Type*} : IsRelUniformlyComplete (ι →₀ ℝ) := by
  classical
  intro x u ⟨hu0, hC⟩
  have hcoord : ∀ k : ι, ∃ c : ℝ,
      IsUniformlyConvergentWithin (fun n ↦ x n k) c (u k) := fun k ↦
    isRelUniformlyComplete_real (fun n ↦ x n k) (u k)
      ⟨hu0 k, fun ε hε ↦ (hC ε hε).imp fun N hN m hm n hn ↦ hN m hm n hn k⟩
  choose c hc using hcoord
  obtain ⟨M₀, hM₀⟩ := hC 1 one_pos
  have hsupp : ∀ k : ι, c k ≠ 0 → k ∈ u.support ∪ (x M₀).support := fun k hck ↦ by
    by_contra hk
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
      not_or, not_not, not_not] at hk
    obtain ⟨huk, hxM⟩ := hk
    obtain ⟨N, hN⟩ := (hc k).2 1 one_pos
    let n : ℕ := max M₀ N
    have h1 : |x n k - x M₀ k| ≤ 0 := by
      have h1' := hM₀ n (le_max_left _ _) M₀ le_rfl k
      change |x n k - x M₀ k| ≤ (1 : ℝ) * u k at h1'
      rwa [huk, mul_zero] at h1'
    have h2 : |x n k - c k| ≤ 0 := by
      have h2' := hN n (le_max_right _ _)
      rwa [huk, smul_zero] at h2'
    have hxnk : x n k = 0 := by
      have h0 : x n k - x M₀ k = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
      linarith
    have hck' : x n k - c k = 0 := abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))
    exact hck (by linarith)
  let a : ι →₀ ℝ := Finsupp.onFinset (u.support ∪ (x M₀).support) c hsupp
  refine ⟨a, hu0, fun ε hε ↦ ?_⟩
  have hfin : ∀ k ∈ (u.support ∪ (x M₀).support), ∃ Nk : ℕ, ∀ n ≥ Nk, |x n k - c k| ≤ ε * u k :=
    fun k _ ↦ (hc k).2 ε hε
  choose Nk hNk using hfin
  let S : Finset ι := u.support ∪ (x M₀).support
  let N : ℕ := max M₀ (S.sup fun k ↦ if hk : k ∈ S then Nk k hk else 0)
  refine ⟨N, fun n hn k ↦ ?_⟩
  change |x n k - a k| ≤ ε * u k
  rw [Finsupp.onFinset_apply]
  by_cases hk : k ∈ S
  · have hNk_le : Nk k hk ≤ N := le_trans (by
      have hle := Finset.le_sup (f := fun j ↦ if hj : j ∈ S then Nk j hj else 0) hk
      simpa [hk] using hle) (le_max_right _ _)
    exact hNk k hk n (hNk_le.trans hn)
  · have hck0 : c k = 0 := by
      by_contra hne
      exact hk (hsupp k hne)
    have hk' : k ∉ u.support ∪ (x M₀).support := hk
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
      not_or, not_not, not_not] at hk'
    have h1 : |x n k - x M₀ k| ≤ 0 := by
      have h1' := hM₀ n ((le_max_left _ _).trans hn) M₀ le_rfl k
      change |x n k - x M₀ k| ≤ (1 : ℝ) * u k at h1'
      rwa [hk'.1, mul_zero] at h1'
    have hxnk : x n k = 0 := by
      have h0 : x n k - x M₀ k = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
      linarith [hk'.2]
    rw [hck0, hxnk, hk'.1, sub_zero, abs_zero, mul_zero]

/-- Negative witness: `ℝ ×ₗ ℝ` is not Dedekind complete. -/
theorem not_isDedekindComplete_realLexProd : ¬ IsDedekindComplete (ℝ ×ₗ ℝ) := by
  intro hD
  let S : Set (ℝ ×ₗ ℝ) := {p : ℝ ×ₗ ℝ | (ofLex p).1 = 0}
  obtain ⟨s, hs⟩ := hD.exists_isLUB (S := S) ⟨toLex (0, 0), rfl⟩ ⟨toLex (1, 0), fun p hp ↦
    Prod.Lex.le_iff.mpr (Or.inl (by change (ofLex p).1 < 1; rw [hp]; norm_num))⟩
  rcases lt_or_ge (0 : ℝ) (ofLex s).1 with _ | hsle
  · have hst : s ≤ toLex ((ofLex s).1 / 2, (0 : ℝ)) := hs.2 fun p hp ↦
      Prod.Lex.le_iff.mpr (Or.inl (by change (ofLex p).1 < (ofLex s).1 / 2; rw [hp]; linarith))
    rcases Prod.Lex.le_iff.mp hst with hlt | ⟨heq, _⟩
    · dsimp at hlt; linarith
    · dsimp at heq; linarith
  · have hs0 : (ofLex s).1 = 0 := le_antisymm hsle <| by
      have h0 : toLex ((0 : ℝ), (0 : ℝ)) ≤ s := hs.1 rfl
      rcases Prod.Lex.le_iff.mp h0 with hlt | ⟨heq, _⟩
      · exact hlt.le
      · change (0 : ℝ) = (ofLex s).1 at heq
        exact heq.le
    have hle := hs.1 (show toLex (0, (ofLex s).2 + 1) ∈ S from rfl)
    rcases Prod.Lex.le_iff.mp hle with hlt | ⟨_, h2⟩
    · exact lt_irrefl _ (hs0 ▸ hlt)
    · dsimp at h2; linarith

end Witnesses

end DedekindCompleteness

end PaperLib.VectorLattice

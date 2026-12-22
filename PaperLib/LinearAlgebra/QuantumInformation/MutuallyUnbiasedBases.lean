module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs

/-!
# Mutually Unbiased Bases in Finite-Dimensional Hilbert Spaces

## Mathematical scope

All declarations are proved under standard Lean axioms:
1. Set-based orthonormal bases (`IsOrthonormalBasisSet`) on a complex inner product space $H$,
   characterizations in terms of unit norms, pairwise orthogonality, linear independence,
   finiteness, cardinality equal to $\dim_{\mathbb{C}} H$, Mathlib `OrthonormalBasis` equivalence,
   isometric invariance under `LinearIsometryEquiv`, and the standard `EuclideanSpace ℂ α` basis.
2. Mutually unbiased orthonormal bases (`AreMutuallyUnbiased`) on finite-dimensional complex
   Hilbert spaces of positive dimension ($\dim_{\mathbb{C}} H > 0$), with symmetry, disjointness
   and distinctness for $\dim_{\mathbb{C}} H \ge 2$, isometric invariance, subsingleton
   non-inhabitation, and the squared overlap characterization
   $|\langle u, v \rangle_{\mathbb{C}}|^2 = (\dim_{\mathbb{C}} H)^{-1}$.
3. Complete MUB sets (`IsCompleteMUBSet`) of cardinality $\dim_{\mathbb{C}} H + 1$ in positive
   dimension, with finiteness, nonemptiness, isometric invariance, subsingleton non-inhabitation,
   and a constructor from $\dim_{\mathbb{C}} H + 1$ pairwise mutually unbiased bases indexed by a
   finite type when $\dim_{\mathbb{C}} H \ge 2$.
4. Explicit positive and negative separation witnesses on `EuclideanSpace ℂ (Fin 2)`: the three
   canonical qubit MUBs (`stdBasisFinTwo`, `hadamardBasisFinTwo`, `yBasisFinTwo`), completeness
   `isCompleteMUBSet_qubit_three`, existence `exists_isCompleteMUBSet_fin_two`, self-unbiasedness
   failure `not_areMutuallyUnbiased_self_fin_two`, and singleton incompleteness
   `not_isCompleteMUBSet_singleton_fin_two`.

## Main declarations

- `QuantumInformation.IsOrthonormalBasisSet`, `QuantumInformation.isOrthonormalBasisSet_def`,
  `QuantumInformation.isOrthonormalBasisSet_iff`: set-based orthonormal basis predicate and its
  API (`orthonormal`, `span_eq_top`, `norm_eq_one`, `inner_eq_zero_of_ne`, `linearIndependent`,
  `finite`, `ncard_eq_finrank`, `map_linearIsometryEquiv`,
  `isOrthonormalBasisSet_range_orthonormalBasis`,
  `isOrthonormalBasisSet_of_orthonormal_of_card_eq_finrank`,
  `isOrthonormalBasisSet_iff_exists_orthonormalBasis`,
  `isOrthonormalBasisSet_euclideanSpace_single`).
- `QuantumInformation.AreMutuallyUnbiased`, `QuantumInformation.areMutuallyUnbiased_def`,
  `QuantumInformation.areMutuallyUnbiased_iff`: mutual unbiasedness predicate and its API
  (`finrank_pos`, `finiteDimensional`, `symm`, `disjoint_of_two_le_finrank`,
  `ne_of_two_le_finrank`, `map_linearIsometryEquiv`, `areMutuallyUnbiased_iff_norm_sq`,
  `not_areMutuallyUnbiased_of_subsingleton`).
- `QuantumInformation.IsCompleteMUBSet`, `QuantumInformation.isCompleteMUBSet_def`,
  `QuantumInformation.isCompleteMUBSet_iff`: complete MUB set predicate and its API (`finrank_pos`,
  `finiteDimensional`, `finite`, `nonempty`, `map_linearIsometryEquiv`,
  `not_isCompleteMUBSet_of_subsingleton`, `injective_of_pairwise_areMutuallyUnbiased`,
  `isCompleteMUBSet_range_of_pairwise`).
- `QuantumInformation.stdBasisFinTwo`, `QuantumInformation.hadamardBasisFinTwo`,
  `QuantumInformation.yBasisFinTwo`, `QuantumInformation.isCompleteMUBSet_qubit_three`,
  `QuantumInformation.exists_isCompleteMUBSet_fin_two`,
  `QuantumInformation.not_areMutuallyUnbiased_self_fin_two`,
  `QuantumInformation.not_isCompleteMUBSet_singleton_fin_two`: canonical three-basis qubit MUB
  witnesses and negative separation witnesses on `EuclideanSpace ℂ (Fin 2)`.

## References

* William M. Kantor, *MUBs from bent functions*, arXiv:2605.17594 (2026) (source licensed under
  CC BY 4.0).
-/

public section

section OrthonormalBasisSets

open scoped InnerProductSpace

namespace QuantumInformation

section GeneralSpace

/-- A subset $M \subseteq H$ of a complex inner product space $H$ is an orthonormal basis set if
its elements form an orthonormal family and span all of $H$. -/
def IsOrthonormalBasisSet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : Set H) : Prop :=
  Orthonormal ℂ ((↑) : M → H) ∧ Submodule.span ℂ M = ⊤

/-- Definitional equality for `IsOrthonormalBasisSet`. -/
lemma isOrthonormalBasisSet_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : Set H) :
    IsOrthonormalBasisSet H M = (Orthonormal ℂ ((↑) : M → H) ∧ Submodule.span ℂ M = ⊤) := by
  rfl

/-- Unfolding characterization of `IsOrthonormalBasisSet`. -/
@[simp, grind =]
lemma isOrthonormalBasisSet_iff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : Set H) :
    IsOrthonormalBasisSet H M ↔ Orthonormal ℂ ((↑) : M → H) ∧ Submodule.span ℂ M = ⊤ :=
  Iff.rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every orthonormal basis set $M \subseteq H$ is an orthonormal family. -/
lemma IsOrthonormalBasisSet.orthonormal {M : Set H} (hM : IsOrthonormalBasisSet H M) :
    Orthonormal ℂ ((↑) : M → H) :=
  hM.1

/-- The $\mathbb{C}$-linear span of an orthonormal basis set $M \subseteq H$ is $\top$. -/
lemma IsOrthonormalBasisSet.span_eq_top {M : Set H} (hM : IsOrthonormalBasisSet H M) :
    Submodule.span ℂ M = ⊤ :=
  hM.2

/-- Every vector in an orthonormal basis set $M \subseteq H$ has unit norm. -/
lemma IsOrthonormalBasisSet.norm_eq_one {M : Set H} (hM : IsOrthonormalBasisSet H M)
    {u : H} (hu : u ∈ M) : ‖u‖ = 1 :=
  hM.orthonormal.norm_eq_one ⟨u, hu⟩

/-- Distinct vectors in an orthonormal basis set $M \subseteq H$ are orthogonal. -/
lemma IsOrthonormalBasisSet.inner_eq_zero_of_ne {M : Set H} (hM : IsOrthonormalBasisSet H M)
    {u v : H} (hu : u ∈ M) (hv : v ∈ M) (huv : u ≠ v) : ⟪u, v⟫_ℂ = 0 :=
  hM.orthonormal.inner_eq_zero (i := ⟨u, hu⟩) (j := ⟨v, hv⟩)
    (fun h ↦ huv (congrArg Subtype.val h))

/-- Every orthonormal basis set $M \subseteq H$ is $\mathbb{C}$-linearly independent. -/
lemma IsOrthonormalBasisSet.linearIndependent {M : Set H} (hM : IsOrthonormalBasisSet H M) :
    LinearIndependent ℂ ((↑) : M → H) :=
  hM.orthonormal.linearIndependent

/-- The range of any finite-index `OrthonormalBasis ι ℂ H` is an orthonormal basis set. -/
lemma isOrthonormalBasisSet_range_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) :
    IsOrthonormalBasisSet H (Set.range b) := by
  refine ⟨b.orthonormal.toSubtypeRange, ?_⟩
  rw [← b.coe_toBasis]
  exact b.toBasis.span_eq

/-- A `LinearIsometryEquiv` preserves and reflects orthonormal basis sets under set image. -/
lemma IsOrthonormalBasisSet.map_linearIsometryEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] (e : H ≃ₗᵢ[ℂ] H') (M : Set H) :
    IsOrthonormalBasisSet H' (e '' M) ↔ IsOrthonormalBasisSet H M := by
  classical
  simp only [isOrthonormalBasisSet_iff, orthonormal_subtype_iff_ite]
  refine and_congr ?_ ?_
  · constructor
    · intro h u hu v hv
      have h' := h (e u) (Set.mem_image_of_mem e hu) (e v) (Set.mem_image_of_mem e hv)
      simpa only [LinearIsometryEquiv.inner_map_map, e.injective.eq_iff] using h'
    · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      simpa only [LinearIsometryEquiv.inner_map_map, e.injective.eq_iff] using h u hu v hv
  · have hspan : Submodule.span ℂ (e '' M) = (Submodule.span ℂ M).map e.toLinearMap := by
      rw [← Submodule.span_image]
      rfl
    rw [hspan]
    refine ⟨fun h ↦ eq_top_iff.mpr fun x _ ↦ ?_, fun h ↦ ?_⟩
    · have hx : e x ∈ (Submodule.span ℂ M).map e.toLinearMap := h ▸ trivial
      rcases hx with ⟨y, hy, hyx⟩
      exact e.injective hyx ▸ hy
    · rw [h, Submodule.map_top, LinearMap.range_eq_top]
      exact e.surjective

end GeneralSpace

section FiniteDimSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- In a finite-dimensional complex inner product space $H$, every orthonormal basis set
$M \subseteq H$ is finite. -/
lemma IsOrthonormalBasisSet.finite {M : Set H} (hM : IsOrthonormalBasisSet H M) : M.Finite :=
  hM.linearIndependent.setFinite

/-- In a finite-dimensional complex inner product space $H$, every orthonormal basis set
$M \subseteq H$ has cardinality equal to $\dim_{\mathbb{C}} H$. -/
lemma IsOrthonormalBasisSet.ncard_eq_finrank {M : Set H} (hM : IsOrthonormalBasisSet H M) :
    M.ncard = Module.finrank ℂ H := by
  have hfin : M.Finite := hM.finite
  have : Fintype M := hfin.fintype
  let b : Module.Basis M ℂ H :=
    Module.Basis.mk hM.linearIndependent (by simpa only [Subtype.range_coe] using hM.span_eq_top.ge)
  rw [← Set.fintypeCard_eq_ncard, ← Module.finrank_eq_card_basis b]

/-- Any orthonormal family `f : ι → H` indexed by a finite type `ι` of cardinality
$\dim_{\mathbb{C}} H$ spans $H$ and has an orthonormal basis set as its range. -/
lemma isOrthonormalBasisSet_of_orthonormal_of_card_eq_finrank {ι : Type*} [Fintype ι]
    {f : ι → H} (hf : Orthonormal ℂ f) (hcard : Fintype.card ι = Module.finrank ℂ H) :
    IsOrthonormalBasisSet H (Set.range f) :=
  ⟨hf.toSubtypeRange, hf.linearIndependent.span_eq_top_of_card_eq_finrank' hcard⟩

/-- A subset $M \subseteq H$ of a finite-dimensional complex inner product space $H$ is an
orthonormal basis set if and only if $M$ is the range of some `OrthonormalBasis` indexed by
`Fin (Module.finrank ℂ H)`. -/
theorem isOrthonormalBasisSet_iff_exists_orthonormalBasis (M : Set H) :
    IsOrthonormalBasisSet H M ↔
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H, Set.range b = M := by
  constructor
  · intro hM
    have hfin : M.Finite := hM.finite
    have : Fintype M := hfin.fintype
    have hcard : Fintype.card M = Module.finrank ℂ H := by
      rw [Set.fintypeCard_eq_ncard, hM.ncard_eq_finrank]
    let b₀ : OrthonormalBasis M ℂ H :=
      OrthonormalBasis.mk hM.orthonormal (by simpa only [Subtype.range_coe] using hM.span_eq_top.ge)
    let e : M ≃ Fin (Module.finrank ℂ H) := Fintype.equivFinOfCardEq hcard
    refine ⟨b₀.reindex e, ?_⟩
    rw [OrthonormalBasis.coe_reindex, Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
    simp [b₀]
  · rintro ⟨b, rfl⟩
    exact isOrthonormalBasisSet_range_orthonormalBasis b

/-- The standard basis $\{ e_a : a \in \alpha \}$ of `EuclideanSpace ℂ α` is an orthonormal
basis set for any finite decidable index type $\alpha$. -/
lemma isOrthonormalBasisSet_euclideanSpace_single (α : Type*) [Fintype α] [DecidableEq α] :
    IsOrthonormalBasisSet (EuclideanSpace ℂ α)
      (Set.range fun a : α ↦ EuclideanSpace.single a (1 : ℂ)) := by
  have hfn :
      (fun a : α ↦ EuclideanSpace.single a (1 : ℂ)) = EuclideanSpace.basisFun α ℂ :=
    funext fun a ↦ (EuclideanSpace.basisFun_apply α ℂ a).symm
  rw [hfn]
  exact isOrthonormalBasisSet_range_orthonormalBasis (EuclideanSpace.basisFun α ℂ)

end FiniteDimSpace

end QuantumInformation

end OrthonormalBasisSets

section MutuallyUnbiasedBases

open scoped InnerProductSpace

namespace QuantumInformation

section MUBDefinitions

/-- Two subsets $M_1, M_2 \subseteq H$ of a complex inner product space $H$ are mutually unbiased
bases if $\dim_{\mathbb{C}} H > 0$ (which implies $H$ is finite-dimensional of positive dimension),
both are orthonormal basis sets, and
$\|\langle u, v \rangle_{\mathbb{C}}\| = (\sqrt{\dim_{\mathbb{C}} H})^{-1}$ for all $u \in M_1$
and $v \in M_2$. -/
def AreMutuallyUnbiased (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M₁ M₂ : Set H) : Prop :=
  0 < Module.finrank ℂ H ∧ IsOrthonormalBasisSet H M₁ ∧ IsOrthonormalBasisSet H M₂ ∧
    ∀ u ∈ M₁, ∀ v ∈ M₂, ‖⟪u, v⟫_ℂ‖ = (Real.sqrt (Module.finrank ℂ H))⁻¹

/-- Definitional equality for `AreMutuallyUnbiased`. -/
lemma areMutuallyUnbiased_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M₁ M₂ : Set H) :
    AreMutuallyUnbiased H M₁ M₂ =
      (0 < Module.finrank ℂ H ∧ IsOrthonormalBasisSet H M₁ ∧ IsOrthonormalBasisSet H M₂ ∧
        ∀ u ∈ M₁, ∀ v ∈ M₂, ‖⟪u, v⟫_ℂ‖ = (Real.sqrt (Module.finrank ℂ H))⁻¹) := by
  rfl

/-- Unfolding characterization of `AreMutuallyUnbiased`. -/
@[simp, grind =]
lemma areMutuallyUnbiased_iff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M₁ M₂ : Set H) :
    AreMutuallyUnbiased H M₁ M₂ ↔
      0 < Module.finrank ℂ H ∧ IsOrthonormalBasisSet H M₁ ∧ IsOrthonormalBasisSet H M₂ ∧
        ∀ u ∈ M₁, ∀ v ∈ M₂, ‖⟪u, v⟫_ℂ‖ = (Real.sqrt (Module.finrank ℂ H))⁻¹ := by
  rfl

section GeneralMUB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Any pair of mutually unbiased bases lives in a space of positive complex dimension. -/
lemma AreMutuallyUnbiased.finrank_pos {M₁ M₂ : Set H}
    (h : AreMutuallyUnbiased H M₁ M₂) : 0 < Module.finrank ℂ H :=
  h.1

/-- Any space admitting a pair of mutually unbiased bases is finite-dimensional over $\mathbb{C}$.
-/
lemma AreMutuallyUnbiased.finiteDimensional {M₁ M₂ : Set H}
    (h : AreMutuallyUnbiased H M₁ M₂) : FiniteDimensional ℂ H :=
  Module.finite_of_finrank_pos h.finrank_pos

/-- The first basis of a mutually unbiased pair is an orthonormal basis set. -/
lemma AreMutuallyUnbiased.isOrthonormalBasisSet_left {M₁ M₂ : Set H}
    (h : AreMutuallyUnbiased H M₁ M₂) : IsOrthonormalBasisSet H M₁ :=
  h.2.1

/-- The second basis of a mutually unbiased pair is an orthonormal basis set. -/
lemma AreMutuallyUnbiased.isOrthonormalBasisSet_right {M₁ M₂ : Set H}
    (h : AreMutuallyUnbiased H M₁ M₂) : IsOrthonormalBasisSet H M₂ :=
  h.2.2.1

/-- Overlap magnitude between vectors from two mutually unbiased bases. -/
lemma AreMutuallyUnbiased.norm_inner_eq {M₁ M₂ : Set H} (h : AreMutuallyUnbiased H M₁ M₂)
    {u v : H} (hu : u ∈ M₁) (hv : v ∈ M₂) :
    ‖⟪u, v⟫_ℂ‖ = (Real.sqrt (Module.finrank ℂ H))⁻¹ :=
  h.2.2.2 u hu v hv

/-- Mutual unbiasedness is a symmetric relation on subsets of $H$. -/
lemma AreMutuallyUnbiased.symm {M₁ M₂ : Set H} (h : AreMutuallyUnbiased H M₁ M₂) :
    AreMutuallyUnbiased H M₂ M₁ := by
  refine ⟨h.1, h.2.2.1, h.2.1, fun v hv u hu ↦ ?_⟩
  rw [← inner_conj_symm, Complex.norm_conj]
  exact h.2.2.2 u hu v hv

/-- In a zero-dimensional space (`Subsingleton H`), no two subsets are mutually unbiased. -/
lemma not_areMutuallyUnbiased_of_subsingleton [Subsingleton H] (M₁ M₂ : Set H) :
    ¬ AreMutuallyUnbiased H M₁ M₂ := by
  intro h
  have hpos := h.finrank_pos
  rw [Module.finrank_zero_of_subsingleton] at hpos
  exact lt_irrefl 0 hpos

/-- In dimension $\dim_{\mathbb{C}} H \ge 2$, two mutually unbiased bases are disjoint. -/
theorem AreMutuallyUnbiased.disjoint_of_two_le_finrank {M₁ M₂ : Set H}
    (h : AreMutuallyUnbiased H M₁ M₂) (hd : 2 ≤ Module.finrank ℂ H) :
    Disjoint M₁ M₂ := by
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  have hnorm : ‖u‖ = 1 := h.isOrthonormalBasisSet_left.norm_eq_one hu₁
  have hself : ‖⟪u, u⟫_ℂ‖ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    simp
  have hmub : ‖⟪u, u⟫_ℂ‖ = (Real.sqrt (Module.finrank ℂ H))⁻¹ := h.norm_inner_eq hu₁ hu₂
  have hsqrt : Real.sqrt (Module.finrank ℂ H) = 1 := by
    have hinv : (Real.sqrt (Module.finrank ℂ H))⁻¹ = 1 := hmub.symm.trans hself
    simpa using inv_eq_one.mp hinv
  have hdim_real : (Module.finrank ℂ H : ℝ) = 1 := by
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt
    simpa [Real.sq_sqrt (Nat.cast_nonneg _)] using hsq
  have hdim_nat : Module.finrank ℂ H = 1 := by exact_mod_cast hdim_real
  omega

/-- In dimension $\dim_{\mathbb{C}} H \ge 2$, two mutually unbiased bases are distinct. -/
theorem AreMutuallyUnbiased.ne_of_two_le_finrank {M₁ M₂ : Set H}
    (h : AreMutuallyUnbiased H M₁ M₂) (hd : 2 ≤ Module.finrank ℂ H) :
    M₁ ≠ M₂ := by
  intro heq
  have : FiniteDimensional ℂ H := h.finiteDimensional
  have hcard : M₁.ncard = Module.finrank ℂ H := h.isOrthonormalBasisSet_left.ncard_eq_finrank
  have hne : M₁.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨u, hu⟩ := hne
  exact (Set.disjoint_left.mp (h.disjoint_of_two_le_finrank hd) hu) (heq ▸ hu)

/-- A `LinearIsometryEquiv` preserves and reflects mutual unbiasedness under set images. -/
lemma AreMutuallyUnbiased.map_linearIsometryEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] (e : H ≃ₗᵢ[ℂ] H') (M₁ M₂ : Set H) :
    AreMutuallyUnbiased H' (e '' M₁) (e '' M₂) ↔ AreMutuallyUnbiased H M₁ M₂ := by
  simp only [areMutuallyUnbiased_iff, IsOrthonormalBasisSet.map_linearIsometryEquiv,
    e.toLinearEquiv.finrank_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h u hu v hv
    simpa only [LinearIsometryEquiv.inner_map_map] using
      h (e u) (Set.mem_image_of_mem e hu) (e v) (Set.mem_image_of_mem e hv)
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    simpa only [LinearIsometryEquiv.inner_map_map] using h u hu v hv

/-- Mutual unbiasedness is equivalent to positive dimension, orthonormal basis conditions, and
the squared-overlap identity $\|\langle u, v \rangle_{\mathbb{C}}\|^2 = (\dim_{\mathbb{C}} H)^{-1}$.
-/
theorem areMutuallyUnbiased_iff_norm_sq (M₁ M₂ : Set H) :
    AreMutuallyUnbiased H M₁ M₂ ↔
      0 < Module.finrank ℂ H ∧ IsOrthonormalBasisSet H M₁ ∧ IsOrthonormalBasisSet H M₂ ∧
        ∀ u ∈ M₁, ∀ v ∈ M₂, ‖⟪u, v⟫_ℂ‖ ^ 2 = (Module.finrank ℂ H : ℝ)⁻¹ := by
  simp only [areMutuallyUnbiased_iff]
  refine and_congr_right fun hd ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hsqrt_nonneg : 0 ≤ (Real.sqrt (Module.finrank ℂ H))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hsq_inv : ((Real.sqrt (Module.finrank ℂ H))⁻¹) ^ 2 = (Module.finrank ℂ H : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_pos.mpr hd).le]
  refine forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ ?_
  rw [← hsq_inv, sq_eq_sq₀ (norm_nonneg _) hsqrt_nonneg]

end GeneralMUB

/-- A collection $\mathcal{B}$ of subsets of a complex inner product space $H$ is a complete set of
mutually unbiased bases (complete MUB set) if $\dim_{\mathbb{C}} H > 0$ (which implies $H$ is
finite-dimensional of positive dimension), every member is an orthonormal basis set, distinct
members are pairwise mutually unbiased, and $|\mathcal{B}| = \dim_{\mathbb{C}} H + 1$. -/
def IsCompleteMUBSet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ℬ : Set (Set H)) : Prop :=
  0 < Module.finrank ℂ H ∧
    (∀ M ∈ ℬ, IsOrthonormalBasisSet H M) ∧
    ℬ.Pairwise (AreMutuallyUnbiased H) ∧
    ℬ.ncard = Module.finrank ℂ H + 1

/-- Definitional equality for `IsCompleteMUBSet`. -/
lemma isCompleteMUBSet_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ℬ : Set (Set H)) :
    IsCompleteMUBSet H ℬ =
      (0 < Module.finrank ℂ H ∧
        (∀ M ∈ ℬ, IsOrthonormalBasisSet H M) ∧
        ℬ.Pairwise (AreMutuallyUnbiased H) ∧
        ℬ.ncard = Module.finrank ℂ H + 1) := by
  rfl

/-- Unfolding characterization of `IsCompleteMUBSet`. -/
@[simp, grind =]
lemma isCompleteMUBSet_iff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ℬ : Set (Set H)) :
    IsCompleteMUBSet H ℬ ↔
      0 < Module.finrank ℂ H ∧
        (∀ M ∈ ℬ, IsOrthonormalBasisSet H M) ∧
        ℬ.Pairwise (AreMutuallyUnbiased H) ∧
        ℬ.ncard = Module.finrank ℂ H + 1 := by
  rfl

section CompleteMUB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every complete MUB set lives in a space of positive complex dimension. -/
lemma IsCompleteMUBSet.finrank_pos {ℬ : Set (Set H)} (hℬ : IsCompleteMUBSet H ℬ) :
    0 < Module.finrank ℂ H :=
  hℬ.1

/-- Any space admitting a complete MUB set is finite-dimensional over $\mathbb{C}$. -/
lemma IsCompleteMUBSet.finiteDimensional {ℬ : Set (Set H)} (hℬ : IsCompleteMUBSet H ℬ) :
    FiniteDimensional ℂ H :=
  Module.finite_of_finrank_pos hℬ.finrank_pos

/-- Every member of a complete MUB set is an orthonormal basis set. -/
lemma IsCompleteMUBSet.isOrthonormalBasisSet {ℬ : Set (Set H)} (hℬ : IsCompleteMUBSet H ℬ)
    {M : Set H} (hM : M ∈ ℬ) : IsOrthonormalBasisSet H M :=
  hℬ.2.1 M hM

/-- Distinct members of a complete MUB set are mutually unbiased. -/
lemma IsCompleteMUBSet.pairwise {ℬ : Set (Set H)} (hℬ : IsCompleteMUBSet H ℬ) :
    ℬ.Pairwise (AreMutuallyUnbiased H) :=
  hℬ.2.2.1

/-- A complete MUB set has cardinality $\dim_{\mathbb{C}} H + 1$. -/
lemma IsCompleteMUBSet.ncard_eq {ℬ : Set (Set H)} (hℬ : IsCompleteMUBSet H ℬ) :
    ℬ.ncard = Module.finrank ℂ H + 1 :=
  hℬ.2.2.2

/-- Every complete MUB set is finite. -/
lemma IsCompleteMUBSet.finite {ℬ : Set (Set H)} (hℬ : IsCompleteMUBSet H ℬ) : ℬ.Finite :=
  Set.finite_of_ncard_ne_zero (by rw [hℬ.ncard_eq]; exact Nat.succ_ne_zero _)

/-- Every complete MUB set is nonempty. -/
lemma IsCompleteMUBSet.nonempty {ℬ : Set (Set H)} (hℬ : IsCompleteMUBSet H ℬ) : ℬ.Nonempty :=
  Set.nonempty_of_ncard_ne_zero (by rw [hℬ.ncard_eq]; exact Nat.succ_ne_zero _)

/-- In a zero-dimensional space (`Subsingleton H`), no family of subsets is a complete MUB set. -/
lemma not_isCompleteMUBSet_of_subsingleton [Subsingleton H] (ℬ : Set (Set H)) :
    ¬ IsCompleteMUBSet H ℬ := by
  intro hℬ
  have hpos := hℬ.finrank_pos
  rw [Module.finrank_zero_of_subsingleton] at hpos
  exact lt_irrefl 0 hpos

/-- A `LinearIsometryEquiv` preserves and reflects complete MUB sets under elementwise image. -/
lemma IsCompleteMUBSet.map_linearIsometryEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] (e : H ≃ₗᵢ[ℂ] H') (ℬ : Set (Set H)) :
    IsCompleteMUBSet H' ((fun M : Set H ↦ e '' M) '' ℬ) ↔ IsCompleteMUBSet H ℬ := by
  have himg_inj : Function.Injective (fun M : Set H ↦ e '' M) :=
    Set.image_injective.mpr e.injective
  simp only [isCompleteMUBSet_iff, Set.ncard_image_of_injective _ himg_inj,
    e.toLinearEquiv.finrank_eq]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ Iff.rfl)
  · constructor
    · intro h M hM
      exact (IsOrthonormalBasisSet.map_linearIsometryEquiv e M).mp
        (h (e '' M) (Set.mem_image_of_mem _ hM))
    · rintro h _ ⟨M, hM, rfl⟩
      exact (IsOrthonormalBasisSet.map_linearIsometryEquiv e M).mpr (h M hM)
  · constructor
    · intro h M₁ hM₁ M₂ hM₂ hne
      have hne' : e '' M₁ ≠ e '' M₂ := fun heq ↦ hne (himg_inj heq)
      exact (AreMutuallyUnbiased.map_linearIsometryEquiv e M₁ M₂).mp
        (h (Set.mem_image_of_mem _ hM₁) (Set.mem_image_of_mem _ hM₂) hne')
    · rintro h _ ⟨M₁, hM₁, rfl⟩ _ ⟨M₂, hM₂, rfl⟩ hne'
      have hne : M₁ ≠ M₂ := fun heq ↦ hne' (congrArg _ heq)
      exact (AreMutuallyUnbiased.map_linearIsometryEquiv e M₁ M₂).mpr (h hM₁ hM₂ hne)

/-- In dimension $\dim_{\mathbb{C}} H \ge 2$, any indexed family $M : \iota \to \mathrm{Set}\,H$
whose distinct members are mutually unbiased is injective. -/
theorem injective_of_pairwise_areMutuallyUnbiased {ι : Type*}
    (hd : 2 ≤ Module.finrank ℂ H) {M : ι → Set H}
    (hpair : ∀ i j, i ≠ j → AreMutuallyUnbiased H (M i) (M j)) :
    Function.Injective M := by
  intro i j hij
  by_contra hne
  exact (hpair i j hne).ne_of_two_le_finrank hd hij

/-- In dimension $\dim_{\mathbb{C}} H \ge 2$, the range of a $(\dim_{\mathbb{C}} H + 1)$-element
indexed family of pairwise mutually unbiased orthonormal basis sets is a complete MUB set. -/
theorem isCompleteMUBSet_range_of_pairwise {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = Module.finrank ℂ H + 1) (hd : 2 ≤ Module.finrank ℂ H)
    (M : ι → Set H) (hM : ∀ i, IsOrthonormalBasisSet H (M i))
    (hpair : ∀ i j, i ≠ j → AreMutuallyUnbiased H (M i) (M j)) :
    IsCompleteMUBSet H (Set.range M) := by
  have hinj : Function.Injective M := injective_of_pairwise_areMutuallyUnbiased hd hpair
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hM i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hpair i j (fun hij ↦ hne (congrArg M hij))
  · rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, hcard]

/-- In dimension $\dim_{\mathbb{C}} H \ge 2$, no subset of $H$ is mutually unbiased with itself. -/
lemma not_areMutuallyUnbiased_self (hd : 2 ≤ Module.finrank ℂ H)
    (M : Set H) :
    ¬ AreMutuallyUnbiased H M M :=
  fun h ↦ h.ne_of_two_le_finrank hd rfl

end CompleteMUB

end MUBDefinitions

end QuantumInformation

end MutuallyUnbiasedBases

section QubitMUBWitnesses

open scoped InnerProductSpace

namespace QuantumInformation

private lemma inv_sqrt_two_mul_self_real :
    (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
  rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

private lemma inv_sqrt_two_mul_self_complex :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, inv_sqrt_two_mul_self_real]
  norm_num

private lemma inv_sqrt_two_normSq :
    Complex.normSq ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
  rw [Complex.normSq_ofReal, inv_sqrt_two_mul_self_real]

private lemma norm_eq_inv_sqrt_two_of_normSq {z : ℂ} (hz : Complex.normSq z = 1 / 2) :
    ‖z‖ = (Real.sqrt 2)⁻¹ := by
  have hsq : ‖z‖ ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hz, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg z) (inv_nonneg.mpr (Real.sqrt_nonneg 2))).mp hsq

private lemma normSq_inv_sqrt_two_quad (ε₁ ε₂ : ℂ) (h₁ : ε₁ = 1 ∨ ε₁ = -1)
    (h₂ : ε₂ = Complex.I ∨ ε₂ = -Complex.I) :
    Complex.normSq (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
      (ε₁ * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (ε₂ * ((1 / Real.sqrt 2 : ℝ) : ℂ))) = 1 / 2 := by
  have h : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
      (ε₁ * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (ε₂ * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
      (1 / 2 : ℂ) * (1 + ε₁ * ε₂) := by
    linear_combination (1 + ε₁ * ε₂) * inv_sqrt_two_mul_self_complex
  rw [h, Complex.normSq_mul]
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> norm_num [Complex.normSq_apply]

private lemma inner_fin_two (a b c d : ℂ) :
    ⟪(!₂[a, b] : EuclideanSpace ℂ (Fin 2)), !₂[c, d]⟫_ℂ =
      starRingEnd ℂ a * c + starRingEnd ℂ b * d := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma isOrthonormalBasisSet_pair_fin_two {u v : EuclideanSpace ℂ (Fin 2)}
    (hu : ⟪u, u⟫_ℂ = 1) (hv : ⟪v, v⟫_ℂ = 1) (huv : ⟪u, v⟫_ℂ = 0) :
    IsOrthonormalBasisSet (EuclideanSpace ℂ (Fin 2)) {u, v} := by
  have hvu : ⟪v, u⟫_ℂ = 0 := by
    rw [← inner_conj_symm, huv, map_zero]
  have horth : Orthonormal ℂ ![u, v] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using hu
    · simpa using huv
    · simpa using hvu
    · simpa using hv
  have hrange : Set.range ![u, v] = ({u, v} : Set (EuclideanSpace ℂ (Fin 2))) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hrange]
  exact isOrthonormalBasisSet_of_orthonormal_of_card_eq_finrank horth (by simp)

/-- The canonical computational ($Z$) orthonormal basis of `EuclideanSpace ℂ (Fin 2)`:
$\{ (1, 0), (0, 1) \}$. -/
def stdBasisFinTwo : Set (EuclideanSpace ℂ (Fin 2)) :=
  {!₂[(1 : ℂ), 0], !₂[(0 : ℂ), 1]}

/-- Definitional expansion of `stdBasisFinTwo`. -/
lemma stdBasisFinTwo_def :
    stdBasisFinTwo = ({!₂[(1 : ℂ), 0], !₂[(0 : ℂ), 1]} : Set (EuclideanSpace ℂ (Fin 2))) := by
  rfl

/-- The canonical Hadamard ($X$) orthonormal basis of `EuclideanSpace ℂ (Fin 2)`:
$\{ \frac{1}{\sqrt{2}}(1, 1), \frac{1}{\sqrt{2}}(1, -1) \}$. -/
noncomputable def hadamardBasisFinTwo : Set (EuclideanSpace ℂ (Fin 2)) :=
  {!₂[((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)],
   !₂[((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]}

/-- Definitional expansion of `hadamardBasisFinTwo`. -/
lemma hadamardBasisFinTwo_def :
    hadamardBasisFinTwo =
      ({!₂[((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)],
        !₂[((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]} :
        Set (EuclideanSpace ℂ (Fin 2))) := by
  rfl

/-- The canonical Pauli-$Y$ orthonormal basis of `EuclideanSpace ℂ (Fin 2)`:
$\{ \frac{1}{\sqrt{2}}(1, i), \frac{1}{\sqrt{2}}(1, -i) \}$. -/
noncomputable def yBasisFinTwo : Set (EuclideanSpace ℂ (Fin 2)) :=
  {!₂[((1 / Real.sqrt 2 : ℝ) : ℂ), Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)],
   !₂[((1 / Real.sqrt 2 : ℝ) : ℂ), -(Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ))]}

/-- Definitional expansion of `yBasisFinTwo`. -/
lemma yBasisFinTwo_def :
    yBasisFinTwo =
      ({!₂[((1 / Real.sqrt 2 : ℝ) : ℂ), Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)],
        !₂[((1 / Real.sqrt 2 : ℝ) : ℂ), -(Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ))]} :
        Set (EuclideanSpace ℂ (Fin 2))) := by
  rfl

/-- `stdBasisFinTwo` coincides with the range of `fun i : Fin 2 ↦ EuclideanSpace.single i 1`. -/
lemma stdBasisFinTwo_eq_range_single :
    stdBasisFinTwo = Set.range fun a : Fin 2 ↦ EuclideanSpace.single a (1 : ℂ) := by
  ext x
  simp only [stdBasisFinTwo_def, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
    Fin.exists_fin_two]
  constructor <;> rintro (rfl | rfl)
  · left; ext i; fin_cases i <;> simp
  · right; ext i; fin_cases i <;> simp
  · left; ext i; fin_cases i <;> simp
  · right; ext i; fin_cases i <;> simp

/-- `stdBasisFinTwo` is an orthonormal basis set of `EuclideanSpace ℂ (Fin 2)`. -/
theorem isOrthonormalBasisSet_stdBasisFinTwo :
    IsOrthonormalBasisSet (EuclideanSpace ℂ (Fin 2)) stdBasisFinTwo := by
  rw [stdBasisFinTwo_eq_range_single]
  exact isOrthonormalBasisSet_euclideanSpace_single (Fin 2)

/-- `hadamardBasisFinTwo` is an orthonormal basis set of `EuclideanSpace ℂ (Fin 2)`. -/
theorem isOrthonormalBasisSet_hadamardBasisFinTwo :
    IsOrthonormalBasisSet (EuclideanSpace ℂ (Fin 2)) hadamardBasisFinTwo := by
  refine isOrthonormalBasisSet_pair_fin_two ?_ ?_ ?_
  · rw [inner_fin_two]
    simp only [Complex.conj_ofReal, inv_sqrt_two_mul_self_complex]
    norm_num
  · rw [inner_fin_two]
    simp only [map_neg, Complex.conj_ofReal, neg_mul_neg, inv_sqrt_two_mul_self_complex]
    norm_num
  · rw [inner_fin_two]
    simp only [Complex.conj_ofReal, mul_neg, add_neg_cancel]

/-- `yBasisFinTwo` is an orthonormal basis set of `EuclideanSpace ℂ (Fin 2)`. -/
theorem isOrthonormalBasisSet_yBasisFinTwo :
    IsOrthonormalBasisSet (EuclideanSpace ℂ (Fin 2)) yBasisFinTwo := by
  refine isOrthonormalBasisSet_pair_fin_two ?_ ?_ ?_
  · rw [inner_fin_two]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    linear_combination 2 * inv_sqrt_two_mul_self_complex -
      ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 * Complex.I_sq
  · rw [inner_fin_two]
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    linear_combination 2 * inv_sqrt_two_mul_self_complex -
      ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 * Complex.I_sq
  · rw [inner_fin_two]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg]
    ring_nf
    simp [Complex.I_sq]

/-- `stdBasisFinTwo` and `hadamardBasisFinTwo` are mutually unbiased. -/
theorem areMutuallyUnbiased_stdBasisFinTwo_hadamardBasisFinTwo :
    AreMutuallyUnbiased (EuclideanSpace ℂ (Fin 2)) stdBasisFinTwo hadamardBasisFinTwo := by
  refine ⟨by simp, isOrthonormalBasisSet_stdBasisFinTwo,
    isOrthonormalBasisSet_hadamardBasisFinTwo, ?_⟩
  simp only [stdBasisFinTwo_def, hadamardBasisFinTwo_def, Set.mem_insert_iff,
    Set.mem_singleton_iff, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  rintro u (rfl | rfl) v (rfl | rfl) <;>
    rw [inner_fin_two] <;>
    simp only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add, norm_neg] <;>
    exact norm_eq_inv_sqrt_two_of_normSq inv_sqrt_two_normSq

/-- `stdBasisFinTwo` and `yBasisFinTwo` are mutually unbiased. -/
theorem areMutuallyUnbiased_stdBasisFinTwo_yBasisFinTwo :
    AreMutuallyUnbiased (EuclideanSpace ℂ (Fin 2)) stdBasisFinTwo yBasisFinTwo := by
  refine ⟨by simp, isOrthonormalBasisSet_stdBasisFinTwo, isOrthonormalBasisSet_yBasisFinTwo, ?_⟩
  simp only [stdBasisFinTwo_def, yBasisFinTwo_def, Set.mem_insert_iff,
    Set.mem_singleton_iff, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  rintro u (rfl | rfl) v (rfl | rfl) <;>
    rw [inner_fin_two] <;>
    simp only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add, norm_neg,
      norm_mul, Complex.norm_I] <;>
    exact norm_eq_inv_sqrt_two_of_normSq inv_sqrt_two_normSq

/-- `hadamardBasisFinTwo` and `yBasisFinTwo` are mutually unbiased. -/
theorem areMutuallyUnbiased_hadamardBasisFinTwo_yBasisFinTwo :
    AreMutuallyUnbiased (EuclideanSpace ℂ (Fin 2)) hadamardBasisFinTwo yBasisFinTwo := by
  refine ⟨by simp, isOrthonormalBasisSet_hadamardBasisFinTwo,
    isOrthonormalBasisSet_yBasisFinTwo, ?_⟩
  simp only [hadamardBasisFinTwo_def, yBasisFinTwo_def, Set.mem_insert_iff,
    Set.mem_singleton_iff, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  rintro u (rfl | rfl) v (rfl | rfl) <;>
    rw [inner_fin_two] <;>
    apply norm_eq_inv_sqrt_two_of_normSq
  · simpa only [Complex.conj_ofReal, one_mul] using
      normSq_inv_sqrt_two_quad 1 Complex.I (Or.inl rfl) (Or.inl rfl)
  · simpa only [Complex.conj_ofReal, one_mul, neg_mul] using
      normSq_inv_sqrt_two_quad 1 (-Complex.I) (Or.inl rfl) (Or.inr rfl)
  · simpa only [map_neg, Complex.conj_ofReal, neg_mul, one_mul] using
      normSq_inv_sqrt_two_quad (-1) Complex.I (Or.inr rfl) (Or.inl rfl)
  · simpa only [map_neg, Complex.conj_ofReal, neg_mul, one_mul] using
      normSq_inv_sqrt_two_quad (-1) (-Complex.I) (Or.inr rfl) (Or.inr rfl)

/-- The three canonical qubit bases (`stdBasisFinTwo`, `hadamardBasisFinTwo`, `yBasisFinTwo`)
form a complete MUB set on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isCompleteMUBSet_qubit_three :
    IsCompleteMUBSet (EuclideanSpace ℂ (Fin 2))
      {stdBasisFinTwo, hadamardBasisFinTwo, yBasisFinTwo} := by
  let M : Fin 3 → Set (EuclideanSpace ℂ (Fin 2)) :=
    ![stdBasisFinTwo, hadamardBasisFinTwo, yBasisFinTwo]
  have hrange :
      Set.range M =
        ({stdBasisFinTwo, hadamardBasisFinTwo, yBasisFinTwo} :
          Set (Set (EuclideanSpace ℂ (Fin 2)))) := by
    ext S
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [M]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [← hrange]
  refine isCompleteMUBSet_range_of_pairwise (by simp) (by simp) M ?_ ?_
  · intro i
    fin_cases i
    · exact isOrthonormalBasisSet_stdBasisFinTwo
    · exact isOrthonormalBasisSet_hadamardBasisFinTwo
    · exact isOrthonormalBasisSet_yBasisFinTwo
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij)
    · exact areMutuallyUnbiased_stdBasisFinTwo_hadamardBasisFinTwo
    · exact areMutuallyUnbiased_stdBasisFinTwo_yBasisFinTwo
    · exact areMutuallyUnbiased_stdBasisFinTwo_hadamardBasisFinTwo.symm
    · exact areMutuallyUnbiased_hadamardBasisFinTwo_yBasisFinTwo
    · exact areMutuallyUnbiased_stdBasisFinTwo_yBasisFinTwo.symm
    · exact areMutuallyUnbiased_hadamardBasisFinTwo_yBasisFinTwo.symm

/-- Non-vacuity witness: `EuclideanSpace ℂ (Fin 2)` admits a complete MUB set. -/
theorem exists_isCompleteMUBSet_fin_two :
    ∃ ℬ : Set (Set (EuclideanSpace ℂ (Fin 2))),
      IsCompleteMUBSet (EuclideanSpace ℂ (Fin 2)) ℬ :=
  ⟨{stdBasisFinTwo, hadamardBasisFinTwo, yBasisFinTwo}, isCompleteMUBSet_qubit_three⟩

/-- Negative witness: no subset (in particular no orthonormal basis) of `EuclideanSpace ℂ (Fin 2)`
is mutually unbiased with itself. -/
theorem not_areMutuallyUnbiased_self_fin_two (M : Set (EuclideanSpace ℂ (Fin 2))) :
    ¬ AreMutuallyUnbiased (EuclideanSpace ℂ (Fin 2)) M M :=
  not_areMutuallyUnbiased_self (by simp) M

/-- Negative witness: a singleton basis `{stdBasisFinTwo}` is not a complete MUB set on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem not_isCompleteMUBSet_singleton_fin_two :
    ¬ IsCompleteMUBSet (EuclideanSpace ℂ (Fin 2)) {stdBasisFinTwo} := by
  intro h
  have hcard := h.ncard_eq
  simp at hcard

end QuantumInformation

end QubitMUBWitnesses

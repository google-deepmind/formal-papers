module

public import PaperLib.Algebra.VectorLattice.BirkhoffNormalForm

/-!
# Riesz Bimorphisms and Bi-Injectivity on Vector Lattices

Foundational theory of Riesz bimorphisms (`LinearMap.IsRieszBimorphism`) and bi-injective
bilinear maps (`LinearMap.IsBiInjective`) on lattice-ordered real vector spaces:

1. **Riesz bimorphisms & bi-injectivity**:
   bilinear maps `φ : E →ₗ[ℝ] F →ₗ[ℝ] G` whose nonnegative slices are Riesz homomorphisms,
   nonnegativity on `E₊ × F₊`, slicewise join and meet preservation, monotonicity on nonnegative
   pairs, symmetry under `LinearMap.flip`, and modulus identity `|φ x y| = φ |x| |y|`.
2. **Functorial stability**:
   left composition with a `RieszHom` (`IsRieszBimorphism.comp_rieszHom`,
   `IsBiInjective.comp_rieszHom`) and restriction to `VectorLattice.RieszSubspace`
   (`IsRieszBimorphism.restrict`, `IsBiInjective.restrict`).
3. **Principal-ideal stability and exhaustion**:
   stability on principal order ideals (`mem_principalOrderIdeal_of_mem_principalOrderIdeal`),
   principal-ideal exhaustion in the Riesz span of pure tensors
   (`exists_mem_span_principalOrderIdeal`), and cofinality domination `|w| ≤ φ u v` for elements
   of `RieszSubspace.span (Set.range fun p : E × F ↦ φ p.1 p.2)` (`exists_abs_le_of_mem_span`).
4. **Nontriviality and separation witnesses**:
   `LinearMap.mul ℝ ℝ` is a bi-injective Riesz bimorphism on `ℝ × ℝ → ℝ`, whereas
   `-(LinearMap.mul ℝ ℝ)` is bi-injective without being a Riesz bimorphism.

## Main declarations

- `LinearMap.IsBiInjective`, `LinearMap.isBiInjective_def`, `LinearMap.isBiInjective_iff`,
  `LinearMap.IsBiInjective.flip`, `LinearMap.IsBiInjective.comp_rieszHom`,
  `LinearMap.IsBiInjective.restrict`
- `LinearMap.IsRieszBimorphism`, `LinearMap.isRieszBimorphism_def`,
  `LinearMap.isRieszBimorphism_iff`, `LinearMap.IsRieszBimorphism.nonneg_of_nonneg`,
  `LinearMap.IsRieszBimorphism.map_sup_left`, `LinearMap.IsRieszBimorphism.map_sup_right`,
  `LinearMap.IsRieszBimorphism.map_inf_left`, `LinearMap.IsRieszBimorphism.map_inf_right`,
  `LinearMap.IsRieszBimorphism.mono`, `LinearMap.IsRieszBimorphism.flip`,
  `LinearMap.IsRieszBimorphism.comp_rieszHom`, `LinearMap.IsRieszBimorphism.restrict`,
  `LinearMap.IsRieszBimorphism.map_abs_eq`,
  `LinearMap.IsRieszBimorphism.mem_principalOrderIdeal_of_mem_principalOrderIdeal`,
  `LinearMap.IsRieszBimorphism.exists_mem_span_principalOrderIdeal`,
  `LinearMap.IsRieszBimorphism.exists_abs_le_of_mem_span`
- Witnesses: `isRieszBimorphism_mul_real`, `not_isRieszBimorphism_neg_mul_real`

## References

* Anthony W. Wickstead, *Tensor Products of Archimedean Riesz Spaces: a Representational
  Approach*, arXiv:2402.04934 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LinearMap

section RieszBimorphism

section CoreBimorphism

variable {E F G : Type*}
  [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- An `ℝ`-bilinear map `φ : E →ₗ[ℝ] F →ₗ[ℝ] G` is *bi-injective* if `φ x y = 0` implies
`x = 0 ∨ y = 0`. -/
def IsBiInjective (φ : E →ₗ[ℝ] F →ₗ[ℝ] G) : Prop :=
  ∀ x : E, ∀ y : F, φ x y = 0 → x = 0 ∨ y = 0

/-- Definitional unfolding of `LinearMap.IsBiInjective`. -/
lemma isBiInjective_def (φ : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    φ.IsBiInjective ↔ ∀ x : E, ∀ y : F, φ x y = 0 → x = 0 ∨ y = 0 := Iff.rfl

/-- Unfolding characterization of `LinearMap.IsBiInjective`. -/
@[simp, grind =] lemma isBiInjective_iff {φ : E →ₗ[ℝ] F →ₗ[ℝ] G} :
    φ.IsBiInjective ↔ ∀ x : E, ∀ y : F, φ x y = 0 → x = 0 ∨ y = 0 := Iff.rfl

/-- Flipping arguments preserves `IsBiInjective`. -/
theorem IsBiInjective.flip {φ : E →ₗ[ℝ] F →ₗ[ℝ] G} (hφ : φ.IsBiInjective) :
    φ.flip.IsBiInjective :=
  fun y x h ↦ (hφ x y h).symm

section CompositionBiInjective

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Left composition with an injective `RieszHom` preserves `IsBiInjective`. -/
theorem IsBiInjective.comp_rieszHom [Lattice G] [Lattice H] {φ : E →ₗ[ℝ] F →ₗ[ℝ] G}
    (hφ : φ.IsBiInjective) {T : PaperLib.RieszHom ℝ G H} (hT : Function.Injective T) :
    (φ.compr₂ T.toLinearMap).IsBiInjective := by
  intro x y h
  change T (φ x y) = 0 at h
  exact hφ x y (hT (h.trans (map_zero T).symm))

/-- Restricting a bi-injective bilinear map to Riesz subspaces preserves `IsBiInjective`. -/
theorem IsBiInjective.restrict [Lattice E] [Lattice F]
    {φ : E →ₗ[ℝ] F →ₗ[ℝ] G} (hφ : φ.IsBiInjective)
    (S : VectorLattice.RieszSubspace E) (T : VectorLattice.RieszSubspace F) :
    (φ.compl₁₂ S.toSubmodule.subtype T.toSubmodule.subtype).IsBiInjective := by
  intro x y h
  change φ (x : E) (y : F) = 0 at h
  rcases hφ (x : E) (y : F) h with hx | hy
  · exact Or.inl (Subtype.ext hx)
  · exact Or.inr (Subtype.ext hy)

end CompositionBiInjective

variable [Lattice E] [Lattice F] [Lattice G]

/-- An `ℝ`-bilinear map `φ : E →ₗ[ℝ] F →ₗ[ℝ] G` is a *Riesz bimorphism* if for every `y ≥ 0`
in `F` the left slice `φ.flip y` is a Riesz homomorphism, and for every `x ≥ 0` in `E` the right
slice `φ x` is a Riesz homomorphism. -/
def IsRieszBimorphism (φ : E →ₗ[ℝ] F →ₗ[ℝ] G) : Prop :=
  (∀ y : F, 0 ≤ y → PaperLib.LinearMap.IsRieszHom (φ.flip y)) ∧
    (∀ x : E, 0 ≤ x → PaperLib.LinearMap.IsRieszHom (φ x))

/-- Definitional unfolding of `LinearMap.IsRieszBimorphism`. -/
lemma isRieszBimorphism_def (φ : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    φ.IsRieszBimorphism ↔
      (∀ y : F, 0 ≤ y → PaperLib.LinearMap.IsRieszHom (φ.flip y)) ∧
        (∀ x : E, 0 ≤ x → PaperLib.LinearMap.IsRieszHom (φ x)) := Iff.rfl

/-- Unfolding characterization of `LinearMap.IsRieszBimorphism`. -/
@[simp, grind =] lemma isRieszBimorphism_iff {φ : E →ₗ[ℝ] F →ₗ[ℝ] G} :
    φ.IsRieszBimorphism ↔
      (∀ y : F, 0 ≤ y → PaperLib.LinearMap.IsRieszHom (φ.flip y)) ∧
        (∀ x : E, 0 ≤ x → PaperLib.LinearMap.IsRieszHom (φ x)) := Iff.rfl

/-- A Riesz bimorphism maps pairs of nonnegative elements to nonnegative elements. -/
theorem IsRieszBimorphism.nonneg_of_nonneg {φ : E →ₗ[ℝ] F →ₗ[ℝ] G}
    (hφ : φ.IsRieszBimorphism) {x : E} {y : F} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ φ x y :=
  (hφ.2 x hx).nonneg_of_nonneg hy

/-- Left join preservation of a Riesz bimorphism at a nonnegative right parameter. -/
theorem IsRieszBimorphism.map_sup_left {φ : E →ₗ[ℝ] F →ₗ[ℝ] G}
    (hφ : φ.IsRieszBimorphism) (x₁ x₂ : E) {y : F} (hy : 0 ≤ y) :
    φ (x₁ ⊔ x₂) y = φ x₁ y ⊔ φ x₂ y :=
  PaperLib.LinearMap.isRieszHom_iff.mp (hφ.1 y hy) x₁ x₂

/-- Right join preservation of a Riesz bimorphism at a nonnegative left parameter. -/
theorem IsRieszBimorphism.map_sup_right {φ : E →ₗ[ℝ] F →ₗ[ℝ] G}
    (hφ : φ.IsRieszBimorphism) {x : E} (hx : 0 ≤ x) (y₁ y₂ : F) :
    φ x (y₁ ⊔ y₂) = φ x y₁ ⊔ φ x y₂ :=
  PaperLib.LinearMap.isRieszHom_iff.mp (hφ.2 x hx) y₁ y₂

/-- A Riesz bimorphism is monotone in both arguments when the other argument is nonnegative. -/
theorem IsRieszBimorphism.mono {φ : E →ₗ[ℝ] F →ₗ[ℝ] G}
    (hφ : φ.IsRieszBimorphism) {x₁ x₂ : E} {y₁ y₂ : F}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hx₁ : 0 ≤ x₁) (hy₂ : 0 ≤ y₂) :
    φ x₁ y₁ ≤ φ x₂ y₂ :=
  ((hφ.2 x₁ hx₁).monotone hy).trans ((hφ.1 y₂ hy₂).monotone hx)

/-- Flipping arguments preserves `IsRieszBimorphism`. -/
theorem IsRieszBimorphism.flip {φ : E →ₗ[ℝ] F →ₗ[ℝ] G} (hφ : φ.IsRieszBimorphism) :
    φ.flip.IsRieszBimorphism :=
  ⟨fun x hx ↦ hφ.2 x hx, fun y hy ↦ hφ.1 y hy⟩

/-- Left composition with a `RieszHom` preserves `IsRieszBimorphism`. -/
theorem IsRieszBimorphism.comp_rieszHom {H : Type*} [AddCommGroup H] [Lattice H] [Module ℝ H]
    {φ : E →ₗ[ℝ] F →ₗ[ℝ] G} (hφ : φ.IsRieszBimorphism) (T : PaperLib.RieszHom ℝ G H) :
    (φ.compr₂ T.toLinearMap).IsRieszBimorphism := by
  refine ⟨fun y hy ↦ PaperLib.LinearMap.isRieszHom_iff.mpr fun x₁ x₂ ↦ ?_,
    fun x hx ↦ PaperLib.LinearMap.isRieszHom_iff.mpr fun y₁ y₂ ↦ ?_⟩
  · change T (φ (x₁ ⊔ x₂) y) = T (φ x₁ y) ⊔ T (φ x₂ y)
    rw [hφ.map_sup_left x₁ x₂ hy, map_sup T]
  · change T (φ x (y₁ ⊔ y₂)) = T (φ x y₁) ⊔ T (φ x y₂)
    rw [hφ.map_sup_right hx y₁ y₂, map_sup T]

/-- Restricting a Riesz bimorphism to Riesz subspaces yields a Riesz bimorphism. -/
theorem IsRieszBimorphism.restrict [IsOrderedAddMonoid E] [IsOrderedAddMonoid F]
    {φ : E →ₗ[ℝ] F →ₗ[ℝ] G} (hφ : φ.IsRieszBimorphism)
    (S : VectorLattice.RieszSubspace E) (T : VectorLattice.RieszSubspace F) :
    (φ.compl₁₂ S.subtype.toLinearMap T.subtype.toLinearMap).IsRieszBimorphism := by
  refine ⟨fun y hy ↦ PaperLib.LinearMap.isRieszHom_iff.mpr fun x₁ x₂ ↦ ?_,
    fun x hx ↦ PaperLib.LinearMap.isRieszHom_iff.mpr fun y₁ y₂ ↦ ?_⟩
  · change φ (x₁ ⊔ x₂ : E) (y : F) = φ (x₁ : E) (y : F) ⊔ φ (x₂ : E) (y : F)
    exact hφ.map_sup_left (x₁ : E) (x₂ : E) (Subtype.coe_le_coe.mpr hy)
  · change φ (x : E) (y₁ ⊔ y₂ : F) = φ (x : E) (y₁ : F) ⊔ φ (x : E) (y₂ : F)
    exact hφ.map_sup_right (Subtype.coe_le_coe.mpr hx) (y₁ : F) (y₂ : F)

end CoreBimorphism

section LatticeGroupBimorphism

variable {E F G : Type*}
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
  [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] [Module ℝ G]

omit [IsOrderedAddMonoid F] in
/-- A Riesz bimorphism preserves infima in the left argument when the right argument is
nonnegative. -/
theorem IsRieszBimorphism.map_inf_left {φ : E →ₗ[ℝ] F →ₗ[ℝ] G}
    (hφ : φ.IsRieszBimorphism) (x₁ x₂ : E) {y : F} (hy : 0 ≤ y) :
    φ (x₁ ⊓ x₂) y = φ x₁ y ⊓ φ x₂ y :=
  (hφ.1 y hy).map_inf x₁ x₂

omit [IsOrderedAddMonoid E] in
/-- A Riesz bimorphism preserves infima in the right argument when the left argument is
nonnegative. -/
theorem IsRieszBimorphism.map_inf_right {φ : E →ₗ[ℝ] F →ₗ[ℝ] G}
    (hφ : φ.IsRieszBimorphism) {x : E} (hx : 0 ≤ x) (y₁ y₂ : F) :
    φ x (y₁ ⊓ y₂) = φ x y₁ ⊓ φ x y₂ :=
  (hφ.2 x hx).map_inf y₁ y₂

/-- A Riesz bimorphism satisfies `|φ x y| = φ |x| |y|` for all `x : E`, `y : F`. -/
theorem IsRieszBimorphism.map_abs_eq {φ : E →ₗ[ℝ] F →ₗ[ℝ] G}
    (hφ : φ.IsRieszBimorphism) (x : E) (y : F) :
    |φ x y| = φ |x| |y| := by
  set u := φ x⁺ y⁺ + φ x⁻ y⁻
  set v := φ x⁺ y⁻ + φ x⁻ y⁺
  have hpp : 0 ≤ φ x⁺ y⁺ := hφ.nonneg_of_nonneg (posPart_nonneg x) (posPart_nonneg y)
  have hnn : 0 ≤ φ x⁻ y⁻ := hφ.nonneg_of_nonneg (negPart_nonneg x) (negPart_nonneg y)
  have hpn : 0 ≤ φ x⁺ y⁻ := hφ.nonneg_of_nonneg (posPart_nonneg x) (negPart_nonneg y)
  have hnp : 0 ≤ φ x⁻ y⁺ := hφ.nonneg_of_nonneg (negPart_nonneg x) (posPart_nonneg y)
  have hxp_yp_pn : (φ x⁺ y⁺) ⊓ (φ x⁺ y⁻) = 0 := by
    rw [← (hφ.2 x⁺ (posPart_nonneg x)).map_inf, posPart_inf_negPart_eq_zero, map_zero]
  have hxp_yp_np : (φ x⁺ y⁺) ⊓ (φ x⁻ y⁺) = 0 := by
    change (φ.flip y⁺ x⁺) ⊓ (φ.flip y⁺ x⁻) = 0
    rw [← (hφ.1 y⁺ (posPart_nonneg y)).map_inf, posPart_inf_negPart_eq_zero, map_zero]
  have hxn_yn_pn : (φ x⁻ y⁻) ⊓ (φ x⁺ y⁻) = 0 := by
    change (φ.flip y⁻ x⁻) ⊓ (φ.flip y⁻ x⁺) = 0
    rw [← (hφ.1 y⁻ (negPart_nonneg y)).map_inf, inf_comm, posPart_inf_negPart_eq_zero, map_zero]
  have hxn_yn_np : (φ x⁻ y⁻) ⊓ (φ x⁻ y⁺) = 0 := by
    rw [← (hφ.2 x⁻ (negPart_nonneg x)).map_inf, inf_comm, posPart_inf_negPart_eq_zero, map_zero]
  have huv : u ⊓ v = 0 := le_antisymm
    ((inf_add_le_add_inf hpp hnn (add_nonneg hpn hnp)).trans
      ((add_le_add
        (by
          rw [inf_comm]
          exact (inf_add_le_add_inf hpn hnp hpp).trans_eq
            (by rw [inf_comm _ (φ x⁺ y⁺), hxp_yp_pn, inf_comm _ (φ x⁺ y⁺), hxp_yp_np, add_zero]))
        (by
          rw [inf_comm]
          exact (inf_add_le_add_inf hpn hnp hnn).trans_eq
            (by rw [inf_comm _ (φ x⁻ y⁻), hxn_yn_pn, inf_comm _ (φ x⁻ y⁻), hxn_yn_np, add_zero])))
        |>.trans_eq (add_zero 0)))
    (le_inf (add_nonneg hpp hnn) (add_nonneg hpn hnp))
  have hxy : φ x y = u - v := by
    calc φ x y = φ (x⁺ - x⁻) (y⁺ - y⁻) := by rw [posPart_sub_negPart, posPart_sub_negPart]
      _ = φ x⁺ (y⁺ - y⁻) - φ x⁻ (y⁺ - y⁻) := by rw [LinearMap.map_sub₂]
      _ = (φ x⁺ y⁺ - φ x⁺ y⁻) - (φ x⁻ y⁺ - φ x⁻ y⁻) := by rw [map_sub, map_sub]
      _ = u - v := by dsimp only [u, v]; abel
  obtain ⟨hpos, hneg⟩ := (posPart_and_negPart_eq_iff (g := φ x y) (a := u) (b := v)).mp ⟨huv, hxy⟩
  calc |φ x y| = (φ x y)⁺ + (φ x y)⁻ := (posPart_add_negPart (φ x y)).symm
    _ = u + v := by rw [hpos, hneg]
    _ = φ (x⁺ + x⁻) (y⁺ + y⁻) := by
      rw [LinearMap.map_add₂, map_add, map_add]
      dsimp only [u, v]; abel
    _ = φ |x| |y| := by rw [posPart_add_negPart, posPart_add_negPart]

section PrincipalIdealExhaustion

variable [PosSMulMono ℝ E] [PosSMulMono ℝ F] [PosSMulMono ℝ G]

/-- Principal-ideal stability for a Riesz bimorphism: if `0 ≤ u`, `0 ≤ v`,
`x ∈ principalOrderIdeal u`, and `y ∈ principalOrderIdeal v`, then
`φ x y ∈ principalOrderIdeal (φ u v)`. -/
theorem IsRieszBimorphism.mem_principalOrderIdeal_of_mem_principalOrderIdeal
    {φ : E →ₗ[ℝ] F →ₗ[ℝ] G} (hφ : φ.IsRieszBimorphism) {u : E} {v : F}
    (hu : 0 ≤ u) (hv : 0 ≤ v) {x : E} {y : F}
    (hx : x ∈ VectorLattice.principalOrderIdeal u)
    (hy : y ∈ VectorLattice.principalOrderIdeal v) :
    φ x y ∈ VectorLattice.principalOrderIdeal (φ u v) := by
  obtain ⟨c₁, hc₁, hxu⟩ := (VectorLattice.mem_principalOrderIdeal_iff_of_nonneg hu).mp hx
  obtain ⟨c₂, hc₂, hyv⟩ := (VectorLattice.mem_principalOrderIdeal_iff_of_nonneg hv).mp hy
  rw [VectorLattice.mem_principalOrderIdeal_iff_of_nonneg (hφ.nonneg_of_nonneg hu hv)]
  refine ⟨c₁ * c₂, mul_nonneg hc₁ hc₂, ?_⟩
  rw [hφ.map_abs_eq x y]
  calc φ |x| |y| ≤ φ (c₁ • u) (c₂ • v) :=
        hφ.mono hxu hyv (abs_nonneg x) (smul_nonneg hc₂ hv)
    _ = (c₁ * c₂) • φ u v := by
        rw [LinearMap.map_smul₂, map_smul, smul_smul]

omit [IsOrderedAddMonoid G] [PosSMulMono ℝ G] in
/-- **Principal-ideal exhaustion for generated Riesz subspaces of pure tensors**:
for any `w ∈ RieszSubspace.span (Set.range fun p : E × F ↦ φ p.1 p.2)`, there exist nonnegative
elements `u : E` (`0 ≤ u`) and `v : F` (`0 ≤ v`) such that `w` already lies in the Riesz subspace
generated by the images of `principalOrderIdeal u × principalOrderIdeal v`. -/
theorem IsRieszBimorphism.exists_mem_span_principalOrderIdeal
    {φ : E →ₗ[ℝ] F →ₗ[ℝ] G} (_hφ : φ.IsRieszBimorphism)
    {w : G} (hw : w ∈ VectorLattice.RieszSubspace.span
      (Set.range fun p : E × F ↦ φ p.1 p.2)) :
    ∃ (u : E) (v : F), 0 ≤ u ∧ 0 ≤ v ∧
      w ∈ VectorLattice.RieszSubspace.span
        (Set.range fun p :
          VectorLattice.principalOrderIdeal u × VectorLattice.principalOrderIdeal v ↦
          φ p.1.val p.2.val) := by
  induction hw using VectorLattice.RieszSubspace.span_induction with
  | mem y hy =>
    obtain ⟨⟨x₁, x₂⟩, rfl⟩ := hy
    refine ⟨|x₁|, |x₂|, abs_nonneg x₁, abs_nonneg x₂,
      VectorLattice.RieszSubspace.subset_span ?_⟩
    have hx₁ : x₁ ∈ VectorLattice.principalOrderIdeal |x₁| := by
      rw [VectorLattice.principalOrderIdeal_abs]
      exact VectorLattice.mem_principalOrderIdeal_self x₁
    have hx₂ : x₂ ∈ VectorLattice.principalOrderIdeal |x₂| := by
      rw [VectorLattice.principalOrderIdeal_abs]
      exact VectorLattice.mem_principalOrderIdeal_self x₂
    exact ⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), rfl⟩
  | zero =>
    exact ⟨0, 0, le_rfl, le_rfl, (VectorLattice.RieszSubspace.span _).zero_mem⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨u₁, v₁, hu₁, hv₁, hwx⟩ := ihx
    obtain ⟨u₂, v₂, hu₂, hv₂, hwy⟩ := ihy
    refine ⟨u₁ ⊔ u₂, v₁ ⊔ v₂, le_sup_of_le_left hu₁, le_sup_of_le_left hv₁, ?_⟩
    have hmono₁ :
        VectorLattice.RieszSubspace.span
            (Set.range fun p : VectorLattice.principalOrderIdeal u₁ ×
              VectorLattice.principalOrderIdeal v₁ ↦ φ p.1.val p.2.val) ≤
          VectorLattice.RieszSubspace.span
            (Set.range fun p : VectorLattice.principalOrderIdeal (u₁ ⊔ u₂) ×
              VectorLattice.principalOrderIdeal (v₁ ⊔ v₂) ↦ φ p.1.val p.2.val) := by
      refine VectorLattice.RieszSubspace.span_mono ?_
      rintro _ ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
      exact ⟨(⟨a, VectorLattice.principalOrderIdeal_le_sup_left hu₁ hu₂ ha⟩,
        ⟨b, VectorLattice.principalOrderIdeal_le_sup_left hv₁ hv₂ hb⟩), rfl⟩
    have hmono₂ :
        VectorLattice.RieszSubspace.span
            (Set.range fun p : VectorLattice.principalOrderIdeal u₂ ×
              VectorLattice.principalOrderIdeal v₂ ↦ φ p.1.val p.2.val) ≤
          VectorLattice.RieszSubspace.span
            (Set.range fun p : VectorLattice.principalOrderIdeal (u₁ ⊔ u₂) ×
              VectorLattice.principalOrderIdeal (v₁ ⊔ v₂) ↦ φ p.1.val p.2.val) := by
      refine VectorLattice.RieszSubspace.span_mono ?_
      rintro _ ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
      exact ⟨(⟨a, VectorLattice.principalOrderIdeal_le_sup_right hu₁ hu₂ ha⟩,
        ⟨b, VectorLattice.principalOrderIdeal_le_sup_right hv₁ hv₂ hb⟩), rfl⟩
    exact (VectorLattice.RieszSubspace.span _).add_mem (hmono₁ hwx) (hmono₂ hwy)
  | smul r x _ ihx =>
    obtain ⟨u, v, hu, hv, hwx⟩ := ihx
    exact ⟨u, v, hu, hv, (VectorLattice.RieszSubspace.span _).smul_mem r hwx⟩
  | sup x y _ _ ihx ihy =>
    obtain ⟨u₁, v₁, hu₁, hv₁, hwx⟩ := ihx
    obtain ⟨u₂, v₂, hu₂, hv₂, hwy⟩ := ihy
    refine ⟨u₁ ⊔ u₂, v₁ ⊔ v₂, le_sup_of_le_left hu₁, le_sup_of_le_left hv₁, ?_⟩
    have hmono₁ :
        VectorLattice.RieszSubspace.span
            (Set.range fun p : VectorLattice.principalOrderIdeal u₁ ×
              VectorLattice.principalOrderIdeal v₁ ↦ φ p.1.val p.2.val) ≤
          VectorLattice.RieszSubspace.span
            (Set.range fun p : VectorLattice.principalOrderIdeal (u₁ ⊔ u₂) ×
              VectorLattice.principalOrderIdeal (v₁ ⊔ v₂) ↦ φ p.1.val p.2.val) := by
      refine VectorLattice.RieszSubspace.span_mono ?_
      rintro _ ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
      exact ⟨(⟨a, VectorLattice.principalOrderIdeal_le_sup_left hu₁ hu₂ ha⟩,
        ⟨b, VectorLattice.principalOrderIdeal_le_sup_left hv₁ hv₂ hb⟩), rfl⟩
    have hmono₂ :
        VectorLattice.RieszSubspace.span
            (Set.range fun p : VectorLattice.principalOrderIdeal u₂ ×
              VectorLattice.principalOrderIdeal v₂ ↦ φ p.1.val p.2.val) ≤
          VectorLattice.RieszSubspace.span
            (Set.range fun p : VectorLattice.principalOrderIdeal (u₁ ⊔ u₂) ×
              VectorLattice.principalOrderIdeal (v₁ ⊔ v₂) ↦ φ p.1.val p.2.val) := by
      refine VectorLattice.RieszSubspace.span_mono ?_
      rintro _ ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
      exact ⟨(⟨a, VectorLattice.principalOrderIdeal_le_sup_right hu₁ hu₂ ha⟩,
        ⟨b, VectorLattice.principalOrderIdeal_le_sup_right hv₁ hv₂ hb⟩), rfl⟩
    exact (VectorLattice.RieszSubspace.span _).sup_mem (hmono₁ hwx) (hmono₂ hwy)

omit [PosSMulMono ℝ F] in
/-- **Positively generated linear span and cofinality**: every
`w ∈ RieszSubspace.span (Set.range fun p : E × F ↦ φ p.1 p.2)` satisfies `|w| ≤ φ u v` for some
`0 ≤ u : E` and `0 ≤ v : F`. -/
theorem IsRieszBimorphism.exists_abs_le_of_mem_span
    {φ : E →ₗ[ℝ] F →ₗ[ℝ] G} (hφ : φ.IsRieszBimorphism)
    {w : G} (hw : w ∈ VectorLattice.RieszSubspace.span
      (Set.range fun p : E × F ↦ φ p.1 p.2)) :
    ∃ (u : E) (v : F), 0 ≤ u ∧ 0 ≤ v ∧ |w| ≤ φ u v := by
  let S : Set G := Set.range fun p : E × F ↦ φ p.1 p.2
  let A : Submodule ℝ G := Submodule.span ℝ S
  have hsymm : ∀ a ∈ A, ∃ z ∈ A, 0 ≤ z ∧ -z ≤ a ∧ a ≤ z := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨x₁, x₂⟩, rfl⟩ := hy
      refine ⟨φ |x₁| |x₂|, Submodule.subset_span ⟨(|x₁|, |x₂|), rfl⟩,
        hφ.nonneg_of_nonneg (abs_nonneg x₁) (abs_nonneg x₂), ?_, ?_⟩
      · rw [← hφ.map_abs_eq x₁ x₂]
        exact neg_le.mp (neg_le_abs (φ x₁ x₂))
      · exact (le_abs_self (φ x₁ x₂)).trans_eq (hφ.map_abs_eq x₁ x₂)
    | zero => exact ⟨0, A.zero_mem, le_rfl, by simp, le_rfl⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨z₁, hz₁A, hz₁0, hz₁neg, hz₁pos⟩ := ihx
      obtain ⟨z₂, hz₂A, hz₂0, hz₂neg, hz₂pos⟩ := ihy
      refine ⟨z₁ + z₂, A.add_mem hz₁A hz₂A, add_nonneg hz₁0 hz₂0, ?_, add_le_add hz₁pos hz₂pos⟩
      rw [neg_add]
      exact add_le_add hz₁neg hz₂neg
    | smul r x _ ihx =>
      obtain ⟨z, hzA, hz0, hzneg, hzpos⟩ := ihx
      refine ⟨|r| • z, A.smul_mem |r| hzA, smul_nonneg (abs_nonneg r) hz0, ?_, ?_⟩
      · rcases le_total 0 r with hr | hr
        · rw [abs_of_nonneg hr, ← smul_neg]
          exact smul_le_smul_of_nonneg_left hzneg hr
        · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
          rw [abs_of_nonpos hr, show -((-r) • z) = r • z by rw [neg_smul, neg_neg],
            show r • x = (-r) • (-x) by rw [neg_smul, smul_neg, neg_neg]]
          have h1 : (-r) • (-z) ≤ (-r) • (-x) := smul_le_smul_of_nonneg_left (neg_le_neg hzpos) hnr
          rwa [smul_neg, neg_smul, neg_neg] at h1
      · rcases le_total 0 r with hr | hr
        · rw [abs_of_nonneg hr]
          exact smul_le_smul_of_nonneg_left hzpos hr
        · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
          rw [abs_of_nonpos hr, show r • x = (-r) • (-x) by rw [neg_smul, smul_neg, neg_neg]]
          exact smul_le_smul_of_nonneg_left (neg_le.mp hzneg) hnr
  have hpos_A : ∀ a ∈ A, ∃ z ∈ A, 0 ≤ z ∧ a ≤ z := fun a ha ↦
    let ⟨z, hzA, hz0, _, hzpos⟩ := hsymm a ha
    ⟨z, hzA, hz0, hzpos⟩
  have hwA : w ∈ VectorLattice.RieszSubspace.span (A : Set G) := by
    simpa [A, S, VectorLattice.RieszSubspace.span_submodule_span] using hw
  obtain ⟨z, hzA, _, hzw⟩ :=
    VectorLattice.RieszSubspace.exists_mem_abs_le_of_mem_span_submodule hpos_A hwA
  have hdom_A : ∀ b ∈ A, ∃ (u : E) (v : F), 0 ≤ u ∧ 0 ≤ v ∧ |b| ≤ φ u v := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨x₁, x₂⟩, rfl⟩ := hy
      exact ⟨|x₁|, |x₂|, abs_nonneg x₁, abs_nonneg x₂, (hφ.map_abs_eq x₁ x₂).le⟩
    | zero => exact ⟨0, 0, le_rfl, le_rfl, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨u₁, v₁, hu₁, hv₁, hxu⟩ := ihx
      obtain ⟨u₂, v₂, hu₂, hv₂, hyv⟩ := ihy
      refine ⟨u₁ + u₂, v₁ + v₂, add_nonneg hu₁ hu₂, add_nonneg hv₁ hv₂, ?_⟩
      calc |x + y| ≤ |x| + |y| := abs_add_le x y
        _ ≤ φ u₁ v₁ + φ u₂ v₂ := add_le_add hxu hyv
        _ ≤ φ (u₁ + u₂) (v₁ + v₂) := by
          rw [LinearMap.map_add₂, map_add, map_add]
          have h12 : 0 ≤ φ u₁ v₂ := hφ.nonneg_of_nonneg hu₁ hv₂
          have h21 : 0 ≤ φ u₂ v₁ := hφ.nonneg_of_nonneg hu₂ hv₁
          have h1 : φ u₁ v₁ ≤ φ u₁ v₁ + φ u₁ v₂ := le_add_of_nonneg_right h12
          have h2 : φ u₂ v₂ ≤ φ u₂ v₁ + φ u₂ v₂ := le_add_of_nonneg_left h21
          exact add_le_add h1 h2
    | smul r x _ ihx =>
      obtain ⟨u, v, hu, hv, hxu⟩ := ihx
      refine ⟨|r| • u, v, smul_nonneg (abs_nonneg r) hu, hv, ?_⟩
      rw [VectorLattice.abs_smul, LinearMap.map_smul₂]
      exact smul_le_smul_of_nonneg_left hxu (abs_nonneg r)
  obtain ⟨u, v, hu, hv, hzu⟩ := hdom_A z hzA
  exact ⟨u, v, hu, hv, hzw.trans ((le_abs_self z).trans hzu)⟩

end PrincipalIdealExhaustion

end LatticeGroupBimorphism

end RieszBimorphism

end LinearMap

/-! ### Section 4: Nontriviality and Separation Witnesses -/

section Witnesses

/-- Positive witness: `LinearMap.mul ℝ ℝ` is a bi-injective Riesz bimorphism on `ℝ × ℝ → ℝ`. -/
theorem isRieszBimorphism_mul_real :
    (LinearMap.mul ℝ ℝ).IsRieszBimorphism ∧ (LinearMap.mul ℝ ℝ).IsBiInjective := by
  refine ⟨⟨fun y hy ↦ PaperLib.LinearMap.isRieszHom_iff.mpr fun x₁ x₂ ↦ ?_,
    fun x hx ↦ PaperLib.LinearMap.isRieszHom_iff.mpr fun y₁ y₂ ↦ ?_⟩,
    fun x y h ↦ mul_eq_zero.mp h⟩
  · change (x₁ ⊔ x₂) * y = x₁ * y ⊔ x₂ * y
    exact max_mul_of_nonneg x₁ x₂ hy
  · change x * (y₁ ⊔ y₂) = x * y₁ ⊔ x * y₂
    exact mul_max_of_nonneg y₁ y₂ hx

/-- Negative witness: `-(LinearMap.mul ℝ ℝ)` is bi-injective on `ℝ × ℝ → ℝ`, yet is not a
Riesz bimorphism. -/
theorem not_isRieszBimorphism_neg_mul_real :
    ¬ (-LinearMap.mul ℝ ℝ).IsRieszBimorphism ∧ (-LinearMap.mul ℝ ℝ).IsBiInjective := by
  refine ⟨fun h ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hnn : 0 ≤ (-LinearMap.mul ℝ ℝ) (1 : ℝ) (1 : ℝ) :=
      h.nonneg_of_nonneg zero_le_one zero_le_one
    change -(1 * 1 : ℝ) ≥ 0 at hnn
    norm_num at hnn
  · change -(x * y) = 0 at hxy
    exact mul_eq_zero.mp (neg_eq_zero.mp hxy)

end Witnesses

module

public import PaperLib.CategoryTheory.InfinityCategory.Cocartesian

/-!
# Relative Slice Fibrations, Outer Horn Cartesianness, and Equivalences in Inner Fibrations

This module develops the empty-subdiagram (`L = ⊥`) specialization of Joyal's relative slice and
coslice fibration theorem for inner fibrations of simplicial sets, gives the bidirectional
special outer-horn characterizations of cartesian and coCartesian edges along arbitrary simplicial
maps, and proves that equivalences in the total space of an inner fibration over a quasicategory
are both cartesian and coCartesian (and coincide with cartesian and coCartesian edges over base
equivalences).

## Main declarations

- `SSet.slice.rightFibration_pullbackLift_π`, `SSet.coslice.leftFibration_pullbackLift_π`:
  empty-subdiagram (`L = ⊥`) specializations of Joyal's relative slice/coslice right and left
  fibrations for inner fibrations.
- `SSet.Edge.isCoCartesian_iff_hornFilling_zero`, `SSet.Edge.isCartesian_iff_hornFilling_last`:
  bidirectional special initial and final outer horn characterizations of coCartesian and
  cartesian edges along arbitrary morphisms of simplicial sets.
- `SSet.InnerFibration.hornFilling_last_of_isEquivalence`,
  `SSet.Edge.IsEquivalence.isCoCartesian`, `SSet.Edge.IsEquivalence.isCartesian`,
  `SSet.Edge.isEquivalence_tfae_of_isEquivalence_map`: equivalences in inner fibrations over
  quasicategories are both cartesian and coCartesian, and coincide with cartesian and coCartesian
  edges over equivalences in the base.
-/

public section

open CategoryTheory Limits Simplicial

universe u

namespace SSet

/-! ### Empty-subdiagram relative Joyal slice and coslice fibrations -/

section RelativeSliceCoslice

variable {X S K : SSet.{u}}

/-- Empty-subdiagram (`L = ⊥`) specialization of Joyal's relative slice fibration theorem: for an
inner fibration `p : X ⟶ S` and a diagram `q : K ⟶ X`, the canonical morphism
`slice q ⟶ Limits.pullback p (slice.π (q ≫ p))` is a right fibration. -/
theorem slice.rightFibration_pullbackLift_π (p : X ⟶ S) [InnerFibration p] (q : K ⟶ X)
    (h : slice.π q ≫ p = slice.map (𝟙 K) p (by simp) ≫ slice.π (q ≫ p) := by rw [slice.map_π]) :
    RightFibration
      (Limits.pullback.lift (slice.π q) (slice.map (𝟙 K) p (by simp)) h :
        slice q ⟶ Limits.pullback p (slice.π (q ≫ p))) := by
  let j : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K := (⊥ : K.Subcomplex).ι
  have hbot : ¬ ((⊥ : K.Subcomplex) : SSet.{u}).Nonempty := fun ⟨x⟩ ↦ x.property
  have := slice.isIso_π (j ≫ q) hbot
  have := slice.isIso_π (j ≫ q ≫ p) hbot
  have hw₁ : slice.map (p := j ≫ q) (q := j ≫ q ≫ p) (𝟙 _) p (by simp) ≫
      slice.π (j ≫ q ≫ p) = slice.π (j ≫ q) ≫ p := slice.map_π _ _ _
  have hw₂ : slice.map (p := q ≫ p) (q := j ≫ q ≫ p) j (𝟙 S) (by simp) ≫
      slice.π (j ≫ q ≫ p) = (Iso.refl (slice (q ≫ p))).hom ≫ slice.π (q ≫ p) := by
    rw [Iso.refl_hom, Category.id_comp, slice.map_π, Category.comp_id]
  let e := asIso (Limits.pullback.map _ _ _ _ (slice.π (j ≫ q)) (Iso.refl (slice (q ≫ p))).hom
    (slice.π (j ≫ q ≫ p)) hw₁ hw₂)
  have hfac : slice.restrictionMap j p q ≫ e.hom =
      Limits.pullback.lift (slice.π q) (slice.map (𝟙 K) p (by simp)) h := by
    apply Limits.pullback.hom_ext
    · dsimp [e]
      rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst,
        slice.restrictionMap_fst_assoc, slice.map_π, Category.comp_id]
    · dsimp [e]
      rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd,
        slice.restrictionMap_snd_assoc, Category.comp_id]
  rw [← hfac]
  infer_instance

namespace slice

/-- Instance form of the `L = ⊥` specialization `slice q ⟶ Limits.pullback p (slice.π (q ≫ p))`. -/
instance instRightFibrationPullbackLiftπ (p : X ⟶ S) [InnerFibration p] (q : K ⟶ X)
    (h : slice.π q ≫ p = slice.map (𝟙 K) p (by simp) ≫ slice.π (q ≫ p) := by rw [slice.map_π]) :
    RightFibration
      (Limits.pullback.lift (slice.π q) (slice.map (𝟙 K) p (by simp)) h :
        slice q ⟶ Limits.pullback p (slice.π (q ≫ p))) :=
  slice.rightFibration_pullbackLift_π p q h

end slice

/-- Empty-subdiagram (`L = ⊥`) specialization of Joyal's relative coslice fibration theorem: for an
inner fibration `p : X ⟶ S` and a diagram `q : K ⟶ X`, the canonical morphism
`coslice q ⟶ Limits.pullback p (coslice.π (q ≫ p))` is a left fibration. -/
theorem coslice.leftFibration_pullbackLift_π (p : X ⟶ S) [InnerFibration p] (q : K ⟶ X)
    (h : coslice.π q ≫ p = coslice.map (𝟙 K) p (by simp) ≫ coslice.π (q ≫ p) :=
      by rw [coslice.map_π]) :
    LeftFibration
      (Limits.pullback.lift (coslice.π q) (coslice.map (𝟙 K) p (by simp)) h :
        coslice q ⟶ Limits.pullback p (coslice.π (q ≫ p))) := by
  let j : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K := (⊥ : K.Subcomplex).ι
  have hbot : ¬ ((⊥ : K.Subcomplex) : SSet.{u}).Nonempty := fun ⟨x⟩ ↦ x.property
  have := coslice.isIso_π (j ≫ q) hbot
  have := coslice.isIso_π (j ≫ q ≫ p) hbot
  have hw₁ : coslice.map (p := j ≫ q) (q := j ≫ q ≫ p) (𝟙 _) p (by simp) ≫
      coslice.π (j ≫ q ≫ p) = coslice.π (j ≫ q) ≫ p := coslice.map_π _ _ _
  have hw₂ : coslice.map (p := q ≫ p) (q := j ≫ q ≫ p) j (𝟙 S) (by simp) ≫
      coslice.π (j ≫ q ≫ p) = (Iso.refl (coslice (q ≫ p))).hom ≫ coslice.π (q ≫ p) := by
    rw [Iso.refl_hom, Category.id_comp, coslice.map_π, Category.comp_id]
  let e := asIso (Limits.pullback.map _ _ _ _ (coslice.π (j ≫ q)) (Iso.refl (coslice (q ≫ p))).hom
    (coslice.π (j ≫ q ≫ p)) hw₁ hw₂)
  have hfac : coslice.restrictionMap j p q ≫ e.hom =
      Limits.pullback.lift (coslice.π q) (coslice.map (𝟙 K) p (by simp)) h := by
    apply Limits.pullback.hom_ext
    · dsimp [e]
      rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst,
        coslice.restrictionMap_fst_assoc, coslice.map_π, Category.comp_id]
    · dsimp [e]
      rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd,
        coslice.restrictionMap_snd_assoc, Category.comp_id]
  rw [← hfac]
  infer_instance

namespace coslice

/-- Instance form of the `L = ⊥` specialization `coslice q ⟶ Limits.pullback p (coslice.π (q ≫ p))`.
-/
instance instLeftFibrationPullbackLiftπ (p : X ⟶ S) [InnerFibration p] (q : K ⟶ X)
    (h : coslice.π q ≫ p = coslice.map (𝟙 K) p (by simp) ≫ coslice.π (q ≫ p) :=
      by rw [coslice.map_π]) :
    LeftFibration
      (Limits.pullback.lift (coslice.π q) (coslice.map (𝟙 K) p (by simp)) h :
        coslice q ⟶ Limits.pullback p (coslice.π (q ≫ p))) :=
  coslice.leftFibration_pullbackLift_π p q h

end coslice

end RelativeSliceCoslice

/-! ### Special outer horn characterization of cartesian and coCartesian edges -/

section SpecialOuterHorn

/-- **Special Initial Outer Horn Characterization of CoCartesian Edges**: for any morphism
`p : X ⟶ S` of simplicial sets (with no fibrancy assumptions on `p`, `X`, or `S`) and any edge
`f : X.Edge x y`, `f` is `p`-coCartesian if and only if every commutative square from
`Λ[n + 2, 0].ι` to `p` whose initial `(0, 1)`-edge equals `f.edge` admits a diagonal filler. -/
theorem Edge.isCoCartesian_iff_hornFilling_zero {X S : SSet.{u}} {x y : X _⦋0⦌}
    (f : X.Edge x y) (p : X ⟶ S) :
    f.IsCoCartesian p ↔
      ∀ (n : ℕ) (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X) (τ : Δ[n + 2] ⟶ S),
        σ₀ ≫ p = Λ[n + 2, 0].ι ≫ τ →
        σ₀.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)) = f.edge →
        ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = τ :=
  ⟨fun hf _ σ₀ τ hcomm hf₀ ↦ hf.exists_lift_horn_zero σ₀ hf₀ τ hcomm,
    fun H ↦ Edge.isCoCartesian_of_hornFilling_zero f p fun n σ₀ τ hf₀ hcomm ↦ H n σ₀ τ hcomm hf₀⟩

/-- **Special Final Outer Horn Characterization of Cartesian Edges**: for any morphism `p : X ⟶ S`
of simplicial sets and any edge `f : X.Edge x y`, `f` is `p`-cartesian if and only if every
commutative square from `Λ[n + 2, Fin.last (n + 2)].ι` to `p` whose final `(n + 1, n + 2)`-edge
equals `f.edge` admits a diagonal filler. -/
theorem Edge.isCartesian_iff_hornFilling_last {X S : SSet.{u}} {x y : X _⦋0⦌}
    (f : X.Edge x y) (p : X ⟶ S) :
    f.IsCartesian p ↔
      ∀ (n : ℕ) (σ₀ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ X) (τ : Δ[n + 2] ⟶ S),
        σ₀ ≫ p = Λ[n + 2, Fin.last (n + 2)].ι ≫ τ →
        σ₀.app _ (horn.edge (n + 2) (Fin.last (n + 2))
          (Fin.castSucc (Fin.last (n + 1))) (Fin.last (n + 2))
          (Fin.le_last _) (by simp)) = f.edge →
        ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, Fin.last (n + 2)].ι ≫ σ = σ₀ ∧ σ ≫ p = τ :=
  ⟨fun hf _ σ₀ τ hcomm hf₀ ↦ hf.exists_lift_horn_last σ₀ hf₀ τ hcomm,
    fun H ↦ Edge.isCartesian_of_hornFilling_last f p fun n σ₀ τ hf₀ hcomm ↦ H n σ₀ τ hcomm hf₀⟩

end SpecialOuterHorn

/-! ### Equivalences in inner fibrations over quasicategories -/

section EquivalencesInnerFibration

/-- In the total space of an inner fibration `p : X ⟶ S` over a quasicategory `S`, every
equivalence `f` in `X` is `p`-coCartesian. -/
theorem Edge.IsEquivalence.isCoCartesian {X S : SSet.{u}} [Quasicategory S]
    {x y : X _⦋0⦌} {f : X.Edge x y} (hf : f.IsEquivalence) (p : X ⟶ S) [InnerFibration p] :
    f.IsCoCartesian p :=
  (Edge.isCoCartesian_iff_hornFilling_zero f p).2 fun _ _ _ hcomm hf₀ ↦ by
    let sq : CommSq _ _ p _ := ⟨hcomm⟩
    have := InnerFibration.hasLift_horn_zero p sq
      ((Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := f)
        (by rw [Edge.mk'_edge, hf₀])).2 hf)
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- In the total space of an inner fibration `p : X ⟶ S` over a quasicategory `S`, every
equivalence `f` in `X` is `p`-cartesian. -/
theorem Edge.IsEquivalence.isCartesian {X S : SSet.{u}} [Quasicategory S]
    {x y : X _⦋0⦌} {f : X.Edge x y} (hf : f.IsEquivalence) (p : X ⟶ S) [InnerFibration p] :
    f.IsCartesian p :=
  (Edge.isCoCartesian_opEquiv_iff f p).1
    (((Edge.isEquivalence_opEquiv_iff f).2 hf).isCoCartesian (opFunctor.map p))

/-- **Relative Special Final Outer Horn Lifting**: an inner fibration `p : X ⟶ S` over a
quasicategory `S` lifts every commutative square from `Λ[n + 2, Fin.last (n + 2)].ι` to `p` whose
final `(n + 1, n + 2)`-edge is an equivalence in `X`. -/
theorem InnerFibration.hornFilling_last_of_isEquivalence {X S : SSet.{u}} (p : X ⟶ S)
    [InnerFibration p] [Quasicategory S] {n : ℕ}
    {σ₀ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ X} {τ : Δ[n + 2] ⟶ S}
    (hcomm : σ₀ ≫ p = Λ[n + 2, Fin.last (n + 2)].ι ≫ τ)
    (h : (Edge.mk' (σ₀.app _ (horn.edge (n + 2) (Fin.last (n + 2))
      (Fin.castSucc (Fin.last (n + 1))) (Fin.last (n + 2))
      (Fin.le_last _) (by simp)))).IsEquivalence) :
    ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, Fin.last (n + 2)].ι ≫ σ = σ₀ ∧ σ ≫ p = τ :=
  (h.isCartesian p).exists_lift_horn_last σ₀ rfl τ hcomm

/-- For an inner fibration `p : X ⟶ S` over a quasicategory `S` and an edge `f` of `X` whose image
`f.map p` is an equivalence in `S`, `f` is `p`-cartesian if and only if `f` is an equivalence in
`X`. -/
theorem Edge.isCartesian_iff_isEquivalence_of_isEquivalence_map {X S : SSet.{u}}
    (p : X ⟶ S) [InnerFibration p] [Quasicategory S] {x y : X _⦋0⦌} {f : X.Edge x y}
    (he : (f.map p).IsEquivalence) : f.IsCartesian p ↔ f.IsEquivalence := by
  have : Quasicategory X := quasicategory_of_innerFibration p
  exact ⟨fun hf ↦ hf.isEquivalence_of_isEquivalence_map he, fun hf ↦ hf.isCartesian p⟩

/-- For an inner fibration `p : X ⟶ S` over a quasicategory `S` and an edge `f` of `X` whose image
`f.map p` is an equivalence in `S`, `f` is `p`-coCartesian if and only if `f` is an equivalence in
`X`. -/
theorem Edge.isCoCartesian_iff_isEquivalence_of_isEquivalence_map {X S : SSet.{u}}
    (p : X ⟶ S) [InnerFibration p] [Quasicategory S] {x y : X _⦋0⦌} {f : X.Edge x y}
    (he : (f.map p).IsEquivalence) : f.IsCoCartesian p ↔ f.IsEquivalence := by
  have : Quasicategory X := quasicategory_of_innerFibration p
  exact ⟨fun hf ↦ hf.isEquivalence_of_isEquivalence_map he, fun hf ↦ hf.isCoCartesian p⟩

/-- For an inner fibration `p : X ⟶ S` over a quasicategory `S` and an edge `f` of `X` whose image
`f.map p` is an equivalence in `S`, `f` is `p`-cartesian if and only if `f` is `p`-coCartesian. -/
theorem Edge.isCartesian_iff_isCoCartesian_of_isEquivalence_map {X S : SSet.{u}}
    (p : X ⟶ S) [InnerFibration p] [Quasicategory S] {x y : X _⦋0⦌} {f : X.Edge x y}
    (he : (f.map p).IsEquivalence) : f.IsCartesian p ↔ f.IsCoCartesian p :=
  (Edge.isCartesian_iff_isEquivalence_of_isEquivalence_map p he).trans
    (Edge.isCoCartesian_iff_isEquivalence_of_isEquivalence_map p he).symm

/-- **Three-Way Equivalence for Edges over Base Equivalences**: for an inner fibration `p : X ⟶ S`
over a quasicategory `S` and an edge `f` of `X` whose image `f.map p` is an equivalence in `S`,
being an equivalence in `X`, being `p`-cartesian, and being `p`-coCartesian are equivalent. -/
theorem Edge.isEquivalence_tfae_of_isEquivalence_map {X S : SSet.{u}}
    (p : X ⟶ S) [InnerFibration p] [Quasicategory S] {x y : X _⦋0⦌} {f : X.Edge x y}
    (he : (f.map p).IsEquivalence) :
    List.TFAE [f.IsEquivalence, f.IsCartesian p, f.IsCoCartesian p] := by
  tfae_have 2 ↔ 1 := Edge.isCartesian_iff_isEquivalence_of_isEquivalence_map p he
  tfae_have 3 ↔ 1 := Edge.isCoCartesian_iff_isEquivalence_of_isEquivalence_map p he
  tfae_finish

end EquivalencesInnerFibration

end SSet

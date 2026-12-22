module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

/-!
# External Orthogonal Direct Sums of Root Pairings, Bases, Cartan Matrices, and Weyl Groups

We construct the direct-sum bilinear pairing `LinearMap.prodPairing` over commutative semirings
(preserving `LinearMap.IsPerfPair` and `LinearMap.flip`) and the external orthogonal direct sum
`RootPairing.prod` of two root pairings over a commutative ring `R` with `2 ≠ 0`. We establish
block-diagonal pairings and Coxeter weights, componentwise reflections and coreflections,
permanence and reflection of `RootPairing.IsValuedIn`, `RootPairing.IsRootSystem`, and
`RootPairing.IsReduced`, reducibility on nontrivial carriers, direct-sum bases
`RootPairing.Base.prod` with block-diagonal Cartan matrices and determinant factorization, and the
Weyl group isomorphism
`RootPairing.weylGroupProdEquiv : P₁.weylGroup × P₂.weylGroup ≃* (P₁.prod P₂).weylGroup`.

## Main declarations

* `LinearMap.prodPairing`, `LinearMap.IsPerfPair.prodPairing`: direct-sum bilinear pairing and
  perfection on product modules.
* `RootPairing.prod`, `RootPairing.flip_prod`, `RootPairing.isValuedIn_prod_iff`,
  `RootPairing.rootSpan_prod`, `RootPairing.corootSpan_prod`, `RootPairing.isRootSystem_prod_iff`,
  `RootPairing.isReduced_prod_iff`, `RootPairing.not_isIrreducible_prod`: external orthogonal direct
  sum of root pairings, permanence laws, and reducibility on nontrivial weight spaces.
* `RootPairing.Base.prod`, `RootPairing.Base.prodSupportEquiv`,
  `RootPairing.Base.cartanMatrixIn_prod_reindex`, `RootPairing.Base.det_cartanMatrixIn_prod`,
  `RootPairing.Base.det_cartanMatrix_prod`: direct-sum bases and block-diagonal Cartan matrices.
* `RootPairing.Hom.prod`, `RootPairing.Equiv.prod`, `RootPairing.autProdHom`,
  `RootPairing.map_autProdHom_weylGroup_prod`, `RootPairing.weylGroupProdEquiv`: product morphisms,
  automorphism product embedding, and Weyl group isomorphism.
* `RootPairing.a1ProdRationalRootSystem`,
  `RootPairing.exists_nontrivial_isRootSystem_isReduced_not_isIrreducible`: nontrivial rational
  `A₁ ⊕ A₁` witness separating `IsRootSystem ∧ IsReduced ∧ IsCrystallographic` from
  `IsIrreducible`.
-/

public section

open Function Set Submodule

/-! ### Direct-sum bilinear pairings -/

namespace LinearMap

section CommSemiring

variable {R M₁ N₁ M₂ N₂ : Type*} [CommSemiring R]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid N₁] [Module R N₁]
  [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid N₂] [Module R N₂]

/-- The direct-sum `R`-bilinear pairing on `(M₁ × M₂) × (N₁ × N₂)` sending `(x₁, x₂)` and
`(y₁, y₂)` to `p₁ x₁ y₁ + p₂ x₂ y₂`. -/
def prodPairing (p₁ : M₁ →ₗ[R] N₁ →ₗ[R] R) (p₂ : M₂ →ₗ[R] N₂ →ₗ[R] R) :
    (M₁ × M₂) →ₗ[R] (N₁ × N₂) →ₗ[R] R :=
  p₁.compl₁₂ (LinearMap.fst R M₁ M₂) (LinearMap.fst R N₁ N₂) +
    p₂.compl₁₂ (LinearMap.snd R M₁ M₂) (LinearMap.snd R N₁ N₂)

/-- Definitional expansion of `LinearMap.prodPairing` in terms of coordinate projections. -/
lemma prodPairing_def (p₁ : M₁ →ₗ[R] N₁ →ₗ[R] R) (p₂ : M₂ →ₗ[R] N₂ →ₗ[R] R) :
    p₁.prodPairing p₂ =
      p₁.compl₁₂ (LinearMap.fst R M₁ M₂) (LinearMap.fst R N₁ N₂) +
        p₂.compl₁₂ (LinearMap.snd R M₁ M₂) (LinearMap.snd R N₁ N₂) := (rfl)

/-- Evaluating `p₁.prodPairing p₂` on `(x₁, x₂)` and `(y₁, y₂)` yields `p₁ x₁ y₁ + p₂ x₂ y₂`. -/
@[simp, grind =]
lemma prodPairing_apply (p₁ : M₁ →ₗ[R] N₁ →ₗ[R] R) (p₂ : M₂ →ₗ[R] N₂ →ₗ[R] R)
    (x : M₁ × M₂) (y : N₁ × N₂) :
    p₁.prodPairing p₂ x y = p₁ x.1 y.1 + p₂ x.2 y.2 := (rfl)

/-- Flipping a direct-sum bilinear pairing flips each summand pairing. -/
@[simp]
lemma flip_prodPairing (p₁ : M₁ →ₗ[R] N₁ →ₗ[R] R) (p₂ : M₂ →ₗ[R] N₂ →ₗ[R] R) :
    (p₁.prodPairing p₂).flip = p₁.flip.prodPairing p₂.flip := by ext <;> simp

private lemma prodPairing_eq_dualProdDualEquivDual_comp_prodMap
    (p₁ : M₁ →ₗ[R] N₁ →ₗ[R] R) (p₂ : M₂ →ₗ[R] N₂ →ₗ[R] R) :
    p₁.prodPairing p₂ =
      (Module.dualProdDualEquivDual R N₁ N₂).toLinearMap ∘ₗ p₁.prodMap p₂ := by ext <;> simp

/-- The direct sum of two perfect `R`-bilinear pairings is a perfect `R`-bilinear pairing. -/
instance IsPerfPair.prodPairing {p₁ : M₁ →ₗ[R] N₁ →ₗ[R] R} {p₂ : M₂ →ₗ[R] N₂ →ₗ[R] R}
    [p₁.IsPerfPair] [p₂.IsPerfPair] : (p₁.prodPairing p₂).IsPerfPair where
  bijective_left := by
    rw [prodPairing_eq_dualProdDualEquivDual_comp_prodMap, coe_comp, coe_prodMap]
    exact (LinearEquiv.bijective _).comp
      ((IsPerfPair.bijective_left p₁).prodMap (IsPerfPair.bijective_left p₂))
  bijective_right := by
    rw [flip_prodPairing, prodPairing_eq_dualProdDualEquivDual_comp_prodMap, coe_comp, coe_prodMap]
    exact (LinearEquiv.bijective _).comp
      ((IsPerfPair.bijective_right p₁).prodMap (IsPerfPair.bijective_right p₂))

end CommSemiring

end LinearMap

/-! ### External orthogonal direct sum of root pairings -/

namespace RootPairing

private lemma sumElim_inl_inr_injective {α₁ α₂ β₁ β₂ : Type*} [Zero β₁] [Zero β₂]
    {f₁ : α₁ ↪ β₁} {f₂ : α₂ ↪ β₂} (hf₁ : ∀ i₁, f₁ i₁ ≠ 0) (hf₂ : ∀ i₂, f₂ i₂ ≠ 0) :
    Injective (Sum.elim (fun i₁ ↦ (f₁ i₁, (0 : β₂))) (fun i₂ ↦ ((0 : β₁), f₂ i₂))) := by
  rintro (i₁ | i₂) (j₁ | j₂) h
  · exact congrArg Sum.inl (f₁.injective (congrArg Prod.fst h))
  · exact absurd (congrArg Prod.fst h) (hf₁ i₁)
  · exact absurd (congrArg Prod.snd h) (hf₂ i₂)
  · exact congrArg Sum.inr (f₂.injective (congrArg Prod.snd h))

private lemma not_linearIndependent_pair_map {R β γ : Type*} [CommRing R]
    [AddCommGroup β] [Module R β] [AddCommGroup γ] [Module R γ]
    (f : γ →ₗ[R] β) {x y : γ} (h : ¬ LinearIndependent R ![x, y]) :
    ¬ LinearIndependent R ![f x, f y] := by
  rw [LinearIndependent.pair_iff] at h ⊢; push Not at h ⊢
  obtain ⟨s, t, hst, hne⟩ := h
  exact ⟨s, t, by simpa using congrArg f hst, hne⟩

section Prod

variable {ι₁ ι₂ R M₁ N₁ M₂ N₂ : Type*} [CommRing R] [NeZero (2 : R)]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₁] [Module R N₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  (P₁ : RootPairing ι₁ R M₁ N₁) (P₂ : RootPairing ι₂ R M₂ N₂)

/-- The external orthogonal direct sum of two root pairings `P₁` and `P₂` over a commutative ring
`R` with `2 ≠ 0`, indexed by `ι₁ ⊕ ι₂` on `(M₁ × M₂, N₁ × N₂)`. -/
noncomputable def prod : RootPairing (ι₁ ⊕ ι₂) R (M₁ × M₂) (N₁ × N₂) where
  toLinearMap := P₁.toLinearMap.prodPairing P₂.toLinearMap
  root := ⟨Sum.elim (fun i₁ ↦ (P₁.root i₁, 0)) (fun i₂ ↦ (0, P₂.root i₂)),
    sumElim_inl_inr_injective (fun i₁ ↦ P₁.ne_zero i₁) (fun i₂ ↦ P₂.ne_zero i₂)⟩
  coroot := ⟨Sum.elim (fun i₁ ↦ (P₁.coroot i₁, 0)) (fun i₂ ↦ (0, P₂.coroot i₂)),
    sumElim_inl_inr_injective (fun i₁ ↦ P₁.ne_zero' i₁) (fun i₂ ↦ P₂.ne_zero' i₂)⟩
  root_coroot_two := by rintro (i₁ | i₂) <;> simp [Function.Embedding.coeFn_mk]
  reflectionPerm := Sum.elim
    (fun i₁ ↦ Equiv.sumCongr (P₁.reflectionPerm i₁) (Equiv.refl ι₂))
    (fun i₂ ↦ Equiv.sumCongr (Equiv.refl ι₁) (P₂.reflectionPerm i₂))
  reflectionPerm_root := by
    rintro (i₁ | i₂) (j₁ | j₂)
    · exact Prod.ext (by simpa [Function.Embedding.coeFn_mk] using P₁.reflectionPerm_root i₁ j₁)
        (by simp [Function.Embedding.coeFn_mk])
    · ext <;> simp [Function.Embedding.coeFn_mk]
    · ext <;> simp [Function.Embedding.coeFn_mk]
    · exact Prod.ext (by simp [Function.Embedding.coeFn_mk])
        (by simpa [Function.Embedding.coeFn_mk] using P₂.reflectionPerm_root i₂ j₂)
  reflectionPerm_coroot := by
    rintro (i₁ | i₂) (j₁ | j₂)
    · exact Prod.ext (by simpa [Function.Embedding.coeFn_mk] using P₁.reflectionPerm_coroot i₁ j₁)
        (by simp [Function.Embedding.coeFn_mk])
    · ext <;> simp [Function.Embedding.coeFn_mk]
    · ext <;> simp [Function.Embedding.coeFn_mk]
    · exact Prod.ext (by simp [Function.Embedding.coeFn_mk])
        (by simpa [Function.Embedding.coeFn_mk] using P₂.reflectionPerm_coroot i₂ j₂)

/-- The underlying bilinear pairing of `P₁.prod P₂` is `P₁.toLinearMap.prodPairing P₂.toLinearMap`.
-/
@[simp, grind =] lemma prod_toLinearMap :
    (P₁.prod P₂).toLinearMap = P₁.toLinearMap.prodPairing P₂.toLinearMap := (rfl)

/-- Left-summand roots of `P₁.prod P₂` embed into `M₁ × M₂` as `(P₁.root i₁, 0)`. -/
@[simp, grind =] lemma prod_root_inl (i₁ : ι₁) :
    (P₁.prod P₂).root (Sum.inl i₁) = (P₁.root i₁, 0) := (rfl)

/-- Right-summand roots of `P₁.prod P₂` embed into `M₁ × M₂` as `(0, P₂.root i₂)`. -/
@[simp, grind =] lemma prod_root_inr (i₂ : ι₂) :
    (P₁.prod P₂).root (Sum.inr i₂) = (0, P₂.root i₂) := (rfl)

/-- Left-summand coroots of `P₁.prod P₂` embed into `N₁ × N₂` as `(P₁.coroot i₁, 0)`. -/
@[simp, grind =] lemma prod_coroot_inl (i₁ : ι₁) :
    (P₁.prod P₂).coroot (Sum.inl i₁) = (P₁.coroot i₁, 0) := (rfl)

/-- Right-summand coroots of `P₁.prod P₂` embed into `N₁ × N₂` as `(0, P₂.coroot i₂)`. -/
@[simp, grind =] lemma prod_coroot_inr (i₂ : ι₂) :
    (P₁.prod P₂).coroot (Sum.inr i₂) = (0, P₂.coroot i₂) := (rfl)

/-- Reflection permutations at left-summand roots act on `ι₁` via `P₁.reflectionPerm` and fix `ι₂`.
-/
@[simp, grind =] lemma prod_reflectionPerm_inl (i₁ : ι₁) :
    (P₁.prod P₂).reflectionPerm (Sum.inl i₁) =
      Equiv.sumCongr (P₁.reflectionPerm i₁) (Equiv.refl ι₂) := (rfl)

/-- Reflection permutations at right-summand roots fix `ι₁` and act on `ι₂` via `P₂.reflectionPerm`.
-/
@[simp, grind =] lemma prod_reflectionPerm_inr (i₂ : ι₂) :
    (P₁.prod P₂).reflectionPerm (Sum.inr i₂) =
      Equiv.sumCongr (Equiv.refl ι₁) (P₂.reflectionPerm i₂) := (rfl)

/-- Flipping an external orthogonal direct sum of root pairings flips both summands. -/
@[simp, grind =]
lemma flip_prod : (P₁.prod P₂).flip = P₁.flip.prod P₂.flip := by cases P₁; cases P₂; rfl

/-! ### Block-diagonal pairings, orthogonality, Coxeter weights, and reflections -/

/-- Pairing two left-summand indices in `P₁.prod P₂` recovers their pairing in `P₁`. -/
@[simp, grind =] lemma prod_pairing_inl_inl (i₁ j₁ : ι₁) :
    (P₁.prod P₂).pairing (Sum.inl i₁) (Sum.inl j₁) = P₁.pairing i₁ j₁ := by
  rw [← root_coroot_eq_pairing]; simp

/-- Pairing two right-summand indices in `P₁.prod P₂` recovers their pairing in `P₂`. -/
@[simp, grind =] lemma prod_pairing_inr_inr (i₂ j₂ : ι₂) :
    (P₁.prod P₂).pairing (Sum.inr i₂) (Sum.inr j₂) = P₂.pairing i₂ j₂ := by
  rw [← root_coroot_eq_pairing]; simp

/-- Left-summand roots pair to zero with right-summand coroots in `P₁.prod P₂`. -/
@[simp, grind =] lemma prod_pairing_inl_inr (i₁ : ι₁) (j₂ : ι₂) :
    (P₁.prod P₂).pairing (Sum.inl i₁) (Sum.inr j₂) = 0 := by
  rw [← root_coroot_eq_pairing]; simp

/-- Right-summand roots pair to zero with left-summand coroots in `P₁.prod P₂`. -/
@[simp, grind =] lemma prod_pairing_inr_inl (i₂ : ι₂) (j₁ : ι₁) :
    (P₁.prod P₂).pairing (Sum.inr i₂) (Sum.inl j₁) = 0 := by
  rw [← root_coroot_eq_pairing]; simp

/-- Every left-summand root index and right-summand root index are mutually orthogonal in
`P₁.prod P₂`. -/
lemma isOrthogonal_prod_inl_inr (i₁ : ι₁) (j₂ : ι₂) :
    (P₁.prod P₂).IsOrthogonal (Sum.inl i₁) (Sum.inr j₂) :=
  ⟨prod_pairing_inl_inr P₁ P₂ i₁ j₂, prod_pairing_inr_inl P₁ P₂ j₂ i₁⟩

/-- Every right-summand root index and left-summand root index are mutually orthogonal in
`P₁.prod P₂`. -/
lemma isOrthogonal_prod_inr_inl (i₂ : ι₂) (j₁ : ι₁) :
    (P₁.prod P₂).IsOrthogonal (Sum.inr i₂) (Sum.inl j₁) :=
  (isOrthogonal_prod_inl_inr P₁ P₂ j₁ i₂).symm

/-- Coxeter weights on the left summand of `P₁.prod P₂` agree with those of `P₁`. -/
@[simp, grind =] lemma prod_coxeterWeight_inl_inl (i₁ j₁ : ι₁) :
    (P₁.prod P₂).coxeterWeight (Sum.inl i₁) (Sum.inl j₁) = P₁.coxeterWeight i₁ j₁ := by
  simp [coxeterWeight]

/-- Coxeter weights on the right summand of `P₁.prod P₂` agree with those of `P₂`. -/
@[simp, grind =] lemma prod_coxeterWeight_inr_inr (i₂ j₂ : ι₂) :
    (P₁.prod P₂).coxeterWeight (Sum.inr i₂) (Sum.inr j₂) = P₂.coxeterWeight i₂ j₂ := by
  simp [coxeterWeight]

/-- Cross-summand Coxeter weights vanish on `P₁.prod P₂`. -/
@[simp, grind =] lemma prod_coxeterWeight_inl_inr (i₁ : ι₁) (j₂ : ι₂) :
    (P₁.prod P₂).coxeterWeight (Sum.inl i₁) (Sum.inr j₂) = 0 := by simp [coxeterWeight]

/-- Cross-summand Coxeter weights vanish on `P₁.prod P₂`. -/
@[simp, grind =] lemma prod_coxeterWeight_inr_inl (i₂ : ι₂) (j₁ : ι₁) :
    (P₁.prod P₂).coxeterWeight (Sum.inr i₂) (Sum.inl j₁) = 0 := by simp [coxeterWeight]

/-- Reflections at left-summand roots act on the first factor and fix the second factor. -/
@[simp, grind =] lemma prod_reflection_inl_apply (i₁ : ι₁) (x : M₁ × M₂) :
    (P₁.prod P₂).reflection (Sum.inl i₁) x = (P₁.reflection i₁ x.1, x.2) := by
  ext <;> simp [reflection_apply]

/-- Reflections at right-summand roots fix the first factor and act on the second factor. -/
@[simp, grind =] lemma prod_reflection_inr_apply (i₂ : ι₂) (x : M₁ × M₂) :
    (P₁.prod P₂).reflection (Sum.inr i₂) x = (x.1, P₂.reflection i₂ x.2) := by
  ext <;> simp [reflection_apply]

/-- Coreflections at left-summand coroots act on the first factor and fix the second factor. -/
@[simp, grind =] lemma prod_coreflection_inl_apply (i₁ : ι₁) (y : N₁ × N₂) :
    (P₁.prod P₂).coreflection (Sum.inl i₁) y = (P₁.coreflection i₁ y.1, y.2) := by
  ext <;> simp [coreflection_apply, root']

/-- Coreflections at right-summand coroots fix the first factor and act on the second factor. -/
@[simp, grind =] lemma prod_coreflection_inr_apply (i₂ : ι₂) (y : N₁ × N₂) :
    (P₁.prod P₂).coreflection (Sum.inr i₂) y = (y.1, P₂.coreflection i₂ y.2) := by
  ext <;> simp [coreflection_apply, root']

/-! ### Structural permanence: subring values, spans, root systems, reducedness, reducibility -/

/-- `P₁.prod P₂` takes values in a commutative `S`-algebra subring if and only if both `P₁` and
`P₂` take values in `S` (in particular covering `IsCrystallographic` for `S = ℤ`). -/
@[simp] lemma isValuedIn_prod_iff (S : Type*) [CommRing S] [Algebra S R] :
    (P₁.prod P₂).IsValuedIn S ↔ P₁.IsValuedIn S ∧ P₂.IsValuedIn S := by
  refine ⟨fun h ↦ ⟨⟨fun i₁ j₁ ↦ ?_⟩, ⟨fun i₂ j₂ ↦ ?_⟩⟩, fun ⟨h₁, h₂⟩ ↦ ⟨?_⟩⟩
  · simpa using h.exists_value (Sum.inl i₁) (Sum.inl j₁)
  · simpa using h.exists_value (Sum.inr i₂) (Sum.inr j₂)
  · rintro (i₁ | i₂) (j₁ | j₂)
    · simpa using h₁.exists_value i₁ j₁
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · simpa using h₂.exists_value i₂ j₂

/-- If `P₁` and `P₂` take values in `S`, then so does `P₁.prod P₂`. -/
instance instIsValuedInProd (S : Type*) [CommRing S] [Algebra S R]
    [IsValuedIn P₁ S] [IsValuedIn P₂ S] : (P₁.prod P₂).IsValuedIn S :=
  (isValuedIn_prod_iff P₁ P₂ S).mpr ⟨inferInstance, inferInstance⟩

/-- Left-block `S`-valued pairings of `P₁.prod P₂` agree with those of `P₁`. -/
@[simp, grind =] lemma prod_pairingIn_inl_inl (S : Type*) [CommRing S] [Algebra S R]
    [FaithfulSMul S R] [IsValuedIn P₁ S] [IsValuedIn P₂ S] (i₁ j₁ : ι₁) :
    (P₁.prod P₂).pairingIn S (Sum.inl i₁) (Sum.inl j₁) = P₁.pairingIn S i₁ j₁ :=
  FaithfulSMul.algebraMap_injective S R <| by simp

/-- Right-block `S`-valued pairings of `P₁.prod P₂` agree with those of `P₂`. -/
@[simp, grind =] lemma prod_pairingIn_inr_inr (S : Type*) [CommRing S] [Algebra S R]
    [FaithfulSMul S R] [IsValuedIn P₁ S] [IsValuedIn P₂ S] (i₂ j₂ : ι₂) :
    (P₁.prod P₂).pairingIn S (Sum.inr i₂) (Sum.inr j₂) = P₂.pairingIn S i₂ j₂ :=
  FaithfulSMul.algebraMap_injective S R <| by simp

/-- Upper-right cross-summand `S`-valued pairings of `P₁.prod P₂` vanish. -/
@[simp, grind =] lemma prod_pairingIn_inl_inr (S : Type*) [CommRing S] [Algebra S R]
    [FaithfulSMul S R] [IsValuedIn P₁ S] [IsValuedIn P₂ S] (i₁ : ι₁) (j₂ : ι₂) :
    (P₁.prod P₂).pairingIn S (Sum.inl i₁) (Sum.inr j₂) = 0 :=
  FaithfulSMul.algebraMap_injective S R <| by simp

/-- Lower-left cross-summand `S`-valued pairings of `P₁.prod P₂` vanish. -/
@[simp, grind =] lemma prod_pairingIn_inr_inl (S : Type*) [CommRing S] [Algebra S R]
    [FaithfulSMul S R] [IsValuedIn P₁ S] [IsValuedIn P₂ S] (i₂ : ι₂) (j₁ : ι₁) :
    (P₁.prod P₂).pairingIn S (Sum.inr i₂) (Sum.inl j₁) = 0 :=
  FaithfulSMul.algebraMap_injective S R <| by simp

/-- The `S`-linear root span of `P₁.prod P₂` is the product of the `S`-linear root spans of `P₁`
and `P₂`. -/
@[simp] lemma rootSpan_prod (S : Type*) [CommRing S] [Module S M₁] [Module S M₂] :
    (P₁.prod P₂).rootSpan S = (P₁.rootSpan S).prod (P₂.rootSpan S) := by
  apply le_antisymm
  · rw [rootSpan, span_le]
    rintro _ ⟨i₁ | i₂, rfl⟩
    · exact ⟨subset_span (mem_range_self i₁), zero_mem _⟩
    · exact ⟨zero_mem _, subset_span (mem_range_self i₂)⟩
  · rw [Submodule.prod_le_iff]
    refine ⟨?_, ?_⟩
    · rw [rootSpan, map_span, span_le]
      rintro _ ⟨_, ⟨i₁, rfl⟩, rfl⟩; exact subset_span ⟨Sum.inl i₁, rfl⟩
    · rw [rootSpan, map_span, span_le]
      rintro _ ⟨_, ⟨i₂, rfl⟩, rfl⟩; exact subset_span ⟨Sum.inr i₂, rfl⟩

/-- The `S`-linear coroot span of `P₁.prod P₂` is the product of the `S`-linear coroot spans of
`P₁` and `P₂`. -/
@[simp] lemma corootSpan_prod (S : Type*) [CommRing S] [Module S N₁] [Module S N₂] :
    (P₁.prod P₂).corootSpan S = (P₁.corootSpan S).prod (P₂.corootSpan S) :=
  rootSpan_prod P₁.flip P₂.flip S

/-- `P₁.prod P₂` is a root system if and only if both `P₁` and `P₂` are root systems. -/
@[simp] lemma isRootSystem_prod_iff :
    (P₁.prod P₂).IsRootSystem ↔ P₁.IsRootSystem ∧ P₂.IsRootSystem := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ⟨?_, ?_⟩⟩
  · have hr : (P₁.rootSpan R).prod (P₂.rootSpan R) = ⊤ :=
      (rootSpan_prod P₁ P₂ R).symm.trans h.span_root_eq_top
    have hc : (P₁.corootSpan R).prod (P₂.corootSpan R) = ⊤ :=
      (corootSpan_prod P₁ P₂ R).symm.trans h.span_coroot_eq_top
    rw [Submodule.prod_eq_top_iff] at hr hc
    exact ⟨⟨hr.1, hc.1⟩, ⟨hr.2, hc.2⟩⟩
  · change (P₁.prod P₂).rootSpan R = ⊤
    rw [rootSpan_prod, Submodule.prod_eq_top_iff]
    exact ⟨h₁.span_root_eq_top, h₂.span_root_eq_top⟩
  · change (P₁.prod P₂).corootSpan R = ⊤
    rw [corootSpan_prod, Submodule.prod_eq_top_iff]
    exact ⟨h₁.span_coroot_eq_top, h₂.span_coroot_eq_top⟩

/-- The external orthogonal direct sum of two root systems is a root system. -/
instance instIsRootSystemProd [IsRootSystem P₁] [IsRootSystem P₂] :
    (P₁.prod P₂).IsRootSystem :=
  (isRootSystem_prod_iff P₁ P₂).mpr ⟨inferInstance, inferInstance⟩

/-- If `P₁.prod P₂` is reduced over a commutative ring `R` with `2 ≠ 0`, then `P₁` is reduced. -/
lemma isReduced_left_of_prod [(P₁.prod P₂).IsReduced] : P₁.IsReduced :=
  ⟨fun i j h ↦ (IsReduced.eq_or_eq_neg (P := P₁.prod P₂) (Sum.inl i) (Sum.inl j)
    (not_linearIndependent_pair_map (.inl R M₁ M₂) h)).imp (congrArg Prod.fst) (congrArg Prod.fst)⟩

/-- If `P₁.prod P₂` is reduced over a commutative ring `R` with `2 ≠ 0`, then `P₂` is reduced. -/
lemma isReduced_right_of_prod [(P₁.prod P₂).IsReduced] : P₂.IsReduced :=
  ⟨fun i j h ↦ (IsReduced.eq_or_eq_neg (P := P₁.prod P₂) (Sum.inr i) (Sum.inr j)
    (not_linearIndependent_pair_map (.inr R M₁ M₂) h)).imp (congrArg Prod.snd) (congrArg Prod.snd)⟩

/-- Over an integral domain `R` with `2 ≠ 0`, the external orthogonal direct sum of two reduced
root pairings is reduced. -/
instance instIsReducedProd [IsDomain R] [IsReduced P₁] [IsReduced P₂] :
    (P₁.prod P₂).IsReduced := by
  have : Module.IsReflexive R M₁ := .of_isPerfPair P₁.toLinearMap
  have : Module.IsReflexive R M₂ := .of_isPerfPair P₂.toLinearMap
  refine ⟨fun i j h ↦ ?_⟩
  rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂
  · rcases IsReduced.eq_or_eq_neg (P := P₁) i₁ j₁
      (not_linearIndependent_pair_map (.fst R M₁ M₂) h) with heq | hneg
    · exact .inl (by simp [heq])
    · exact .inr (by simp [hneg])
  · exfalso
    exact h <| LinearIndependent.pair_iff.mpr fun s t hst ↦
      ⟨(smul_eq_zero.mp (by simpa using congrArg Prod.fst hst)).resolve_right (P₁.ne_zero i₁),
        (smul_eq_zero.mp (by simpa using congrArg Prod.snd hst)).resolve_right (P₂.ne_zero j₂)⟩
  · exfalso
    exact h <| LinearIndependent.pair_iff.mpr fun s t hst ↦
      ⟨(smul_eq_zero.mp (by simpa using congrArg Prod.snd hst)).resolve_right (P₂.ne_zero i₂),
        (smul_eq_zero.mp (by simpa using congrArg Prod.fst hst)).resolve_right (P₁.ne_zero j₁)⟩
  · rcases IsReduced.eq_or_eq_neg (P := P₂) i₂ j₂
      (not_linearIndependent_pair_map (.snd R M₁ M₂) h) with heq | hneg
    · exact .inl (by simp [heq])
    · exact .inr (by simp [hneg])

/-- Over an integral domain `R` with `2 ≠ 0`, `P₁.prod P₂` is reduced if and only if both `P₁` and
`P₂` are reduced. -/
@[simp] lemma isReduced_prod_iff [IsDomain R] :
    (P₁.prod P₂).IsReduced ↔ P₁.IsReduced ∧ P₂.IsReduced :=
  ⟨fun _ ↦ ⟨isReduced_left_of_prod P₁ P₂, isReduced_right_of_prod P₁ P₂⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- The first coordinate submodule `M₁ × {0}` is invariant under every reflection of
`P₁.prod P₂`. -/
lemma top_prod_bot_mem_invtRootSubmodule :
    (⊤ : Submodule R M₁).prod (⊥ : Submodule R M₂) ∈ (P₁.prod P₂).invtRootSubmodule := by
  rw [mem_invtRootSubmodule_iff]
  rintro (i₁ | i₂) <;> rw [Module.End.mem_invtSubmodule] <;> rintro ⟨x₁, x₂⟩ hx
  · have hx₂ : x₂ = 0 := by simpa using hx.2
    simp [hx₂]
  · have hx₂ : x₂ = 0 := by simpa using hx.2
    simp [hx₂]

/-- The second coordinate submodule `{0} × M₂` is invariant under every reflection of
`P₁.prod P₂`. -/
lemma bot_prod_top_mem_invtRootSubmodule :
    (⊥ : Submodule R M₁).prod (⊤ : Submodule R M₂) ∈ (P₁.prod P₂).invtRootSubmodule := by
  rw [mem_invtRootSubmodule_iff]
  rintro (i₁ | i₂) <;> rw [Module.End.mem_invtSubmodule] <;> rintro ⟨x₁, x₂⟩ hx
  · have hx₁ : x₁ = 0 := by simpa using hx.1
    simp [hx₁]
  · have hx₁ : x₁ = 0 := by simpa using hx.1
    simp [hx₁]

/-- Whenever both weight modules `M₁` and `M₂` are nontrivial, the orthogonal direct sum
`P₁.prod P₂` is not irreducible. -/
lemma not_isIrreducible_prod [Nontrivial M₁] [Nontrivial M₂] :
    ¬ (P₁.prod P₂).IsIrreducible := by
  intro h
  have hinv := (P₁.prod P₂).mem_invtRootSubmodule_iff.mp (top_prod_bot_mem_invtRootSubmodule P₁ P₂)
  have hne_bot : (⊤ : Submodule R M₁).prod (⊥ : Submodule R M₂) ≠ ⊥ := by
    simp [Submodule.prod_eq_bot_iff, bot_ne_top.symm]
  have htop := IsIrreducible.eq_top_of_invtSubmodule_reflection _ hinv hne_bot
  rw [Submodule.prod_eq_top_iff] at htop
  exact bot_ne_top htop.2

end Prod

/-! ### Direct-sum bases and block-diagonal Cartan matrices -/

namespace Base

private def disjSumEquiv {α₁ α₂ : Type*} (s₁ : Finset α₁) (s₂ : Finset α₂) :
    s₁ ⊕ s₂ ≃ (s₁.disjSum s₂ : Finset (α₁ ⊕ α₂)) where
  toFun := Sum.elim (fun i₁ ↦ ⟨Sum.inl i₁.val, Finset.inl_mem_disjSum.mpr i₁.property⟩)
    (fun i₂ ↦ ⟨Sum.inr i₂.val, Finset.inr_mem_disjSum.mpr i₂.property⟩)
  invFun x := match x.val, x.property with
    | Sum.inl i₁, h => Sum.inl ⟨i₁, Finset.inl_mem_disjSum.mp h⟩
    | Sum.inr i₂, h => Sum.inr ⟨i₂, Finset.inr_mem_disjSum.mp h⟩
  left_inv := by rintro (⟨i₁, _⟩ | ⟨i₂, _⟩) <;> rfl
  right_inv := by rintro ⟨i₁ | i₂, _⟩ <;> rfl

private lemma linearIndepOn_disjSum {R α₁ α₂ β₁ β₂ : Type*} [CommRing R]
    [AddCommGroup β₁] [Module R β₁] [AddCommGroup β₂] [Module R β₂]
    {v : α₁ ⊕ α₂ → β₁ × β₂} {f₁ : α₁ → β₁} {f₂ : α₂ → β₂}
    (hv₁ : ∀ i₁, v (Sum.inl i₁) = (f₁ i₁, 0)) (hv₂ : ∀ i₂, v (Sum.inr i₂) = (0, f₂ i₂))
    {s₁ : Finset α₁} {s₂ : Finset α₂}
    (h₁ : LinearIndepOn R f₁ s₁) (h₂ : LinearIndepOn R f₂ s₂) :
    LinearIndepOn R v (s₁.disjSum s₂) := by
  let e := disjSumEquiv s₁ s₂
  rw [LinearIndepOn, ← linearIndependent_equiv e, linearIndependent_sum]
  have hc₁ : ((fun x : (s₁.disjSum s₂ : Set (α₁ ⊕ α₂)) ↦ v x) ∘ e) ∘ Sum.inl =
      (LinearMap.inl R β₁ β₂) ∘ (fun i₁ : s₁ ↦ f₁ i₁) := by
    ext ⟨i₁, hi₁⟩ <;> simp [e, disjSumEquiv, hv₁]
  have hc₂ : ((fun x : (s₁.disjSum s₂ : Set (α₁ ⊕ α₂)) ↦ v x) ∘ e) ∘ Sum.inr =
      (LinearMap.inr R β₁ β₂) ∘ (fun i₂ : s₂ ↦ f₂ i₂) := by
    ext ⟨i₂, hi₂⟩ <;> simp [e, disjSumEquiv, hv₂]
  rw [hc₁, hc₂]
  refine ⟨h₁.map_injOn _ LinearMap.inl_injective.injOn,
    h₂.map_injOn _ LinearMap.inr_injective.injOn, ?_⟩
  rw [disjoint_iff_inf_le]
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hx0 : (x, y) ∈ LinearMap.range (LinearMap.inl R β₁ β₂) :=
    span_le.mpr (by rintro _ ⟨k, rfl⟩; exact ⟨f₁ k, rfl⟩) hx
  have hy0 : (x, y) ∈ LinearMap.range (LinearMap.inr R β₁ β₂) :=
    span_le.mpr (by rintro _ ⟨k, rfl⟩; exact ⟨f₂ k, rfl⟩) hy
  obtain ⟨_, hu⟩ := hx0; obtain ⟨_, hw⟩ := hy0
  exact (mem_bot (R := R)).mpr (Prod.ext (congrArg Prod.fst hw).symm (congrArg Prod.snd hu).symm)

private lemma mem_closure_disjSum_map {α γ β δ : Type*} [AddCommMonoid β] [AddCommMonoid δ]
    (φ : β →+ δ) (ι : α → γ) {v : γ → δ} {f : α → β} {s : Set α} {u : Set γ}
    (hι : MapsTo ι s u) (hv : ∀ i, v (ι i) = φ (f i)) {x : β}
    (hx : x ∈ AddSubmonoid.closure (f '' s)) :
    φ x ∈ AddSubmonoid.closure (v '' u) := by
  have himg : φ '' (f '' s) ⊆ v '' u := by
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨ι i, hι hi, hv i⟩
  exact AddSubmonoid.closure_mono himg <| (AddMonoidHom.map_mclosure φ (f '' s)).symm ▸ ⟨x, hx, rfl⟩

private lemma mem_or_neg_mem_closure_map {α γ β δ : Type*} [AddCommGroup β] [AddCommGroup δ]
    (φ : β →+ δ) (ι : α → γ) {v : γ → δ} {f : α → β} {s : Set α} {u : Set γ}
    (hι : MapsTo ι s u) (hv : ∀ i, v (ι i) = φ (f i)) {i : α}
    (h : f i ∈ AddSubmonoid.closure (f '' s) ∨ -f i ∈ AddSubmonoid.closure (f '' s)) :
    v (ι i) ∈ AddSubmonoid.closure (v '' u) ∨ -v (ι i) ∈ AddSubmonoid.closure (v '' u) := by
  rw [hv i, ← map_neg]
  exact h.imp (mem_closure_disjSum_map φ ι hι hv) (mem_closure_disjSum_map φ ι hι hv)

section BaseProd

variable {ι₁ ι₂ R M₁ N₁ M₂ N₂ : Type*} [CommRing R] [NeZero (2 : R)]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₁] [Module R N₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P₁ : RootPairing ι₁ R M₁ N₁} {P₂ : RootPairing ι₂ R M₂ N₂}

/-- The direct-sum base `b₁.prod b₂` of `P₁.prod P₂`, supported on the disjoint union
`b₁.support.disjSum b₂.support`. -/
noncomputable def prod (b₁ : P₁.Base) (b₂ : P₂.Base) : (P₁.prod P₂).Base where
  support := b₁.support.disjSum b₂.support
  linearIndepOn_root := linearIndepOn_disjSum (prod_root_inl P₁ P₂) (prod_root_inr P₁ P₂)
    b₁.linearIndepOn_root b₂.linearIndepOn_root
  linearIndepOn_coroot := linearIndepOn_disjSum (prod_coroot_inl P₁ P₂) (prod_coroot_inr P₁ P₂)
    b₁.linearIndepOn_coroot b₂.linearIndepOn_coroot
  root_mem_or_neg_mem := by
    rintro (i₁ | i₂)
    · exact mem_or_neg_mem_closure_map (.inl M₁ M₂) Sum.inl
        (fun _ h ↦ Finset.inl_mem_disjSum.mpr h) (prod_root_inl P₁ P₂) (b₁.root_mem_or_neg_mem i₁)
    · exact mem_or_neg_mem_closure_map (.inr M₁ M₂) Sum.inr
        (fun _ h ↦ Finset.inr_mem_disjSum.mpr h) (prod_root_inr P₁ P₂) (b₂.root_mem_or_neg_mem i₂)
  coroot_mem_or_neg_mem := by
    rintro (i₁ | i₂)
    · exact mem_or_neg_mem_closure_map (.inl N₁ N₂) Sum.inl
        (fun _ h ↦ Finset.inl_mem_disjSum.mpr h) (prod_coroot_inl P₁ P₂)
        (b₁.coroot_mem_or_neg_mem i₁)
    · exact mem_or_neg_mem_closure_map (.inr N₁ N₂) Sum.inr
        (fun _ h ↦ Finset.inr_mem_disjSum.mpr h) (prod_coroot_inr P₁ P₂)
        (b₂.coroot_mem_or_neg_mem i₂)

/-- The support of `b₁.prod b₂` is `b₁.support.disjSum b₂.support`. -/
@[simp, grind =] lemma support_prod (b₁ : P₁.Base) (b₂ : P₂.Base) :
    (b₁.prod b₂).support = b₁.support.disjSum b₂.support := (rfl)

/-- Flipping `b₁.prod b₂` agrees with `b₁.flip.prod b₂.flip` along `RootPairing.flip_prod`. -/
@[simp] lemma flip_prod (b₁ : P₁.Base) (b₂ : P₂.Base) :
    (flip_prod P₁ P₂ ▸ (b₁.prod b₂).flip : (P₁.flip.prod P₂.flip).Base) =
      b₁.flip.prod b₂.flip := by cases P₁; cases P₂; rfl

/-- Canonical bijection between `b₁.support ⊕ b₂.support` and `(b₁.prod b₂).support`. -/
def prodSupportEquiv (b₁ : P₁.Base) (b₂ : P₂.Base) :
    b₁.support ⊕ b₂.support ≃ (b₁.prod b₂).support :=
  disjSumEquiv b₁.support b₂.support

/-- Coercing `b₁.prodSupportEquiv b₂ (Sum.inl i₁)` to `ι₁ ⊕ ι₂` yields `Sum.inl i₁`. -/
@[simp, grind =] lemma coe_prodSupportEquiv_inl (b₁ : P₁.Base) (b₂ : P₂.Base) (i₁ : b₁.support) :
    ((b₁.prodSupportEquiv b₂ (Sum.inl i₁)) : ι₁ ⊕ ι₂) = Sum.inl (i₁ : ι₁) := (rfl)

/-- Coercing `b₁.prodSupportEquiv b₂ (Sum.inr i₂)` to `ι₁ ⊕ ι₂` yields `Sum.inr i₂`. -/
@[simp, grind =] lemma coe_prodSupportEquiv_inr (b₁ : P₁.Base) (b₂ : P₂.Base) (i₂ : b₂.support) :
    ((b₁.prodSupportEquiv b₂ (Sum.inr i₂)) : ι₁ ⊕ ι₂) = Sum.inr (i₂ : ι₂) := (rfl)

/-- The inverse of `b₁.prodSupportEquiv b₂` sends a left-summand simple root to `Sum.inl`. -/
@[simp, grind =] lemma prodSupportEquiv_symm_inl (b₁ : P₁.Base) (b₂ : P₂.Base) (i₁ : ι₁)
    (hi₁ : Sum.inl i₁ ∈ (b₁.prod b₂).support) :
    (b₁.prodSupportEquiv b₂).symm ⟨Sum.inl i₁, hi₁⟩ =
      Sum.inl ⟨i₁, Finset.inl_mem_disjSum.mp (support_prod b₁ b₂ ▸ hi₁)⟩ := by
  apply (b₁.prodSupportEquiv b₂).injective; ext; simp

/-- The inverse of `b₁.prodSupportEquiv b₂` sends a right-summand simple root to `Sum.inr`. -/
@[simp, grind =] lemma prodSupportEquiv_symm_inr (b₁ : P₁.Base) (b₂ : P₂.Base) (i₂ : ι₂)
    (hi₂ : Sum.inr i₂ ∈ (b₁.prod b₂).support) :
    (b₁.prodSupportEquiv b₂).symm ⟨Sum.inr i₂, hi₂⟩ =
      Sum.inr ⟨i₂, Finset.inr_mem_disjSum.mp (support_prod b₁ b₂ ▸ hi₂)⟩ := by
  apply (b₁.prodSupportEquiv b₂).injective; ext; simp

/-- In characteristic zero, the height of a left-summand root relative to `b₁.prod b₂` equals its
height relative to `b₁`. -/
@[simp, grind =] lemma height_prod_inl [CharZero R] (b₁ : P₁.Base) (b₂ : P₂.Base) (i₁ : ι₁) :
    (b₁.prod b₂).height (Sum.inl i₁) = b₁.height i₁ := by
  obtain ⟨f, -, -, hf⟩ := b₁.exists_root_eq_sum_int i₁
  have hprod : (P₁.prod P₂).root (Sum.inl i₁) =
      ∑ j ∈ (b₁.prod b₂).support, Sum.elim f (0 : ι₂ → ℤ) j • (P₁.prod P₂).root j := by
    rw [support_prod, Finset.sum_disjSum]
    exact Prod.ext (by simp [hf, Prod.fst_sum]) (by simp [Prod.snd_sum])
  rw [height_eq_sum hprod, height_eq_sum hf, support_prod, Finset.sum_disjSum]; simp

/-- In characteristic zero, the height of a right-summand root relative to `b₁.prod b₂` equals its
height relative to `b₂`. -/
@[simp, grind =] lemma height_prod_inr [CharZero R] (b₁ : P₁.Base) (b₂ : P₂.Base) (i₂ : ι₂) :
    (b₁.prod b₂).height (Sum.inr i₂) = b₂.height i₂ := by
  obtain ⟨f, -, -, hf⟩ := b₂.exists_root_eq_sum_int i₂
  have hprod : (P₁.prod P₂).root (Sum.inr i₂) =
      ∑ j ∈ (b₁.prod b₂).support, Sum.elim (0 : ι₁ → ℤ) f j • (P₁.prod P₂).root j := by
    rw [support_prod, Finset.sum_disjSum]
    exact Prod.ext (by simp [Prod.fst_sum]) (by simp [hf, Prod.snd_sum])
  rw [height_eq_sum hprod, height_eq_sum hf, support_prod, Finset.sum_disjSum]; simp

/-- In characteristic zero, a left-summand root is positive for `b₁.prod b₂` if and only if it is
positive for `b₁`. -/
@[simp, grind =] lemma isPos_prod_inl_iff [CharZero R] (b₁ : P₁.Base) (b₂ : P₂.Base) (i₁ : ι₁) :
    (b₁.prod b₂).IsPos (Sum.inl i₁) ↔ b₁.IsPos i₁ := by simp [isPos_iff]

/-- In characteristic zero, a right-summand root is positive for `b₁.prod b₂` if and only if it is
positive for `b₂`. -/
@[simp, grind =] lemma isPos_prod_inr_iff [CharZero R] (b₁ : P₁.Base) (b₂ : P₂.Base) (i₂ : ι₂) :
    (b₁.prod b₂).IsPos (Sum.inr i₂) ↔ b₂.IsPos i₂ := by simp [isPos_iff]

/-- Reindexing `(b₁.prod b₂).cartanMatrixIn S` along `(b₁.prodSupportEquiv b₂).symm` produces the
block-diagonal matrix `Matrix.fromBlocks (b₁.cartanMatrixIn S) 0 0 (b₂.cartanMatrixIn S)`. -/
lemma cartanMatrixIn_prod_reindex (b₁ : P₁.Base) (b₂ : P₂.Base)
    (S : Type*) [CommRing S] [Algebra S R] [FaithfulSMul S R]
    [IsValuedIn P₁ S] [IsValuedIn P₂ S] :
    Matrix.reindex (b₁.prodSupportEquiv b₂).symm (b₁.prodSupportEquiv b₂).symm
        ((b₁.prod b₂).cartanMatrixIn S) =
      Matrix.fromBlocks (b₁.cartanMatrixIn S) 0 0 (b₂.cartanMatrixIn S) := by
  ext (i₁ | i₂) (j₁ | j₂) <;> simp [cartanMatrixIn_def]

/-- Determinant factorization for the `S`-valued Cartan matrix of a direct-sum base:
`det C_S(b₁ ⊕ b₂) = det C_S(b₁) * det C_S(b₂)`. -/
lemma det_cartanMatrixIn_prod [DecidableEq ι₁] [DecidableEq ι₂]
    (b₁ : P₁.Base) (b₂ : P₂.Base)
    (S : Type*) [CommRing S] [Algebra S R] [FaithfulSMul S R]
    [IsValuedIn P₁ S] [IsValuedIn P₂ S] :
    ((b₁.prod b₂).cartanMatrixIn S).det =
      (b₁.cartanMatrixIn S).det * (b₂.cartanMatrixIn S).det := by
  rw [← Matrix.det_reindex_self (b₁.prodSupportEquiv b₂).symm,
    cartanMatrixIn_prod_reindex, Matrix.det_fromBlocks_zero₂₁]

/-- Determinant factorization for the integer Cartan matrix of a crystallographic direct-sum base
in characteristic zero. -/
lemma det_cartanMatrix_prod [CharZero R] [DecidableEq ι₁] [DecidableEq ι₂]
    [IsCrystallographic P₁] [IsCrystallographic P₂] (b₁ : P₁.Base) (b₂ : P₂.Base) :
    (b₁.prod b₂).cartanMatrix.det = b₁.cartanMatrix.det * b₂.cartanMatrix.det :=
  det_cartanMatrixIn_prod b₁ b₂ ℤ

end BaseProd

end Base

/-! ### Product morphisms, automorphisms, and Weyl group isomorphism -/

section HomEquivWeyl

variable {ι₁ ι₂ R M₁ N₁ M₂ N₂ : Type*} [CommRing R] [NeZero (2 : R)]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₁] [Module R N₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]

namespace Hom

section Map

variable {ι₁' ι₂' M₁' N₁' M₂' N₂' : Type*}
  [AddCommGroup M₁'] [Module R M₁'] [AddCommGroup N₁'] [Module R N₁']
  [AddCommGroup M₂'] [Module R M₂'] [AddCommGroup N₂'] [Module R N₂']
  {P₁ : RootPairing ι₁ R M₁ N₁} {P₂ : RootPairing ι₂ R M₂ N₂}
  {Q₁ : RootPairing ι₁' R M₁' N₁'} {Q₂ : RootPairing ι₂' R M₂' N₂'}

/-- The componentwise product morphism `f₁.prod f₂ : Hom (P₁.prod P₂) (Q₁.prod Q₂)` of two root
pairing morphisms. -/
noncomputable def prod (f₁ : Hom P₁ Q₁) (f₂ : Hom P₂ Q₂) : Hom (P₁.prod P₂) (Q₁.prod Q₂) where
  weightMap := f₁.weightMap.prodMap f₂.weightMap
  coweightMap := f₁.coweightMap.prodMap f₂.coweightMap
  indexEquiv := Equiv.sumCongr f₁.indexEquiv f₂.indexEquiv
  weight_coweight_transpose := LinearMap.ext fun ⟨y₁, y₂⟩ ↦ LinearMap.ext fun ⟨x₁, x₂⟩ ↦ by
    have h₁ := congr($(f₁.weight_coweight_transpose) y₁ x₁)
    have h₂ := congr($(f₂.weight_coweight_transpose) y₂ x₂)
    simpa using congrArg₂ (· + ·) h₁ h₂
  root_weightMap := funext fun x ↦ by
    rcases x with i₁ | i₂
    · exact Prod.ext (congrFun f₁.root_weightMap i₁) (map_zero f₂.weightMap)
    · exact Prod.ext (map_zero f₁.weightMap) (congrFun f₂.root_weightMap i₂)
  coroot_coweightMap := funext fun x ↦ by
    rcases x with i₁ | i₂
    · exact Prod.ext (congrFun f₁.coroot_coweightMap i₁) (map_zero f₂.coweightMap)
    · exact Prod.ext (map_zero f₁.coweightMap) (congrFun f₂.coroot_coweightMap i₂)

/-- The weight map of `f₁.prod f₂` is `f₁.weightMap.prodMap f₂.weightMap`. -/
@[simp, grind =] lemma prod_weightMap (f₁ : Hom P₁ Q₁) (f₂ : Hom P₂ Q₂) :
    (f₁.prod f₂).weightMap = f₁.weightMap.prodMap f₂.weightMap := (rfl)

/-- The coweight map of `f₁.prod f₂` is `f₁.coweightMap.prodMap f₂.coweightMap`. -/
@[simp, grind =] lemma prod_coweightMap (f₁ : Hom P₁ Q₁) (f₂ : Hom P₂ Q₂) :
    (f₁.prod f₂).coweightMap = f₁.coweightMap.prodMap f₂.coweightMap := (rfl)

/-- The root-index bijection of `f₁.prod f₂` is `Equiv.sumCongr f₁.indexEquiv f₂.indexEquiv`. -/
@[simp, grind =] lemma prod_indexEquiv (f₁ : Hom P₁ Q₁) (f₂ : Hom P₂ Q₂) :
    (f₁.prod f₂).indexEquiv = Equiv.sumCongr f₁.indexEquiv f₂.indexEquiv := (rfl)

end Map

/-- The product of identity morphisms is the identity morphism of `P₁.prod P₂`. -/
@[simp] lemma prod_id (P₁ : RootPairing ι₁ R M₁ N₁) (P₂ : RootPairing ι₂ R M₂ N₂) :
    (Hom.id P₁).prod (Hom.id P₂) = Hom.id (P₁.prod P₂) :=
  Hom.ext (LinearMap.ext fun ⟨_, _⟩ ↦ rfl) (LinearMap.ext fun ⟨_, _⟩ ↦ rfl)
    (_root_.Equiv.ext fun x ↦ by cases x <;> rfl)

end Hom

section Comp

variable {ι₁' ι₂' M₁' N₁' M₂' N₂' : Type*}
  [AddCommGroup M₁'] [Module R M₁'] [AddCommGroup N₁'] [Module R N₁']
  [AddCommGroup M₂'] [Module R M₂'] [AddCommGroup N₂'] [Module R N₂']
  {P₁ : RootPairing ι₁ R M₁ N₁} {P₂ : RootPairing ι₂ R M₂ N₂}
  {Q₁ : RootPairing ι₁' R M₁' N₁'} {Q₂ : RootPairing ι₂' R M₂' N₂'}

/-- The componentwise product equivalence `e₁.prod e₂ : (P₁.prod P₂).Equiv (Q₁.prod Q₂)` of two
root pairing equivalences. -/
noncomputable def Equiv.prod (e₁ : P₁.Equiv Q₁) (e₂ : P₂.Equiv Q₂) :
    (P₁.prod P₂).Equiv (Q₁.prod Q₂) where
  toHom := e₁.toHom.prod e₂.toHom
  bijective_weightMap := e₁.bijective_weightMap.prodMap e₂.bijective_weightMap
  bijective_coweightMap := e₁.bijective_coweightMap.prodMap e₂.bijective_coweightMap

/-- The underlying morphism of `e₁.prod e₂` is `e₁.toHom.prod e₂.toHom`. -/
@[simp, grind =] lemma Equiv.prod_toHom (e₁ : P₁.Equiv Q₁) (e₂ : P₂.Equiv Q₂) :
    (e₁.prod e₂).toHom = e₁.toHom.prod e₂.toHom := (rfl)

/-- The weight-space equivalence of `e₁.prod e₂` is `e₁.weightEquiv.prodCongr e₂.weightEquiv`. -/
@[simp, grind =] lemma Equiv.prod_weightEquiv (e₁ : P₁.Equiv Q₁) (e₂ : P₂.Equiv Q₂) :
    (e₁.prod e₂).weightEquiv = e₁.weightEquiv.prodCongr e₂.weightEquiv := by ext <;> rfl

/-- The coweight-space equivalence of `e₁.prod e₂` is
`e₁.coweightEquiv.prodCongr e₂.coweightEquiv`. -/
@[simp, grind =] lemma Equiv.prod_coweightEquiv (e₁ : P₁.Equiv Q₁) (e₂ : P₂.Equiv Q₂) :
    (e₁.prod e₂).coweightEquiv = e₁.coweightEquiv.prodCongr e₂.coweightEquiv := by ext <;> rfl

/-- Taking the inverse of a product equivalence acts componentwise on the two factors. -/
@[simp] lemma Equiv.symm_prod (e₁ : P₁.Equiv Q₁) (e₂ : P₂.Equiv Q₂) :
    Equiv.symm (P₁.prod P₂) (Q₁.prod Q₂) (e₁.prod e₂) =
      (Equiv.symm P₁ Q₁ e₁).prod (Equiv.symm P₂ Q₂ e₂) := by
  refine RootPairing.Equiv.ext (LinearMap.ext fun ⟨x₁, x₂⟩ ↦ ?_)
    (LinearMap.ext fun ⟨y₁, y₂⟩ ↦ ?_) (_root_.Equiv.ext fun i ↦ by cases i <;> simp)
  · apply (e₁.prod e₂).weightEquiv.injective; simp
  · apply (e₁.prod e₂).coweightEquiv.injective; simp

section Triple

variable {ι₃' ι₄' M₃' N₃' M₄' N₄' : Type*}
  [AddCommGroup M₃'] [Module R M₃'] [AddCommGroup N₃'] [Module R N₃']
  [AddCommGroup M₄'] [Module R M₄'] [AddCommGroup N₄'] [Module R N₄']
  {S₁ : RootPairing ι₃' R M₃' N₃'} {S₂ : RootPairing ι₄' R M₄' N₄'}

/-- Product of root-pairing morphisms respects composition. -/
@[simp] lemma Hom.prod_comp (g₁ : Hom Q₁ S₁) (g₂ : Hom Q₂ S₂) (f₁ : Hom P₁ Q₁) (f₂ : Hom P₂ Q₂) :
    (g₁.comp f₁).prod (g₂.comp f₂) = (g₁.prod g₂).comp (f₁.prod f₂) :=
  Hom.ext (LinearMap.ext fun ⟨_, _⟩ ↦ rfl) (LinearMap.ext fun ⟨_, _⟩ ↦ rfl)
    (_root_.Equiv.ext fun x ↦ by cases x <;> rfl)

/-- Product of root-pairing equivalences respects composition. -/
@[simp] lemma Equiv.prod_comp (g₁ : Q₁.Equiv S₁) (g₂ : Q₂.Equiv S₂)
    (f₁ : P₁.Equiv Q₁) (f₂ : P₂.Equiv Q₂) :
    (g₁.comp f₁).prod (g₂.comp f₂) = (g₁.prod g₂).comp (f₁.prod f₂) :=
  RootPairing.Equiv.ext (LinearMap.ext fun ⟨_, _⟩ ↦ rfl) (LinearMap.ext fun ⟨_, _⟩ ↦ rfl)
    (_root_.Equiv.ext fun x ↦ by cases x <;> rfl)

end Triple

end Comp

/-- The product of identity equivalences is the identity equivalence of `P₁.prod P₂`. -/
@[simp] lemma Equiv.prod_id (P₁ : RootPairing ι₁ R M₁ N₁) (P₂ : RootPairing ι₂ R M₂ N₂) :
    (Equiv.id P₁).prod (Equiv.id P₂) = Equiv.id (P₁.prod P₂) :=
  RootPairing.Equiv.ext (LinearMap.ext fun ⟨_, _⟩ ↦ rfl) (LinearMap.ext fun ⟨_, _⟩ ↦ rfl)
    (_root_.Equiv.ext fun x ↦ by cases x <;> rfl)

variable (P₁ : RootPairing ι₁ R M₁ N₁) (P₂ : RootPairing ι₂ R M₂ N₂)

/-- The canonical group homomorphism `P₁.Aut × P₂.Aut →* (P₁.prod P₂).Aut` assembling pairs of
root-pairing automorphisms componentwise. -/
noncomputable def autProdHom : P₁.Aut × P₂.Aut →* (P₁.prod P₂).Aut where
  toFun g := g.1.prod g.2
  map_one' := Equiv.prod_id P₁ P₂
  map_mul' g h := Equiv.prod_comp g.1 g.2 h.1 h.2

/-- Definitional expansion of `RootPairing.autProdHom` as a componentwise product equivalence. -/
lemma autProdHom_def (g : P₁.Aut × P₂.Aut) : autProdHom P₁ P₂ g = g.1.prod g.2 := (rfl)

/-- `RootPairing.autProdHom` acts componentwise on the product weight space `M₁ × M₂`. -/
@[simp, grind =] lemma autProdHom_smul (g : P₁.Aut × P₂.Aut) (x : M₁ × M₂) :
    autProdHom P₁ P₂ g • x = (g.1 • x.1, g.2 • x.2) := (rfl)

/-- The root-index bijection of `autProdHom P₁ P₂ g` is
`Equiv.sumCongr g.1.indexEquiv g.2.indexEquiv`. -/
@[simp, grind =] lemma autProdHom_indexEquiv (g : P₁.Aut × P₂.Aut) :
    (autProdHom P₁ P₂ g).indexEquiv = Equiv.sumCongr g.1.indexEquiv g.2.indexEquiv := (rfl)

/-- `RootPairing.autProdHom` is injective. -/
lemma autProdHom_injective : Injective (autProdHom P₁ P₂) := by
  rintro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ hgh
  have hw := congrArg (fun e : (P₁.prod P₂).Aut ↦ e.toHom.weightMap) hgh
  refine Prod.ext (Equiv.weightHom_injective P₁ ?_) (Equiv.weightHom_injective P₂ ?_)
  · ext x₁; exact congrArg Prod.fst (DFunLike.congr_fun hw (x₁, 0))
  · ext x₂; exact congrArg Prod.snd (DFunLike.congr_fun hw (0, x₂))

/-- `RootPairing.autProdHom` sends `(Equiv.reflection P₁ i₁, 1)` to the reflection automorphism at
`Sum.inl i₁`. -/
@[simp, grind =] lemma autProdHom_reflection_inl (i₁ : ι₁) :
    autProdHom P₁ P₂ (Equiv.reflection P₁ i₁, 1) =
      Equiv.reflection (P₁.prod P₂) (Sum.inl i₁) := by
  apply Equiv.weightHom_injective (P₁.prod P₂)
  ext ⟨x₁, x₂⟩
  · change P₁.reflection i₁ x₁ = ((P₁.prod P₂).reflection (Sum.inl i₁) (x₁, x₂)).1; simp
  · change x₂ = ((P₁.prod P₂).reflection (Sum.inl i₁) (x₁, x₂)).2; simp

/-- `RootPairing.autProdHom` sends `(1, Equiv.reflection P₂ i₂)` to the reflection automorphism at
`Sum.inr i₂`. -/
@[simp, grind =] lemma autProdHom_reflection_inr (i₂ : ι₂) :
    autProdHom P₁ P₂ (1, Equiv.reflection P₂ i₂) =
      Equiv.reflection (P₁.prod P₂) (Sum.inr i₂) := by
  apply Equiv.weightHom_injective (P₁.prod P₂)
  ext ⟨x₁, x₂⟩
  · change x₁ = ((P₁.prod P₂).reflection (Sum.inr i₂) (x₁, x₂)).1; simp
  · change P₂.reflection i₂ x₂ = ((P₁.prod P₂).reflection (Sum.inr i₂) (x₁, x₂)).2; simp

/-- The image of `P₁.weylGroup.prod P₂.weylGroup` under `RootPairing.autProdHom` is the Weyl group
of `P₁.prod P₂`. -/
lemma map_autProdHom_weylGroup_prod :
    (P₁.weylGroup.prod P₂.weylGroup).map (autProdHom P₁ P₂) = (P₁.prod P₂).weylGroup := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.prod_le_iff]
    refine ⟨?_, ?_⟩
    · rw [Subgroup.map_le_iff_le_comap, weylGroup, Subgroup.closure_le]
      rintro _ ⟨i₁, rfl⟩
      simpa [Subgroup.mem_comap] using (P₁.prod P₂).reflection_mem_weylGroup (Sum.inl i₁)
    · rw [Subgroup.map_le_iff_le_comap, weylGroup, Subgroup.closure_le]
      rintro _ ⟨i₂, rfl⟩
      simpa [Subgroup.mem_comap] using (P₁.prod P₂).reflection_mem_weylGroup (Sum.inr i₂)
  · rw [weylGroup, Subgroup.closure_le]
    rintro _ ⟨i₁ | i₂, rfl⟩
    · exact ⟨(Equiv.reflection P₁ i₁, 1), ⟨P₁.reflection_mem_weylGroup i₁, one_mem _⟩,
        autProdHom_reflection_inl P₁ P₂ i₁⟩
    · exact ⟨(1, Equiv.reflection P₂ i₂), ⟨one_mem _, P₂.reflection_mem_weylGroup i₂⟩,
        autProdHom_reflection_inr P₁ P₂ i₂⟩

/-- Canonical group isomorphism `W(P₁) × W(P₂) ≃* W(P₁ ⊕ P₂)` between the product of the Weyl
groups and the Weyl group of the orthogonal direct sum. -/
noncomputable def weylGroupProdEquiv :
    P₁.weylGroup × P₂.weylGroup ≃* (P₁.prod P₂).weylGroup :=
  (P₁.weylGroup.prodEquiv P₂.weylGroup).symm.trans <|
    ((P₁.weylGroup.prod P₂.weylGroup).equivMapOfInjective
      (autProdHom P₁ P₂) (autProdHom_injective P₁ P₂)).trans <|
      MulEquiv.subgroupCongr (map_autProdHom_weylGroup_prod P₁ P₂)

/-- Coercing `weylGroupProdEquiv P₁ P₂ w` to `(P₁.prod P₂).Aut` agrees with `autProdHom P₁ P₂`. -/
lemma coe_weylGroupProdEquiv_apply (w : P₁.weylGroup × P₂.weylGroup) :
    ((weylGroupProdEquiv P₁ P₂ w : (P₁.prod P₂).weylGroup) : (P₁.prod P₂).Aut) =
      autProdHom P₁ P₂ (w.1, w.2) := (rfl)

/-- `RootPairing.weylGroupProdEquiv` acts componentwise on the product weight space `M₁ × M₂`. -/
@[simp, grind =] lemma weylGroupProdEquiv_smul (w : P₁.weylGroup × P₂.weylGroup) (x : M₁ × M₂) :
    weylGroupProdEquiv P₁ P₂ w • x = (w.1 • x.1, w.2 • x.2) := (rfl)

/-- `RootPairing.weylGroupProdEquiv` carries `(weylGroup.ofIdx P₁ i₁, 1)` to
`weylGroup.ofIdx (P₁.prod P₂) (Sum.inl i₁)`. -/
@[simp, grind =] lemma weylGroupProdEquiv_inl_ofIdx (i₁ : ι₁) :
    weylGroupProdEquiv P₁ P₂ (weylGroup.ofIdx P₁ i₁, 1) =
      weylGroup.ofIdx (P₁.prod P₂) (Sum.inl i₁) := by
  ext1; exact autProdHom_reflection_inl P₁ P₂ i₁

/-- `RootPairing.weylGroupProdEquiv` carries `(1, weylGroup.ofIdx P₂ i₂)` to
`weylGroup.ofIdx (P₁.prod P₂) (Sum.inr i₂)`. -/
@[simp, grind =] lemma weylGroupProdEquiv_inr_ofIdx (i₂ : ι₂) :
    weylGroupProdEquiv P₁ P₂ (1, weylGroup.ofIdx P₂ i₂) =
      weylGroup.ofIdx (P₁.prod P₂) (Sum.inr i₂) := by
  ext1; exact autProdHom_reflection_inr P₁ P₂ i₂

/-- Applying the inverse of `RootPairing.weylGroupProdEquiv` to `autProdHom P₁ P₂ (w₁, w₂)`
recovers `(w₁, w₂)`. -/
@[simp, grind =] lemma weylGroupProdEquiv_symm_autProdHom (w₁ : P₁.weylGroup) (w₂ : P₂.weylGroup) :
    (weylGroupProdEquiv P₁ P₂).symm
        ⟨autProdHom P₁ P₂ (w₁, w₂),
          map_autProdHom_weylGroup_prod P₁ P₂ ▸ ⟨(w₁, w₂), ⟨w₁.property, w₂.property⟩, rfl⟩⟩ =
            (w₁, w₂) :=
  (weylGroupProdEquiv P₁ P₂).injective <| by rw [MulEquiv.apply_symm_apply]; rfl

/-- The root-index bijection of `weylGroupProdEquiv P₁ P₂ w` decomposes via `Equiv.sumCongr`. -/
@[simp, grind =] lemma indexEquiv_weylGroupProdEquiv (w : P₁.weylGroup × P₂.weylGroup) :
    ((weylGroupProdEquiv P₁ P₂ w : (P₁.prod P₂).Aut).toHom).indexEquiv =
      Equiv.sumCongr (w.1 : P₁.Aut).indexEquiv (w.2 : P₂.Aut).indexEquiv := (rfl)

/-- Under `RootPairing.weylGroupProdEquiv`, the root-index permutation representation decomposes via
`Equiv.sumCongr`. -/
@[grind =] lemma weylGroupToPerm_weylGroupProdEquiv (w : P₁.weylGroup × P₂.weylGroup) :
    (P₁.prod P₂).weylGroupToPerm (weylGroupProdEquiv P₁ P₂ w) =
      Equiv.sumCongr (P₁.weylGroupToPerm w.1) (P₂.weylGroupToPerm w.2) := (rfl)

end HomEquivWeyl

/-! ### Domain-authentic nontrivial witnesses -/

section Witnesses

/-- The external orthogonal direct sum `A₁ ⊕ A₁` of two copies of the rational root system of
Dynkin type `A₁` on `((Fin (TauCeti.DynkinType.A 1).rank → ℚ) ×
(Fin (TauCeti.DynkinType.A 1).rank → ℚ))`. -/
noncomputable def a1ProdRationalRootSystem :
    RootPairing
      (Fin (TauCeti.DynkinType.A 1).numRoots ⊕ Fin (TauCeti.DynkinType.A 1).numRoots) ℚ
      ((Fin (TauCeti.DynkinType.A 1).rank → ℚ) × (Fin (TauCeti.DynkinType.A 1).rank → ℚ))
      ((Fin (TauCeti.DynkinType.A 1).rank → ℚ) × (Fin (TauCeti.DynkinType.A 1).rank → ℚ)) :=
  (TauCeti.DynkinType.rationalRootSystem (.A 1) (TauCeti.DynkinType.valid_A.mpr le_rfl)).prod
    (TauCeti.DynkinType.rationalRootSystem (.A 1) (TauCeti.DynkinType.valid_A.mpr le_rfl))

/-- Definitional expansion of `RootPairing.a1ProdRationalRootSystem` as `A₁ ⊕ A₁`. -/
lemma a1ProdRationalRootSystem_def :
    a1ProdRationalRootSystem =
      (TauCeti.DynkinType.rationalRootSystem (.A 1) (TauCeti.DynkinType.valid_A.mpr le_rfl)).prod
        (TauCeti.DynkinType.rationalRootSystem (.A 1) (TauCeti.DynkinType.valid_A.mpr le_rfl)) :=
  (rfl)

/-- Concrete separation witness on the nontrivial rational carrier of `A₁ ⊕ A₁`: each `A₁`
summand is a nontrivial crystallographic reduced irreducible root system, while their orthogonal
direct sum `a1ProdRationalRootSystem` is a nontrivial crystallographic reduced root system that is
not irreducible. -/
theorem exists_nontrivial_isRootSystem_isReduced_not_isIrreducible :
    Nontrivial
        ((Fin (TauCeti.DynkinType.A 1).rank → ℚ) × (Fin (TauCeti.DynkinType.A 1).rank → ℚ)) ∧
      (TauCeti.DynkinType.rationalRootSystem (.A 1)
        (TauCeti.DynkinType.valid_A.mpr le_rfl)).IsIrreducible ∧
      a1ProdRationalRootSystem.IsRootSystem ∧
      a1ProdRationalRootSystem.IsReduced ∧
      a1ProdRationalRootSystem.IsCrystallographic ∧
      ¬ a1ProdRationalRootSystem.IsIrreducible := by
  have hN : Nontrivial (Fin (TauCeti.DynkinType.A 1).rank → ℚ) :=
    inferInstanceAs (Nontrivial (Fin 1 → ℚ))
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [a1ProdRationalRootSystem_def]; infer_instance
  · rw [a1ProdRationalRootSystem_def]; infer_instance
  · rw [a1ProdRationalRootSystem_def]; infer_instance
  · rw [a1ProdRationalRootSystem_def]; exact not_isIrreducible_prod _ _

end Witnesses

end RootPairing

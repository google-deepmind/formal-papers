module

public import PaperLib.GroupTheory.FiniteAbelian.CyclicCochainCard

/-!
# Harrison Cohomology of Additive Commutative Groups

First and second Harrison cohomology $\mathrm{Harr}^1(H, I)$ and $\mathrm{Harr}^2(H, I)$ of an
additive commutative monoid/group $H$ with coefficients in an additive commutative group $I$:
normalized Harrison $3$-cochains, the $2$-coboundary differential $\partial_{\mathrm{v}}^{03}$,
additivity on binary and finite direct products, explicit cyclic generators and coboundary
relations on $\mathbb{Z}/d\mathbb{Z}$, the explicit isomorphism
$\mathrm{Harr}^2(\mathbb{Z}/d\mathbb{Z}, I) \simeq I / dI$, and the standard symmetric cocycle
normal form on finite products $\prod_{i=1}^n \mathbb{Z}/d_i\mathbb{Z}$.

## Main declarations

* `AddGroup.harrisonThreeCochains`, `AddGroup.harrisonCoboundary₂`,
  `AddGroup.harrisonCoboundary₂_comp_trivialCoboundary₁ToSymm`.
* `AddGroup.Harr1`, `AddGroup.harr1EquivAddMonoidHom`, `AddGroup.harr1ProdEquiv`.
* `AddGroup.harrisonTwoCocycles`, `AddGroup.harrisonTwoCoboundaries`, `AddGroup.Harr2`,
  `AddGroup.Harr2.mk`, `AddGroup.Harr2.mk_eq_zero_iff`, `AddGroup.Harr2.mk_eq_mk_iff`.
* `AddGroup.harrisonTwoCocyclesComap`, `AddGroup.harr2Comap`, `AddGroup.harr2ProdEquiv`,
  `AddGroup.harr2PiEquiv`.
* `AddGroup.mem_harrisonTwoCocycles_zmod_iff`, `AddGroup.harrisonTwoCocycles_zmod_ext`,
  `AddGroup.betaGen`, `AddGroup.betaGen_apply_one`,
  `AddGroup.harrisonTwoCocycles_zmod_eq_sum_betaGen`, `AddGroup.chiGen`,
  `AddGroup.trivialCoboundary₁ToSymm_chiGen_one`,
  `AddGroup.trivialCoboundary₁ToSymm_chiGen_of_one_lt`, `AddGroup.alphaCyclic`,
  `AddGroup.alphaCyclic_eq_betaGen`, `AddGroup.harr2ZModEquiv`.
* `AddGroup.stdSymmCocycle`, `AddGroup.stdSymmCocycle_apply_single_of_lt`,
  `AddGroup.stdSymmCocycle_apply_single_pred`, `AddGroup.stdSymmCocycle_apply_disjoint`,
  `AddGroup.harr2PiZModEquiv`, `AddGroup.surjective_harr2_mk_stdSymmCocycle`,
  `AddGroup.exists_stdSymmCocycle_add_coboundary`.
* `AddGroup.nontrivial_harr2_zmod_two_two`, `AddGroup.subsingleton_harr2_zmod_two_three`,
  `AddGroup.exists_pointedSymmTwoCochain_not_mem_harrisonTwoCocycles`,
  `AddGroup.exists_not_mem_harrisonThreeCochains`.

## References

* Jorge A. Guccione, Juan J. Guccione, Christian Valqui, *Cohomology of linear cycle sets when
  the adjoint group is finite abelian*, arXiv:2506.12341 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace AddGroup

/-! ### 1. Normalized Harrison 3-cochains and 2-coboundary differential -/

section HarrisonComplex

variable (H I : Type*) [Zero H] [AddCommGroup I]

/-- Normalized Harrison $3$-cochains $f : H^3 \to I$: vanishing whenever any coordinate is $0$
and satisfying $f(h, l, m) = f(l, h, m) - f(l, m, h) = f(h, m, l) - f(m, h, l)$. -/
def harrisonThreeCochains : AddSubgroup (H × H × H → I) where
  carrier := {f | (∀ x y, f (0, x, y) = 0 ∧ f (x, 0, y) = 0 ∧ f (x, y, 0) = 0) ∧
    ∀ h l m, f (h, l, m) = f (l, h, m) - f (l, m, h) ∧ f (h, l, m) = f (h, m, l) - f (m, h, l)}
  zero_mem' := ⟨fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ _ ↦ ⟨(sub_zero 0).symm, (sub_zero 0).symm⟩⟩
  add_mem' ha hb :=
    ⟨fun x y ↦ ⟨by simp [(ha.1 x y).1, (hb.1 x y).1], by simp [(ha.1 x y).2.1, (hb.1 x y).2.1],
        by simp [(ha.1 x y).2.2, (hb.1 x y).2.2]⟩,
      fun h l m ↦ ⟨by dsimp only [Pi.add_apply]; rw [(ha.2 h l m).1, (hb.2 h l m).1]; abel,
        by dsimp only [Pi.add_apply]; rw [(ha.2 h l m).2, (hb.2 h l m).2]; abel⟩⟩
  neg_mem' ha :=
    ⟨fun x y ↦ ⟨by simp [(ha.1 x y).1], by simp [(ha.1 x y).2.1], by simp [(ha.1 x y).2.2]⟩,
      fun h l m ↦ ⟨by dsimp only [Pi.neg_apply]; rw [(ha.2 h l m).1]; abel,
        by dsimp only [Pi.neg_apply]; rw [(ha.2 h l m).2]; abel⟩⟩

/-- Definitional carrier of `harrisonThreeCochains`. -/
theorem harrisonThreeCochains_def : (harrisonThreeCochains H I : Set (H × H × H → I)) =
    {f | (∀ x y, f (0, x, y) = 0 ∧ f (x, 0, y) = 0 ∧ f (x, y, 0) = 0) ∧
      ∀ h l m, f (h, l, m) = f (l, h, m) - f (l, m, h) ∧
        f (h, l, m) = f (h, m, l) - f (m, h, l)} := rfl

variable {H I}

@[simp, grind =]
theorem mem_harrisonThreeCochains_iff {f : H × H × H → I} : f ∈ harrisonThreeCochains H I ↔
    (∀ x y, f (0, x, y) = 0 ∧ f (x, 0, y) = 0 ∧ f (x, y, 0) = 0) ∧
      ∀ h l m, f (h, l, m) = f (l, h, m) - f (l, m, h) ∧
        f (h, l, m) = f (h, m, l) - f (m, h, l) := Iff.rfl

end HarrisonComplex

section HarrisonCoboundary

variable (H I : Type*) [AddCommMonoid H] [AddCommGroup I]

/-- The Harrison $2$-coboundary $\partial_{\mathrm{v}}^{03}(\beta)(h, l, m) =
\beta(l, m) - \beta(h + l, m) + \beta(h, l + m) - \beta(h, l)$. -/
def harrisonCoboundary₂ : pointedSymmTwoCochains H I →+ harrisonThreeCochains H I where
  toFun β :=
    ⟨fun p ↦ β.val (p.2.1, p.2.2) - β.val (p.1 + p.2.1, p.2.2) +
        β.val (p.1, p.2.1 + p.2.2) - β.val (p.1, p.2.1), by
      have hβ := mem_pointedSymmTwoCochains_iff.mp β.property
      refine ⟨fun x y ↦ ⟨by simp [(hβ.1 (x + y)).1, (hβ.1 x).1],
        by simp [(hβ.1 y).1, (hβ.1 x).2], by simp [(hβ.1 y).2, (hβ.1 (x + y)).2]⟩,
        fun h l m ↦ ⟨?_, ?_⟩⟩
      · dsimp only; rw [add_comm l h, add_comm m h, hβ.2 m h, hβ.2 (l + m) h, hβ.2 l h]; abel
      · dsimp only; rw [add_comm m l, add_comm m h, hβ.2 m l, hβ.2 m h, hβ.2 m (h + l)]; abel⟩
  map_zero' := Subtype.ext <| funext fun _ ↦ by simp
  map_add' β₁ β₂ := Subtype.ext <| funext fun ⟨h, l, m⟩ ↦ by
    change (β₁.val (l, m) + β₂.val (l, m)) - (β₁.val (h + l, m) + β₂.val (h + l, m)) +
        (β₁.val (h, l + m) + β₂.val (h, l + m)) - (β₁.val (h, l) + β₂.val (h, l)) =
      (β₁.val (l, m) - β₁.val (h + l, m) + β₁.val (h, l + m) - β₁.val (h, l)) +
        (β₂.val (l, m) - β₂.val (h + l, m) + β₂.val (h, l + m) - β₂.val (h, l)); abel

/-- Cochain-complex identity $\partial_{\mathrm{v}}^{03} \circ \partial_{\mathrm{v}}^{02} = 0$. -/
theorem harrisonCoboundary₂_comp_trivialCoboundary₁ToSymm :
    (harrisonCoboundary₂ H I).comp (trivialCoboundary₁ToSymm H I) = 0 := by
  ext t ⟨h, l, m⟩
  change (trivialCoboundary₁ToSymm H I t : H × H → I) (l, m) -
      (trivialCoboundary₁ToSymm H I t : H × H → I) (h + l, m) +
      (trivialCoboundary₁ToSymm H I t : H × H → I) (h, l + m) -
      (trivialCoboundary₁ToSymm H I t : H × H → I) (h, l) = 0
  simp only [trivialCoboundary₁ToSymm_apply, add_assoc]; abel

variable {H I}

@[simp, grind =]
theorem harrisonCoboundary₂_apply (β : pointedSymmTwoCochains H I) (h l m : H) :
    (harrisonCoboundary₂ H I β : H × H × H → I) (h, l, m) =
      β.val (l, m) - β.val (h + l, m) + β.val (h, l + m) - β.val (h, l) := rfl

@[simp, grind =]
theorem harrisonCoboundary₂_trivialCoboundary₁ToSymm (t : pointedOneCochains H I) :
    harrisonCoboundary₂ H I (trivialCoboundary₁ToSymm H I t) = 0 :=
  DFunLike.congr_fun (harrisonCoboundary₂_comp_trivialCoboundary₁ToSymm H I) t

end HarrisonCoboundary

/-! ### 2. First Harrison cohomology `Harr1` -/

section Harr1Section

variable (H I : Type*) [AddCommMonoid H] [AddCommGroup I]

/-- First Harrison cohomology $\mathrm{Harr}^1(H, I) := \ker(\partial_{\mathrm{v}}^{02})$. -/
def Harr1 : AddSubgroup (pointedOneCochains H I) := (trivialCoboundary₁ToSymm H I).ker

/-- Definitional equality $\mathrm{Harr}^1(H, I) = \ker(\partial_{\mathrm{v}}^{02})$. -/
theorem harr1_def : Harr1 H I = (trivialCoboundary₁ToSymm H I).ker := rfl

/-- Canonical isomorphism $\mathrm{Harr}^1(H, I) \simeq_+ \mathrm{Hom}(H, I)$. -/
def harr1EquivAddMonoidHom : Harr1 H I ≃+ (H →+ I) where
  toFun t := kerTrivialCoboundary₁AddEquiv H I ⟨t.val, by
    rw [← ker_trivialCoboundary₁ToSymm_eq]; exact t.property⟩
  invFun φ := ⟨((kerTrivialCoboundary₁AddEquiv H I).symm φ).val, by
    change ((kerTrivialCoboundary₁AddEquiv H I).symm φ).val ∈ (trivialCoboundary₁ToSymm H I).ker
    rw [ker_trivialCoboundary₁ToSymm_eq]; exact
        ((kerTrivialCoboundary₁AddEquiv H I).symm φ).property⟩
  left_inv t := Subtype.ext <| by
    have h := congrArg Subtype.val ((kerTrivialCoboundary₁AddEquiv H I).left_inv
      ⟨t.val, by rw [← ker_trivialCoboundary₁ToSymm_eq]; exact t.property⟩)
    exact h
  right_inv φ := (kerTrivialCoboundary₁AddEquiv H I).right_inv φ
  map_add' t₁ t₂ := (kerTrivialCoboundary₁AddEquiv H I).map_add
    ⟨t₁.val, by rw [← ker_trivialCoboundary₁ToSymm_eq]; exact t₁.property⟩
    ⟨t₂.val, by rw [← ker_trivialCoboundary₁ToSymm_eq]; exact t₂.property⟩

variable {H I}

@[simp, grind =]
theorem mem_harr1_iff {t : pointedOneCochains H I} :
    t ∈ Harr1 H I ↔ trivialCoboundary₁ToSymm H I t = 0 := Iff.rfl

@[simp, grind =]
theorem harr1EquivAddMonoidHom_apply (t : Harr1 H I) (x : H) :
    harr1EquivAddMonoidHom H I t x = t.val.val x := kerTrivialCoboundary₁AddEquiv_apply _ x

@[simp, grind =]
theorem harr1EquivAddMonoidHom_symm_apply (φ : H →+ I) (x : H) :
    ((harr1EquivAddMonoidHom H I).symm φ : pointedOneCochains H I).val x = φ x :=
  kerTrivialCoboundary₁AddEquiv_symm_apply φ x

end Harr1Section

section Harr1Prod

variable (H₁ H₂ I : Type*) [AddCommMonoid H₁] [AddCommMonoid H₂] [AddCommGroup I]

/-- Additivity of first Harrison cohomology:
$\mathrm{Harr}^1(H_1 \times H_2, I) \simeq_+ \mathrm{Harr}^1(H_1, I) \times
\mathrm{Harr}^1(H_2, I)$. -/
def harr1ProdEquiv : Harr1 (H₁ × H₂) I ≃+ Harr1 H₁ I × Harr1 H₂ I :=
  (harr1EquivAddMonoidHom (H₁ × H₂) I).trans
    { toFun := fun φ ↦ ((harr1EquivAddMonoidHom H₁ I).symm (φ.comp (AddMonoidHom.inl H₁ H₂)),
        (harr1EquivAddMonoidHom H₂ I).symm (φ.comp (AddMonoidHom.inr H₁ H₂)))
      invFun := fun p ↦ (harr1EquivAddMonoidHom H₁ I p.1).coprod (harr1EquivAddMonoidHom H₂ I p.2)
      left_inv := fun _ ↦ AddMonoidHom.ext fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext
        ((harr1EquivAddMonoidHom H₁ I).injective <| AddMonoidHom.ext fun _ ↦ by simp)
        ((harr1EquivAddMonoidHom H₂ I).injective <| AddMonoidHom.ext fun _ ↦ by simp)
      map_add' := fun _ _ ↦ Prod.ext
        ((harr1EquivAddMonoidHom H₁ I).injective <| AddMonoidHom.ext fun _ ↦ by simp)
        ((harr1EquivAddMonoidHom H₂ I).injective <| AddMonoidHom.ext fun _ ↦ by simp) }

variable {H₁ H₂ I}

@[simp, grind =]
theorem harr1ProdEquiv_apply_fst (t : Harr1 (H₁ × H₂) I) (h₁ : H₁) :
    ((harr1ProdEquiv H₁ H₂ I t).1 : pointedOneCochains H₁ I).val h₁ = t.val.val (h₁, 0) := by
  change ((harr1EquivAddMonoidHom H₁ I).symm _ : pointedOneCochains H₁ I).val h₁ = _; simp

@[simp, grind =]
theorem harr1ProdEquiv_apply_snd (t : Harr1 (H₁ × H₂) I) (h₂ : H₂) :
    ((harr1ProdEquiv H₁ H₂ I t).2 : pointedOneCochains H₂ I).val h₂ = t.val.val (0, h₂) := by
  change ((harr1EquivAddMonoidHom H₂ I).symm _ : pointedOneCochains H₂ I).val h₂ = _; simp

@[simp, grind =]
theorem harr1ProdEquiv_symm_apply (p : Harr1 H₁ I × Harr1 H₂ I) (h₁ : H₁) (h₂ : H₂) :
    ((harr1ProdEquiv H₁ H₂ I).symm p : pointedOneCochains (H₁ × H₂) I).val (h₁, h₂) =
      p.1.val.val h₁ + p.2.val.val h₂ := by
  change ((harr1EquivAddMonoidHom (H₁ × H₂) I).symm _ : pointedOneCochains (H₁ × H₂) I).val
    (h₁, h₂) = _; simp

end Harr1Prod

/-! ### 3. Harrison 2-cocycles, 2-coboundaries, and `Harr2` -/

section Harr2Section

variable (H I : Type*) [AddCommMonoid H] [AddCommGroup I]

/-- Normalized symmetric Harrison $2$-cocycles $\ker(\partial_{\mathrm{v}}^{03})$. -/
def harrisonTwoCocycles : AddSubgroup (pointedSymmTwoCochains H I) := (harrisonCoboundary₂ H I).ker

/-- Definitional equality `harrisonTwoCocycles H I = (harrisonCoboundary₂ H I).ker`. -/
theorem harrisonTwoCocycles_def : harrisonTwoCocycles H I = (harrisonCoboundary₂ H I).ker := rfl

/-- Every trivial-action $1$-coboundary is a Harrison $2$-cocycle. -/
theorem trivialCoboundary₁ToSymm_mem_harrisonTwoCocycles (t : pointedOneCochains H I) :
    trivialCoboundary₁ToSymm H I t ∈ harrisonTwoCocycles H I :=
  harrisonCoboundary₂_trivialCoboundary₁ToSymm t

/-- Harrison $2$-coboundaries inside `harrisonTwoCocycles H I`. -/
def harrisonTwoCoboundaries : AddSubgroup (harrisonTwoCocycles H I) :=
  (trivialCoboundary₁ToSymm H I).range.comap (harrisonTwoCocycles H I).subtype

/-- Definitional equality for `harrisonTwoCoboundaries`. -/
theorem harrisonTwoCoboundaries_def : harrisonTwoCoboundaries H I =
    (trivialCoboundary₁ToSymm H I).range.comap (harrisonTwoCocycles H I).subtype := rfl

/-- Second Harrison cohomology
$\mathrm{Harr}^2(H, I) := \ker(\partial_{\mathrm{v}}^{03}) /
\mathrm{im}(\partial_{\mathrm{v}}^{02})$. -/
def Harr2 : Type _ := harrisonTwoCocycles H I ⧸ harrisonTwoCoboundaries H I

/-- Additive commutative group structure on `AddGroup.Harr2 H I`. -/
instance instAddCommGroupHarr2 : AddCommGroup (Harr2 H I) :=
  inferInstanceAs (AddCommGroup (harrisonTwoCocycles H I ⧸ harrisonTwoCoboundaries H I))

/-- Finiteness of `AddGroup.Harr2 H I` for finite $H$ and $I$. -/
instance instFiniteHarr2 [Finite H] [Finite I] : Finite (Harr2 H I) :=
  inferInstanceAs (Finite (harrisonTwoCocycles H I ⧸ harrisonTwoCoboundaries H I))

variable {H I}

/-- Canonical quotient homomorphism from Harrison $2$-cocycles to `Harr2 H I`. -/
def Harr2.mk : harrisonTwoCocycles H I →+ Harr2 H I :=
  QuotientAddGroup.mk' (harrisonTwoCoboundaries H I)

/-- The canonical projection `Harr2.mk` is surjective. -/
theorem Harr2.mk_surjective : Function.Surjective (Harr2.mk (H := H) (I := I)) :=
  QuotientAddGroup.mk'_surjective _

@[simp, grind =]
theorem mem_harrisonTwoCocycles_iff {β : pointedSymmTwoCochains H I} :
    β ∈ harrisonTwoCocycles H I ↔
      ∀ h l m, β.val (l, m) - β.val (h + l, m) + β.val (h, l + m) - β.val (h, l) = 0 := by
  change harrisonCoboundary₂ H I β = 0 ↔ _
  simp only [Subtype.ext_iff, funext_iff, Prod.forall, harrisonCoboundary₂_apply]; rfl

@[simp, grind =]
theorem mem_harrisonTwoCoboundaries_iff {β : harrisonTwoCocycles H I} :
    β ∈ harrisonTwoCoboundaries H I ↔ β.val ∈ (trivialCoboundary₁ToSymm H I).range := Iff.rfl

@[simp, grind =]
theorem Harr2.mk_eq_zero_iff (β : harrisonTwoCocycles H I) :
    Harr2.mk β = 0 ↔ β.val ∈ (trivialCoboundary₁ToSymm H I).range := QuotientAddGroup.eq_zero_iff β

@[simp, grind =]
theorem Harr2.mk_eq_mk_iff (β₁ β₂ : harrisonTwoCocycles H I) :
    Harr2.mk β₁ = Harr2.mk β₂ ↔ β₁.val - β₂.val ∈ (trivialCoboundary₁ToSymm H I).range := by
  rw [← sub_eq_zero, ← map_sub, Harr2.mk_eq_zero_iff, AddSubgroup.coe_sub]

end Harr2Section

/-! ### 4. Functorial pullback and additivity of `Harr2` -/

section Functoriality

variable {H₁ H₂ H₃ I : Type*} [AddCommMonoid H₁] [AddCommMonoid H₂] [AddCommMonoid H₃]
  [AddCommGroup I]

/-- Pullback of Harrison $2$-cocycles along $\varphi : H_1 \to_+ H_2$. -/
def harrisonTwoCocyclesComap (φ : H₁ →+ H₂) :
    harrisonTwoCocycles H₂ I →+ harrisonTwoCocycles H₁ I where
  toFun β :=
    ⟨⟨fun p ↦ β.val.val (φ p.1, φ p.2), by
      have hβ := mem_pointedSymmTwoCochains_iff.mp β.val.property
      exact ⟨fun x ↦ ⟨by simpa only [map_zero] using (hβ.1 (φ x)).1,
        by simpa only [map_zero] using (hβ.1 (φ x)).2⟩, fun x y ↦ hβ.2 (φ x) (φ y)⟩⟩, by
      rw [mem_harrisonTwoCocycles_iff]; intro h l m
      change β.val.val (φ l, φ m) - β.val.val (φ (h + l), φ m) + β.val.val (φ h, φ (l + m)) -
        β.val.val (φ h, φ l) = 0
      simpa only [map_add] using (mem_harrisonTwoCocycles_iff.mp β.property) (φ h) (φ l) (φ m)⟩
  map_zero' := Subtype.ext <| Subtype.ext <| funext fun _ ↦ rfl
  map_add' _ _ := Subtype.ext <| Subtype.ext <| funext fun _ ↦ rfl

@[simp, grind =]
theorem harrisonTwoCocyclesComap_apply (φ : H₁ →+ H₂) (β : harrisonTwoCocycles H₂ I) (x y : H₁) :
    (harrisonTwoCocyclesComap φ β).val.val (x, y) = β.val.val (φ x, φ y) := rfl

/-- Contravariant functorial pullback $\varphi^* : \mathrm{Harr}^2(H_2, I) \to_+
\mathrm{Harr}^2(H_1, I)$. -/
def harr2Comap (φ : H₁ →+ H₂) : Harr2 H₂ I →+ Harr2 H₁ I :=
  QuotientAddGroup.lift (harrisonTwoCoboundaries H₂ I)
    (Harr2.mk.comp (harrisonTwoCocyclesComap φ)) fun β hβ ↦ by
      rcases mem_harrisonTwoCoboundaries_iff.mp hβ with ⟨t, ht⟩
      change Harr2.mk (harrisonTwoCocyclesComap φ β) = 0; rw [Harr2.mk_eq_zero_iff]
      refine ⟨⟨fun x ↦ t.val (φ x), by
        rw [mem_pointedOneCochains_iff, map_zero]; exact mem_pointedOneCochains_iff.mp
            t.property⟩, ?_⟩
      ext ⟨x, y⟩
      simpa only [trivialCoboundary₁ToSymm_apply, harrisonTwoCocyclesComap_apply, map_add] using
        congrFun (congrArg Subtype.val ht) (φ x, φ y)

@[simp, grind =]
theorem harr2Comap_mk (φ : H₁ →+ H₂) (β : harrisonTwoCocycles H₂ I) :
    harr2Comap φ (Harr2.mk β) = Harr2.mk (harrisonTwoCocyclesComap φ β) := rfl

@[simp]
theorem harr2Comap_id : harr2Comap (AddMonoidHom.id H₁) = AddMonoidHom.id (Harr2 H₁ I) := by
  ext x; obtain ⟨β, rfl⟩ := Harr2.mk_surjective x; rfl

/-- Contravariant composition law $(\psi \circ \varphi)^* = \varphi^* \circ \psi^*$ on `Harr2`. -/
theorem harr2Comap_comp (ψ : H₂ →+ H₃) (φ : H₁ →+ H₂) :
    harr2Comap (I := I) (ψ.comp φ) = (harr2Comap φ).comp (harr2Comap ψ) := by
  ext x; obtain ⟨β, rfl⟩ := Harr2.mk_surjective x; rfl

@[simp]
theorem harr2Comap_zero : harr2Comap (I := I) (0 : H₁ →+ H₂) = 0 := by
  ext x; obtain ⟨β, rfl⟩ := Harr2.mk_surjective x
  simp only [harr2Comap_mk, AddMonoidHom.zero_apply, Harr2.mk_eq_zero_iff]
  refine ⟨0, ?_⟩; ext ⟨_, _⟩; simp [((mem_pointedSymmTwoCochains_iff.mp β.val.property).1 0).1]

end Functoriality

section Harr2Additivity

variable (H₁ H₂ I : Type*) [AddCommMonoid H₁] [AddCommMonoid H₂] [AddCommGroup I]

/-- Additivity of second Harrison cohomology:
$\mathrm{Harr}^2(H_1 \times H_2, I) \simeq_+ \mathrm{Harr}^2(H_1, I) \times
\mathrm{Harr}^2(H_2, I)$, sending $[\beta]$ to $([\beta_1], [\beta_2])$ with
$\beta_1(h_1, l_1) = \beta((h_1, 0), (l_1, 0))$ and
$\beta_2(h_2, l_2) = \beta((0, h_2), (0, l_2))$. -/
def harr2ProdEquiv : Harr2 (H₁ × H₂) I ≃+ Harr2 H₁ I × Harr2 H₂ I where
  toFun x := (harr2Comap (AddMonoidHom.inl H₁ H₂) x, harr2Comap (AddMonoidHom.inr H₁ H₂) x)
  invFun p := harr2Comap (AddMonoidHom.fst H₁ H₂) p.1 + harr2Comap (AddMonoidHom.snd H₁ H₂) p.2
  left_inv x := by
    obtain ⟨β, rfl⟩ := Harr2.mk_surjective x; dsimp only
    simp only [harr2Comap_mk, ← map_add, Harr2.mk_eq_mk_iff]
    refine ⟨⟨fun h ↦ β.val.val ((h.1, 0), (0, h.2)),
      ((mem_pointedSymmTwoCochains_iff.mp β.val.property).1 0).1⟩, ?_⟩
    ext ⟨⟨h₁, h₂⟩, ⟨l₁, l₂⟩⟩
    have hcoc := mem_harrisonTwoCocycles_iff.mp β.property
    have hsym := (mem_pointedSymmTwoCochains_iff.mp β.val.property).2
    have hc1 := hcoc (h₁, 0) (0, h₂) (l₁, l₂); have hc2 := hcoc (h₁, 0) (l₁, 0) (0, h₂ + l₂)
    have hc3 := hcoc (0, h₂) (0, l₂) (l₁, 0)
    simp only [Prod.mk_add_mk, add_zero, zero_add] at hc1 hc2 hc3
    have hcomb : (β.val.val ((0, h₂), (l₁, l₂)) - β.val.val ((h₁, h₂), (l₁, l₂)) +
          β.val.val ((h₁, 0), (l₁, h₂ + l₂)) - β.val.val ((h₁, 0), (0, h₂))) -
        (β.val.val ((l₁, 0), (0, h₂ + l₂)) - β.val.val ((h₁ + l₁, 0), (0, h₂ + l₂)) +
          β.val.val ((h₁, 0), (l₁, h₂ + l₂)) - β.val.val ((h₁, 0), (l₁, 0))) -
        (β.val.val ((0, l₂), (l₁, 0)) - β.val.val ((0, h₂ + l₂), (l₁, 0)) +
          β.val.val ((0, h₂), (l₁, l₂)) - β.val.val ((0, h₂), (0, l₂))) = 0 := by
              rw [hc1, hc2, hc3]; abel
    rw [hsym (0, l₂) (l₁, 0), hsym (0, h₂ + l₂) (l₁, 0)] at hcomb
    change β.val.val ((l₁, 0), (0, l₂)) - β.val.val ((h₁ + l₁, 0), (0, h₂ + l₂)) +
        β.val.val ((h₁, 0), (0, h₂)) =
      β.val.val ((h₁, 0), (l₁, 0)) + β.val.val ((0, h₂), (0, l₂)) - β.val.val ((h₁, h₂), (l₁, l₂))
    apply sub_eq_zero.mp; rw [← neg_zero, ← hcomb]; abel
  right_inv p := by
    refine Prod.ext ?_ ?_ <;>
    · dsimp only; simp only [map_add, ← AddMonoidHom.comp_apply, ← harr2Comap_comp]
      have h1 : (AddMonoidHom.fst H₁ H₂).comp (AddMonoidHom.inl H₁ H₂) = AddMonoidHom.id H₁ := rfl
      have h2 : (AddMonoidHom.snd H₁ H₂).comp (AddMonoidHom.inl H₁ H₂) = 0 := rfl
      have h3 : (AddMonoidHom.fst H₁ H₂).comp (AddMonoidHom.inr H₁ H₂) = 0 := rfl
      have h4 : (AddMonoidHom.snd H₁ H₂).comp (AddMonoidHom.inr H₁ H₂) = AddMonoidHom.id H₂ := rfl
      simp [h1, h2, h3, h4]
  map_add' x y := Prod.ext (map_add _ x y) (map_add _ x y)

variable {H₁ H₂ I}

@[simp, grind =]
theorem harr2ProdEquiv_apply (x : Harr2 (H₁ × H₂) I) : harr2ProdEquiv H₁ H₂ I x =
    (harr2Comap (AddMonoidHom.inl H₁ H₂) x, harr2Comap (AddMonoidHom.inr H₁ H₂) x) := rfl

@[simp, grind =]
theorem harr2ProdEquiv_symm_apply (p : Harr2 H₁ I × Harr2 H₂ I) :
    (harr2ProdEquiv H₁ H₂ I).symm p =
      harr2Comap (AddMonoidHom.fst H₁ H₂) p.1 + harr2Comap (AddMonoidHom.snd H₁ H₂) p.2 := rfl

/-- Evaluation of `harr2ProdEquiv` on a cocycle class `Harr2.mk β`. -/
theorem harr2ProdEquiv_mk (β : harrisonTwoCocycles (H₁ × H₂) I) :
    harr2ProdEquiv H₁ H₂ I (Harr2.mk β) =
      (Harr2.mk (harrisonTwoCocyclesComap (AddMonoidHom.inl H₁ H₂) β),
        Harr2.mk (harrisonTwoCocyclesComap (AddMonoidHom.inr H₁ H₂) β)) := rfl

end Harr2Additivity

section Harr2Pi

universe u

/-- Finite-product additivity of second Harrison cohomology:
$\mathrm{Harr}^2(\prod_{i : \mathrm{Fin}\,n} H_i, I) \simeq_+
\prod_{i : \mathrm{Fin}\,n} \mathrm{Harr}^2(H_i, I)$. -/
def harr2PiEquiv {n : ℕ} (H : Fin n → Type u) [∀ i, AddCommMonoid (H i)]
    (I : Type*) [AddCommGroup I] : Harr2 (∀ i, H i) I ≃+ (∀ i, Harr2 (H i) I) where
  toFun x i := harr2Comap (AddMonoidHom.single H i) x
  invFun f := ∑ i : Fin n, harr2Comap (Pi.evalAddMonoidHom H i) (f i)
  left_inv := by
    suffices h : ∀ (m : ℕ) (F : Fin m → Type u) [∀ i, AddCommMonoid (F i)]
        (x : Harr2 (∀ i, F i) I), ∑ i : Fin m, harr2Comap (Pi.evalAddMonoidHom F i)
          (harr2Comap (AddMonoidHom.single F i) x) = x from h n H
    intro m; induction m with
    | zero =>
      intro F _ x
      have hz : harr2Comap (AddMonoidHom.id (∀ i : Fin 0, F i)) x = 0 := by
        rw [show AddMonoidHom.id (∀ i : Fin 0, F i) = 0 from
          AddMonoidHom.ext fun _ ↦ funext fun i ↦ i.elim0, harr2Comap_zero, AddMonoidHom.zero_apply]
      rw [Finset.sum_eq_zero (fun i _ ↦ i.elim0), ← hz, harr2Comap_id, AddMonoidHom.id_apply]
    | succ m ih =>
      intro F _ x; let T := ∀ j : Fin m, F j.succ
      let e : (∀ i : Fin (m + 1), F i) ≃+ F 0 × T :=
        { toFun := fun f ↦ (f 0, fun j ↦ f j.succ), invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
          right_inv := fun ⟨_, _⟩ ↦ rfl, map_add' := fun _ _ ↦ rfl }
      have hsplit : harr2Comap e.toAddMonoidHom (harr2Comap (AddMonoidHom.fst (F 0) T)
            (harr2Comap (AddMonoidHom.inl (F 0) T) (harr2Comap e.symm.toAddMonoidHom x))) +
          harr2Comap e.toAddMonoidHom (harr2Comap (AddMonoidHom.snd (F 0) T)
            (harr2Comap (AddMonoidHom.inr (F 0) T) (harr2Comap e.symm.toAddMonoidHom x))) = x := by
        rw [← map_add]
        change harr2Comap e.toAddMonoidHom ((harr2ProdEquiv (F 0) T I).symm
          (harr2ProdEquiv (F 0) T I (harr2Comap e.symm.toAddMonoidHom x))) = x
        rw [(harr2ProdEquiv (F 0) T I).symm_apply_apply, ← AddMonoidHom.comp_apply,
          ← harr2Comap_comp, show e.symm.toAddMonoidHom.comp e.toAddMonoidHom = AddMonoidHom.id _
            from AddMonoidHom.ext fun f ↦ e.left_inv f, harr2Comap_id, AddMonoidHom.id_apply]
      have h0 : harr2Comap e.toAddMonoidHom (harr2Comap (AddMonoidHom.fst (F 0) T)
            (harr2Comap (AddMonoidHom.inl (F 0) T) (harr2Comap e.symm.toAddMonoidHom x))) =
          harr2Comap (Pi.evalAddMonoidHom F 0) (harr2Comap (AddMonoidHom.single F 0) x) := by
        simp only [← AddMonoidHom.comp_apply, ← harr2Comap_comp]
        rw [show (((e.symm.toAddMonoidHom.comp (AddMonoidHom.inl (F 0) T)).comp
              (AddMonoidHom.fst (F 0) T)).comp e.toAddMonoidHom) =
            (AddMonoidHom.single F 0).comp (Pi.evalAddMonoidHom F 0) from
          AddMonoidHom.ext fun _ ↦ funext fun i ↦
            Fin.cases (by simp [e]) (fun _ ↦ by simp [e]; rfl) i]
      have htail : harr2Comap e.toAddMonoidHom (harr2Comap (AddMonoidHom.snd (F 0) T)
            (harr2Comap (AddMonoidHom.inr (F 0) T) (harr2Comap e.symm.toAddMonoidHom x))) =
          ∑ j : Fin m, harr2Comap (Pi.evalAddMonoidHom F j.succ)
            (harr2Comap (AddMonoidHom.single F j.succ) x) := by
        rw [← ih (fun j ↦ F j.succ)
          (harr2Comap (AddMonoidHom.inr (F 0) T) (harr2Comap e.symm.toAddMonoidHom x)),
          map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [← AddMonoidHom.comp_apply, ← harr2Comap_comp]
        have hc : (((((e.symm.toAddMonoidHom.comp (AddMonoidHom.inr (F 0) T)).comp
              (AddMonoidHom.single (fun j ↦ F j.succ) j)).comp
              (Pi.evalAddMonoidHom (fun j ↦ F j.succ) j)).comp
              (AddMonoidHom.snd (F 0) T)).comp e.toAddMonoidHom) =
            (AddMonoidHom.single F j.succ).comp (Pi.evalAddMonoidHom F j.succ) := by
          refine AddMonoidHom.ext fun f ↦ funext fun i ↦ Fin.cases (by simp [e]) (fun k ↦ ?_) i
          by_cases hk : k = j
          · subst hk; simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_comp,
              AddMonoidHom.coe_ofClass, AddMonoidHom.coe_snd, Function.comp_apply,
              Pi.evalAddMonoidHom_apply, AddMonoidHom.inr_apply, AddMonoidHom.coe_single,
              Pi.single_eq_same]; exact Pi.single_eq_same (M := fun j ↦ F j.succ) k (f k.succ)
          · simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_comp,
              AddMonoidHom.coe_ofClass, AddMonoidHom.coe_snd, Function.comp_apply,
              Pi.evalAddMonoidHom_apply, AddMonoidHom.inr_apply, AddMonoidHom.coe_single,
              Pi.single_eq_of_ne (Fin.succ_inj.not.mpr hk)]
            exact Pi.single_eq_of_ne (M := fun j ↦ F j.succ) hk (f j.succ)
        rw [hc]
      rw [Fin.sum_univ_succ, ← h0, ← htail, hsplit]
  right_inv f := funext fun j ↦ by
    dsimp only; rw [map_sum]
    have hterm : ∀ i : Fin n, harr2Comap (AddMonoidHom.single H j)
        (harr2Comap (Pi.evalAddMonoidHom H i) (f i)) = if i = j then f j else 0 := fun i ↦ by
      rw [← AddMonoidHom.comp_apply, ← harr2Comap_comp]
      by_cases hij : i = j
      · subst hij; simp [show (Pi.evalAddMonoidHom H i).comp (AddMonoidHom.single H i) =
          AddMonoidHom.id (H i) from AddMonoidHom.ext fun _ ↦ by simp]
      · simp [show (Pi.evalAddMonoidHom H i).comp (AddMonoidHom.single H j) = 0
          from AddMonoidHom.ext fun _ ↦ by simp [hij], hij]
    simp [hterm]
  map_add' x y := funext fun i ↦ map_add _ x y

@[simp, grind =]
theorem harr2PiEquiv_apply {n : ℕ} (H : Fin n → Type*) [∀ i, AddCommMonoid (H i)]
    (I : Type*) [AddCommGroup I] (x : Harr2 (∀ i, H i) I) (i : Fin n) :
    harr2PiEquiv H I x i = harr2Comap (AddMonoidHom.single H i) x := rfl

@[simp, grind =]
theorem harr2PiEquiv_symm_apply {n : ℕ} (H : Fin n → Type*) [∀ i, AddCommMonoid (H i)]
    (I : Type*) [AddCommGroup I] (f : ∀ i, Harr2 (H i) I) :
    (harr2PiEquiv H I).symm f = ∑ i : Fin n, harr2Comap (Pi.evalAddMonoidHom H i) (f i) := rfl

end Harr2Pi

/-! ### 5. Cyclic groups `ZMod d` -/

section ZModHarrison

private lemma sum_Ico_eq_range_sub {I : Type*} [AddCommGroup I] (f : ℕ → I) (hf0 : f 0 = 0)
    (i j : ℕ) : (∑ k ∈ Finset.Ico j (i + j), f k) - (∑ k ∈ Finset.Ico 1 i, f k) =
      (∑ k ∈ Finset.range (i + j), f k) - (∑ k ∈ Finset.range i, f k) -
        (∑ k ∈ Finset.range j, f k) := by
  have h1 : ∑ k ∈ Finset.range (i + j), f k =
      (∑ k ∈ Finset.range j, f k) + ∑ k ∈ Finset.Ico j (i + j), f k := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      Finset.sum_Ico_consecutive f (Nat.zero_le j) (Nat.le_add_left j i)]
  have h2 : ∑ k ∈ Finset.range i, f k = ∑ k ∈ Finset.Ico 1 i, f k := by
    rcases i with _ | m
    · simp
    · rw [← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive f (Nat.zero_le 1) (Nat.succ_le_succ (Nat.zero_le m))]
      simp [hf0]
  rw [h1, h2]; abel

private lemma sum_range_diff_periodic_left {I : Type*} [AddCommGroup I] {d : ℕ} (f : ℕ → I)
    (hper : ∀ k, f (k + d) = f k) (i j : ℕ) :
    (∑ k ∈ Finset.range (i + j), f k) - (∑ k ∈ Finset.range i, f k) -
        (∑ k ∈ Finset.range j, f k) = (∑ k ∈ Finset.range (i % d + j), f k) -
      (∑ k ∈ Finset.range (i % d), f k) - (∑ k ∈ Finset.range j, f k) := by
  have hadd : ∀ n, ∑ k ∈ Finset.range (n + d), f k =
      (∑ k ∈ Finset.range n, f k) + ∑ k ∈ Finset.range d, f k := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_add, Finset.sum_range_succ, Finset.sum_range_succ, ih, hper n]; abel
  have hmul : ∀ q a b, (∑ k ∈ Finset.range (a + d * q + b), f k) -
        (∑ k ∈ Finset.range (a + d * q), f k) - (∑ k ∈ Finset.range b, f k) =
      (∑ k ∈ Finset.range (a + b), f k) - (∑ k ∈ Finset.range a, f k) -
        (∑ k ∈ Finset.range b, f k) := fun q ↦ by
    induction q with
    | zero => intro a b; simp
    | succ q ih =>
      intro a b; rw [Nat.mul_succ, ← add_assoc, show a + d * q + d + b = (a + d * q + b) + d by
        omega, hadd (a + d * q + b), hadd (a + d * q), ← ih a b]; abel
  simpa [show i % d + d * (i / d) = i by rw [add_comm]; exact Nat.div_add_mod i d] using
    hmul (i / d) (i % d) j

/-- Characterization of normalized symmetric Harrison $2$-cocycles on $\mathbb{Z}/d\mathbb{Z}$
($d \neq 0$) in terms of the values $\beta(1, k)$. -/
theorem mem_harrisonTwoCocycles_zmod_iff {d : ℕ} [NeZero d] {I : Type*} [AddCommGroup I]
    {β : pointedSymmTwoCochains (ZMod d) I} : β ∈ harrisonTwoCocycles (ZMod d) I ↔
      ∀ i j : ℕ, 1 ≤ i → i < d → 1 ≤ j → j < d → β.val ((i : ZMod d), (j : ZMod d)) =
        (∑ k ∈ Finset.Ico j (i + j), β.val (1, (k : ZMod d))) -
          (∑ k ∈ Finset.Ico 1 i, β.val (1, (k : ZMod d))) := by
  let f : ℕ → I := fun k ↦ β.val (1, (k : ZMod d))
  have hβ0 := (mem_pointedSymmTwoCochains_iff.mp β.property).1
  have hf0 : f 0 = 0 := by simpa [f] using (hβ0 1).2
  have hper : ∀ k, f (k + d) = f k := fun k ↦ by simp [f]
  constructor
  · intro hcoc
    have hrec : ∀ i j : ℕ, β.val ((i : ZMod d), (j : ZMod d)) = (∑ k ∈ Finset.range (i + j), f k) -
        (∑ k ∈ Finset.range i, f k) - (∑ k ∈ Finset.range j, f k) := by
      intro i; induction i with
      | zero => intro j; simp [(hβ0 (j : ZMod d)).1]
      | succ i ih =>
        intro j; have hc := (mem_harrisonTwoCocycles_iff.mp hcoc) 1 (i : ZMod d) (j : ZMod d)
        have hstep : β.val (((i + 1 : ℕ) : ZMod d), (j : ZMod d)) =
            β.val ((i : ZMod d), (j : ZMod d)) + f (i + j) - f i := by
          rw [show (1 : ZMod d) + (i : ZMod d) = ((i + 1 : ℕ) : ZMod d) by push_cast; rw [add_comm],
            show (i : ZMod d) + (j : ZMod d) = ((i + j : ℕ) : ZMod d) by push_cast; rfl] at hc
          apply sub_eq_zero.mp; rw [← neg_zero, ← hc]; simp only [f]; abel
        rw [hstep, ih j, show i + 1 + j = (i + j) + 1 by omega,
          Finset.sum_range_succ f (i + j), Finset.sum_range_succ f i]; abel
    intro i j _ _ _ _; rw [hrec i j, sum_Ico_eq_range_sub f hf0 i j]
  · intro hform
    have hlt : ∀ i j : ℕ, i < d → j < d → β.val ((i : ZMod d), (j : ZMod d)) =
        (∑ k ∈ Finset.range (i + j), f k) - (∑ k ∈ Finset.range i, f k) -
          (∑ k ∈ Finset.range j, f k) := fun i j hi hj ↦ by
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [(hβ0 (j : ZMod d)).1]
      · rcases eq_or_ne j 0 with rfl | hj0
        · simp [(hβ0 (i : ZMod d)).2]
        · rw [hform i j (Nat.pos_of_ne_zero hi0) hi (Nat.pos_of_ne_zero hj0) hj,
            sum_Ico_eq_range_sub f hf0 i j]
    have hall : ∀ i j : ℕ, β.val ((i : ZMod d), (j : ZMod d)) = (∑ k ∈ Finset.range (i + j), f k) -
        (∑ k ∈ Finset.range i, f k) - (∑ k ∈ Finset.range j, f k) := fun i j ↦ by
      rw [show ((i : ZMod d), (j : ZMod d)) = (((i % d : ℕ) : ZMod d), ((j % d : ℕ) : ZMod d))
          by simp [ZMod.natCast_mod],
        hlt (i % d) (j % d) (Nat.mod_lt i (NeZero.pos d)) (Nat.mod_lt j (NeZero.pos d)),
        sum_range_diff_periodic_left f hper i j]
      have hsym : ∀ a b, (∑ k ∈ Finset.range (a + b), f k) - (∑ k ∈ Finset.range a, f k) -
            (∑ k ∈ Finset.range b, f k) = (∑ k ∈ Finset.range (b + a), f k) -
            (∑ k ∈ Finset.range b, f k) - (∑ k ∈ Finset.range a, f k) := fun a b ↦ by
        rw [add_comm a b]; abel
      rw [hsym (i % d) (j % d), ← sum_range_diff_periodic_left f hper j (i % d), hsym j (i % d)]
    rw [mem_harrisonTwoCocycles_iff]; intro x y z
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← ZMod.natCast_zmod_val z,
      show ((x.val : ℕ) : ZMod d) + ((y.val : ℕ) : ZMod d) = (((x.val + y.val : ℕ)) : ZMod d)
        by push_cast; rfl,
      show ((y.val : ℕ) : ZMod d) + ((z.val : ℕ) : ZMod d) = (((y.val + z.val : ℕ)) : ZMod d)
        by push_cast; rfl, hall, hall, hall, hall, add_assoc]; abel

/-- Uniqueness of cyclic Harrison $2$-cocycles: two cocycles on $\mathbb{Z}/d\mathbb{Z}$
($d \neq 0$) agreeing on $(1, k)$ for all $1 \le k < d$ are equal. -/
theorem harrisonTwoCocycles_zmod_ext {d : ℕ} [NeZero d] {I : Type*} [AddCommGroup I]
    {α β : harrisonTwoCocycles (ZMod d) I}
    (h : ∀ k : ℕ, 1 ≤ k → k < d →
        α.val.val (1, (k : ZMod d)) = β.val.val (1, (k : ZMod d))) : α = β := by
  have hall1 : ∀ k : ℕ, α.val.val (1, (k : ZMod d)) = β.val.val (1, (k : ZMod d)) := fun k ↦ by
    rw [← ZMod.natCast_mod k d]
    rcases eq_or_ne (k % d) 0 with hk0 | hk0
    · rw [hk0, Nat.cast_zero]; exact
        ((mem_pointedSymmTwoCochains_iff.mp α.val.property).1 1).2.trans
        ((mem_pointedSymmTwoCochains_iff.mp β.val.property).1 1).2.symm
    · exact h (k % d) (Nat.pos_of_ne_zero hk0) (Nat.mod_lt k (NeZero.pos d))
  ext ⟨x, y⟩; rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
  rcases eq_or_ne x.val 0 with hx0 | hx0
  · rw [hx0, Nat.cast_zero]; exact ((mem_pointedSymmTwoCochains_iff.mp α.val.property).1 _).1.trans
      ((mem_pointedSymmTwoCochains_iff.mp β.val.property).1 _).1.symm
  · rcases eq_or_ne y.val 0 with hy0 | hy0
    · rw [hy0, Nat.cast_zero]; exact
        ((mem_pointedSymmTwoCochains_iff.mp α.val.property).1 _).2.trans
        ((mem_pointedSymmTwoCochains_iff.mp β.val.property).1 _).2.symm
    · rw [(mem_harrisonTwoCocycles_zmod_iff.mp α.property) x.val y.val
        (Nat.pos_of_ne_zero hx0) x.val_lt
          (Nat.pos_of_ne_zero hy0) y.val_lt,
        (mem_harrisonTwoCocycles_zmod_iff.mp β.property) x.val y.val
            (Nat.pos_of_ne_zero hx0) x.val_lt
          (Nat.pos_of_ne_zero hy0) y.val_lt]; simp [hall1]

/-- Canonical cyclic Harrison $2$-cocycle generator $\beta_{k, d}(\gamma)$ on
$\mathbb{Z}/d\mathbb{Z}$ ($2 \le d$, $1 \le k < d$): value $\gamma$ at $(1, k)$, $0$ at
$(1, j)$ for $j \neq k$. -/
def betaGen (d k : ℕ) (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkd : k < d) {I : Type*} [AddCommGroup I] :
    I →+ harrisonTwoCocycles (ZMod d) I where
  toFun γ :=
    have : NeZero d := ⟨by omega⟩
    let βp : pointedSymmTwoCochains (ZMod d) I :=
      ⟨fun p ↦
        if 0 < p.1.val ∧ p.1.val ≤ k ∧ 0 < p.2.val ∧ p.2.val ≤ k ∧ k < p.1.val + p.2.val then γ
        else if k < p.1.val ∧ k < p.2.val ∧ p.1.val + p.2.val ≤ k + d then -γ else 0, by
        rw [mem_pointedSymmTwoCochains_iff]
        refine ⟨fun x ↦ ⟨by simp [ZMod.val_zero, show ¬ k < 0 by omega],
          by simp [ZMod.val_zero, show ¬ k < 0 by omega]⟩, fun x y ↦ by
          dsimp only
          simp only [show (0 < x.val ∧ x.val ≤ k ∧ 0 < y.val ∧ y.val ≤ k ∧ k < x.val + y.val) ↔
              (0 < y.val ∧ y.val ≤ k ∧ 0 < x.val ∧ x.val ≤ k ∧ k < y.val + x.val) by omega,
            show (k < x.val ∧ k < y.val ∧ x.val + y.val ≤ k + d) ↔
              (k < y.val ∧ k < x.val ∧ y.val + x.val ≤ k + d) by omega]⟩⟩
    ⟨βp, by
      let F : ℕ → I := fun m ↦ (if k < m % d then γ else 0) + (m / d) • γ
      have hFmul : ∀ a q, F (a + d * q) = F a + q • γ := fun a q ↦ by
        simp only [F, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega : 0 < d),
          add_nsmul]; abel
      have hβF : ∀ x y : ZMod d, βp.val (x, y) = F (x.val + y.val) - F x.val - F y.val :=
          fun x y ↦ by
        have hx := x.val_lt; have hy := y.val_lt
        have hFxy : F (x.val + y.val) =
            (if k < x.val + y.val then γ else 0) + (if k + d < x.val + y.val then γ else 0) := by
          by_cases hlt : x.val + y.val < d
          · simp [F, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt,
              show ¬ k + d < x.val + y.val by omega]
          · have hmod : (x.val + y.val) % d = x.val + y.val - d := by
              conv_lhs => rw [show x.val + y.val = (x.val + y.val - d) + d by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hdiv : (x.val + y.val) / d = 1 := by
              conv_lhs => rw [show x.val + y.val = (x.val + y.val - d) + d by omega]
              rw [Nat.add_div_right _ (by omega : 0 < d), Nat.div_eq_of_lt (by omega)]
            simp only [F, hmod, hdiv, one_nsmul, show k < x.val + y.val by omega,
              show k < x.val + y.val - d ↔ k + d < x.val + y.val by omega, ↓reduceIte]; abel
        change (if 0 < x.val ∧ x.val ≤ k ∧ 0 < y.val ∧ y.val ≤ k ∧ k < x.val + y.val then γ
          else if k < x.val ∧ k < y.val ∧ x.val + y.val ≤ k + d then -γ else 0) = _
        rw [hFxy]; simp only [F, Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hy,
          Nat.div_eq_of_lt hy, zero_nsmul, add_zero]
        by_cases hx1 : x.val ≤ k <;> by_cases hy1 : y.val ≤ k
        · by_cases hsum : k < x.val + y.val
          · simp only [show 0 < x.val by omega, hx1, show 0 < y.val by omega, hy1, hsum,
              show ¬ k + d < x.val + y.val by omega, show ¬ k < x.val by omega,
              show ¬ k < y.val by omega, and_self, ↓reduceIte]; abel
          · simp only [hsum, show ¬ k + d < x.val + y.val by omega, show ¬ k < x.val by omega,
              show ¬ k < y.val by omega, and_false, false_and, ↓reduceIte]; abel
        · simp only [hx1, hy1, show k < x.val + y.val by omega, show ¬ k + d < x.val + y.val by
            omega, show ¬ k < x.val by omega, show k < y.val by omega, and_false, false_and,
            ↓reduceIte]; abel
        · simp only [hx1, hy1, show k < x.val + y.val by omega, show ¬ k + d < x.val + y.val by
            omega, show k < x.val by omega, show ¬ k < y.val by omega, and_false, false_and,
            ↓reduceIte]; abel
        · by_cases hle : x.val + y.val ≤ k + d
          · simp only [hx1, hy1, show k < x.val + y.val by omega, hle, show k < x.val by omega,
              show k < y.val by omega, show ¬ k + d < x.val + y.val by omega,
              and_self, and_false, false_and, ↓reduceIte]; abel
          · simp only [hx1, hy1, show k < x.val + y.val by omega, hle, show k < x.val by omega,
              show k < y.val by omega, show k + d < x.val + y.val by omega,
              and_false, false_and, ↓reduceIte]; abel
      rw [mem_harrisonTwoCocycles_iff]; intro a b c
      have hshift : ∀ u v : ZMod d, ∀ w : ℕ,
          F ((u + v).val + w) - F (u + v).val = F (u.val + v.val + w) - F (u.val + v.val) := by
        intro u v w
        have hq : (u + v).val + d * ((u.val + v.val) / d) = u.val + v.val := by
          rw [ZMod.val_add]; exact Nat.mod_add_div (u.val + v.val) d
        have e1 := hFmul ((u + v).val + w) ((u.val + v.val) / d)
        have e2 := hFmul (u + v).val ((u.val + v.val) / d)
        rw [show (u + v).val + w + d * ((u.val + v.val) / d) = u.val + v.val + w by omega] at e1
        rw [hq] at e2; rw [e1, e2]; abel
      rw [hβF b c, hβF (a + b) c, hβF a (b + c), hβF a b]
      have hgoal : (F (b.val + c.val) - F b.val - F c.val) -
            (F ((a + b).val + c.val) - F (a + b).val - F c.val) +
            (F (a.val + (b + c).val) - F a.val - F (b + c).val) -
            (F (a.val + b.val) - F a.val - F b.val) =
          (F (b.val + c.val) - F b.val - F c.val) - (F ((a + b).val + c.val) - F (a + b).val) +
            F c.val + (F ((b + c).val + a.val) - F (b + c).val) - F a.val -
            (F (a.val + b.val) - F a.val - F b.val) := by rw [add_comm a.val (b + c).val]; abel
      rw [hgoal, hshift a b c.val, hshift b c a.val,
        show b.val + c.val + a.val = a.val + b.val + c.val by omega]; abel⟩
  map_zero' := by ext ⟨h, l⟩; change (if _ then (0 : I) else if _ then -(0 : I) else 0) = 0; simp
  map_add' γ₁ γ₂ := by
    ext ⟨h, l⟩
    change (if 0 < h.val ∧ h.val ≤ k ∧ 0 < l.val ∧ l.val ≤ k ∧ k < h.val + l.val then γ₁ + γ₂
        else if k < h.val ∧ k < l.val ∧ h.val + l.val ≤ k + d then -(γ₁ + γ₂) else 0) =
      (if 0 < h.val ∧ h.val ≤ k ∧ 0 < l.val ∧ l.val ≤ k ∧ k < h.val + l.val then γ₁
        else if k < h.val ∧ k < l.val ∧ h.val + l.val ≤ k + d then -γ₁ else 0) +
      (if 0 < h.val ∧ h.val ≤ k ∧ 0 < l.val ∧ l.val ≤ k ∧ k < h.val + l.val then γ₂
        else if k < h.val ∧ k < l.val ∧ h.val + l.val ≤ k + d then -γ₂ else 0)
    by_cases h1 : 0 < h.val ∧ h.val ≤ k ∧ 0 < l.val ∧ l.val ≤ k ∧ k < h.val + l.val
    · simp only [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc]
    · by_cases h2 : k < h.val ∧ k < l.val ∧ h.val + l.val ≤ k + d
      · simp only [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
          ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc]; abel
      · simp only [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc h2, add_zero]

@[simp, grind =]
theorem betaGen_apply {d k : ℕ} (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkd : k < d)
    {I : Type*} [AddCommGroup I] (γ : I) (h l : ZMod d) :
    (betaGen d k hd hk1 hkd γ).val.val (h, l) =
      if 0 < h.val ∧ h.val ≤ k ∧ 0 < l.val ∧ l.val ≤ k ∧ k < h.val + l.val then γ
      else if k < h.val ∧ k < l.val ∧ h.val + l.val ≤ k + d then -γ else 0 := rfl

/-- Evaluation of `betaGen d k` at `(1, j)`: it equals `γ` if `j.val = k` and `0` otherwise. -/
theorem betaGen_apply_one {d k : ℕ} (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkd : k < d)
    {I : Type*} [AddCommGroup I] (γ : I) (j : ZMod d) :
    (betaGen d k hd hk1 hkd γ).val.val (1, j) = if j.val = k then γ else 0 := by
  have h1val : (1 : ZMod d).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [betaGen_apply, h1val]
  simp only [show (0 < 1 ∧ 1 ≤ k ∧ 0 < j.val ∧ j.val ≤ k ∧ k < 1 + j.val) ↔ j.val = k by omega,
    show ¬ (k < 1 ∧ k < j.val ∧ 1 + j.val ≤ k + d) by omega, ↓reduceIte]

private lemma coe_sum_harrisonTwoCocycles_apply {H I ι : Type*} [AddCommMonoid H]
    [AddCommGroup I] (s : Finset ι) (f : ι → harrisonTwoCocycles H I) (p : H × H) :
    (∑ i ∈ s, f i).val.val p = ∑ i ∈ s, (f i).val.val p := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg ((f a).val.val p + ·) ih

private lemma sum_attach_betaGen_apply_one {d j : ℕ} (hd : 2 ≤ d) (hj1 : 1 ≤ j) (hjd : j < d)
    {I : Type*} [AddCommGroup I] (c : ℕ → I) :
    (∑ k ∈ (Finset.Ico 1 d).attach,
      (betaGen d k.val hd (Finset.mem_Ico.mp k.property).1 (Finset.mem_Ico.mp k.property).2
          (c k.val)).val.val
        (1, (j : ZMod d))) = c j := by
  have hjval : ((j : ZMod d)).val = j := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjd]
  have hterm : ∀ k ∈ (Finset.Ico 1 d).attach,
      (betaGen d k.val hd (Finset.mem_Ico.mp k.property).1 (Finset.mem_Ico.mp k.property).2
          (c k.val)).val.val
        (1, (j : ZMod d)) = if k = ⟨j, Finset.mem_Ico.mpr ⟨hj1, hjd⟩⟩ then c j else 0 := by
    intro k _; rw [betaGen_apply_one, hjval]
    by_cases hkj : k = ⟨j, Finset.mem_Ico.mpr ⟨hj1, hjd⟩⟩
    · subst hkj; simp
    · simp [hkj, show j ≠ k.val from fun h ↦ hkj (Subtype.ext h.symm)]
  rw [Finset.sum_congr rfl hterm]; simp

/-- Every Harrison $2$-cocycle on $\mathbb{Z}/d\mathbb{Z}$ ($2 \le d$) expands uniquely as a sum
of the canonical generators `betaGen d k`. -/
theorem harrisonTwoCocycles_zmod_eq_sum_betaGen {d : ℕ} (hd : 2 ≤ d)
    {I : Type*} [AddCommGroup I] (β : harrisonTwoCocycles (ZMod d) I) :
    β = ∑ k ∈ (Finset.Ico 1 d).attach,
      betaGen d k.val hd (Finset.mem_Ico.mp k.property).1 (Finset.mem_Ico.mp k.property).2
        (β.val.val (1, (k.val : ZMod d))) := by
  have : NeZero d := ⟨by omega⟩
  apply harrisonTwoCocycles_zmod_ext; intro j hj1 hjd
  rw [coe_sum_harrisonTwoCocycles_apply,
    sum_attach_betaGen_apply_one hd hj1 hjd (fun m ↦ β.val.val (1, (m : ZMod d)))]

/-- Canonical pointed $1$-cochain generator $\chi_k(\gamma) \in C^1_*(\mathbb{Z}/d\mathbb{Z}, I)$
supported at $k \in \mathbb{Z}/d\mathbb{Z}$ ($1 \le k < d$). -/
def chiGen (d k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d) {I : Type*} [AddCommGroup I] :
    I →+ pointedOneCochains (ZMod d) I where
  toFun γ :=
    ⟨fun x ↦ if x = (k : ZMod d) then γ else 0, by
      rw [mem_pointedOneCochains_iff]
      have : NeZero d := ⟨by omega⟩
      have hne : (0 : ZMod d) ≠ (k : ZMod d) := fun h ↦ by
        have hv := congrArg ZMod.val h
        rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hkd] at hv; omega
      simp [hne]⟩
  map_zero' := by ext x; simp
  map_add' γ₁ γ₂ := by
    ext x; change (if x = (k : ZMod d) then γ₁ + γ₂ else 0) =
      (if x = (k : ZMod d) then γ₁ else 0) + (if x = (k : ZMod d) then γ₂ else 0)
    split_ifs <;> abel

@[simp, grind =]
theorem chiGen_apply (d k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d)
    {I : Type*} [AddCommGroup I] (γ : I) (x : ZMod d) :
    (chiGen d k hk1 hkd γ : ZMod d → I) x = if x = (k : ZMod d) then γ else 0 := rfl

private lemma zmod_natCast_eq_iff {d a b : ℕ} (ha : a < d) (hb : b < d) :
    (a : ZMod d) = (b : ZMod d) ↔ a = b :=
  ⟨fun h ↦ by
    have : NeZero d := ⟨by omega⟩
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
    exact hv, fun h ↦ h ▸ rfl⟩

/-- Coboundary of $\chi_1(\gamma)$:
$\partial_{\mathrm{v}}^{02}(\chi_1(\gamma)) = 2 \beta_{1, d}(\gamma) +
\sum_{k=2}^{d-1} \beta_{k, d}(\gamma)$. -/
theorem trivialCoboundary₁ToSymm_chiGen_one {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {I : Type*} [AddCommGroup I] (γ : I) :
    trivialCoboundary₁ToSymm (ZMod d) I (chiGen d 1 (le_refl 1) (by omega) γ) =
      (betaGen d 1 hd (le_refl 1) (by omega) γ).val +
        ∑ k ∈ (Finset.Ico 1 d).attach,
          (betaGen d k.val hd (Finset.mem_Ico.mp k.property).1
              (Finset.mem_Ico.mp k.property).2 γ).val := by
  let lhs : harrisonTwoCocycles (ZMod d) I :=
    ⟨trivialCoboundary₁ToSymm (ZMod d) I (chiGen d 1 (le_refl 1) (by omega) γ),
      trivialCoboundary₁ToSymm_mem_harrisonTwoCocycles _ _ _⟩
  let rhs : harrisonTwoCocycles (ZMod d) I := betaGen d 1 hd (le_refl 1) (by omega) γ +
    ∑ k ∈ (Finset.Ico 1 d).attach,
      betaGen d k.val hd (Finset.mem_Ico.mp k.property).1 (Finset.mem_Ico.mp k.property).2 γ
  suffices h : lhs = rhs by simpa [lhs, rhs, Subtype.ext_iff] using congrArg Subtype.val h
  apply harrisonTwoCocycles_zmod_ext; intro j hj1 hjd
  have hjval : ((j : ZMod d)).val = j := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjd]
  have h1j : (1 : ZMod d) + (j : ZMod d) ≠ (1 : ZMod d) := fun h ↦ by
    have hj0 : (j : ZMod d) = (0 : ZMod d) := by simpa using congrArg (· - (1 : ZMod d)) h
    rw [← Nat.cast_zero, zmod_natCast_eq_iff hjd (by omega)] at hj0; omega
  change (chiGen d 1 (le_refl 1) (by omega) γ).val (j : ZMod d) -
      (chiGen d 1 (le_refl 1) (by omega) γ).val (1 + (j : ZMod d)) +
      (chiGen d 1 (le_refl 1) (by omega) γ).val 1 =
    (betaGen d 1 hd (le_refl 1) (by omega) γ).val.val (1, (j : ZMod d)) +
      (∑ k ∈ (Finset.Ico 1 d).attach,
        betaGen d k.val hd (Finset.mem_Ico.mp k.property).1
            (Finset.mem_Ico.mp k.property).2 γ).val.val
        (1, (j : ZMod d))
  rw [chiGen_apply, chiGen_apply, chiGen_apply, Nat.cast_one, betaGen_apply_one, hjval,
    coe_sum_harrisonTwoCocycles_apply, sum_attach_betaGen_apply_one hd hj1 hjd (fun _ ↦ γ)]
  simp only [show ((j : ZMod d) = (1 : ZMod d)) ↔ j = 1 by
    rw [← Nat.cast_one, zmod_natCast_eq_iff hjd (by omega)], h1j, ↓reduceIte, sub_zero]

/-- Coboundary of $\chi_k(\gamma)$ for $1 < k < d$:
$\partial_{\mathrm{v}}^{02}(\chi_k(\gamma)) = \beta_{k, d}(\gamma) - \beta_{k - 1, d}(\gamma)$. -/
theorem trivialCoboundary₁ToSymm_chiGen_of_one_lt {d k : ℕ} [NeZero d] (hd : 2 ≤ d)
    (hk1 : 1 < k) (hkd : k < d) {I : Type*} [AddCommGroup I] (γ : I) :
    trivialCoboundary₁ToSymm (ZMod d) I (chiGen d k (by omega) hkd γ) =
      (betaGen d k hd (by omega) hkd γ).val -
        (betaGen d (k - 1) hd (by omega) (by omega) γ).val := by
  let lhs : harrisonTwoCocycles (ZMod d) I :=
    ⟨trivialCoboundary₁ToSymm (ZMod d) I (chiGen d k (by omega) hkd γ),
      trivialCoboundary₁ToSymm_mem_harrisonTwoCocycles _ _ _⟩
  let rhs : harrisonTwoCocycles (ZMod d) I :=
    betaGen d k hd (by omega) hkd γ - betaGen d (k - 1) hd (by omega) (by omega) γ
  suffices h : lhs = rhs by simpa [lhs, rhs, Subtype.ext_iff] using congrArg Subtype.val h
  apply harrisonTwoCocycles_zmod_ext; intro j hj1 hjd
  have hjval : ((j : ZMod d)).val = j := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjd]
  have h1ne : (1 : ZMod d) ≠ (k : ZMod d) := by
    rw [← Nat.cast_one, ne_eq, zmod_natCast_eq_iff (by omega) hkd]; omega
  have h1j : ((1 : ZMod d) + (j : ZMod d) = (k : ZMod d)) ↔ j = k - 1 := by
    have hsub : (k : ZMod d) - (1 : ZMod d) = ((k - 1 : ℕ) : ZMod d) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    exact ⟨fun h ↦ (zmod_natCast_eq_iff hjd (by omega)).mp (by rw [← hsub, ← h]; abel),
      fun h ↦ by rw [h, ← hsub]; abel⟩
  change (chiGen d k (by omega) hkd γ).val (j : ZMod d) -
      (chiGen d k (by omega) hkd γ).val (1 + (j : ZMod d)) +
      (chiGen d k (by omega) hkd γ).val 1 =
    (betaGen d k hd (by omega) hkd γ).val.val (1, (j : ZMod d)) -
      (betaGen d (k - 1) hd (by omega) (by omega) γ).val.val (1, (j : ZMod d))
  rw [chiGen_apply, chiGen_apply, chiGen_apply, betaGen_apply_one, betaGen_apply_one, hjval]
  simp only [zmod_natCast_eq_iff hjd hkd, h1j, h1ne, ↓reduceIte, add_zero]

/-- Standard cyclic Harrison $2$-cocycle $\alpha_d(\gamma) \in
Z^2_{\mathrm{Harr}}(\mathbb{Z}/d\mathbb{Z}, I)$, taking value $\gamma$ when
$h.\mathrm{val} + l.\mathrm{val} \ge d$ and $0$ otherwise. -/
def alphaCyclic (d : ℕ) (hd : 2 ≤ d) {I : Type*} [AddCommGroup I] :
    I →+ harrisonTwoCocycles (ZMod d) I where
  toFun γ :=
    have : NeZero d := ⟨by omega⟩
    let βp : pointedSymmTwoCochains (ZMod d) I :=
      ⟨fun p ↦ if d ≤ p.1.val + p.2.val then γ else 0, by
        rw [mem_pointedSymmTwoCochains_iff]
        refine ⟨fun x ↦ ⟨by simp [ZMod.val_zero, show ¬ d ≤ x.val by have := x.val_lt; omega],
          by simp [ZMod.val_zero, show ¬ d ≤ x.val by have := x.val_lt; omega]⟩,
          fun _ _ ↦ by simp [add_comm]⟩⟩
    ⟨βp, by
      have heq : βp = (betaGen d (d - 1) hd (by omega) (by omega) γ).val := by
        ext ⟨h, l⟩; change (if d ≤ h.val + l.val then γ else 0) = _; rw [betaGen_apply]
        have hh := h.val_lt; have hl := l.val_lt
        simp only [show (0 < h.val ∧ h.val ≤ d - 1 ∧ 0 < l.val ∧ l.val ≤ d - 1 ∧
            d - 1 < h.val + l.val) ↔ d ≤ h.val + l.val by omega,
          show ¬ (d - 1 < h.val ∧ d - 1 < l.val ∧ h.val + l.val ≤ d - 1 + d) by omega, ↓reduceIte]
      rw [heq]; exact (betaGen d (d - 1) hd (by omega) (by omega) γ).property⟩
  map_zero' := by ext ⟨_, _⟩; simp
  map_add' γ₁ γ₂ := by
    ext ⟨h, l⟩; change (if d ≤ h.val + l.val then γ₁ + γ₂ else 0) =
      (if d ≤ h.val + l.val then γ₁ else 0) + (if d ≤ h.val + l.val then γ₂ else 0)
    split_ifs <;> abel

@[simp, grind =]
theorem alphaCyclic_apply {d : ℕ} (hd : 2 ≤ d) {I : Type*} [AddCommGroup I]
    (γ : I) (h l : ZMod d) :
    (alphaCyclic d hd γ).val.val (h, l) = if d ≤ h.val + l.val then γ else 0 := rfl

/-- `alphaCyclic d hd` coincides with the top canonical generator `betaGen d (d - 1)`. -/
theorem alphaCyclic_eq_betaGen (d : ℕ) (hd : 2 ≤ d) {I : Type*} [AddCommGroup I] :
    alphaCyclic d hd (I := I) = betaGen d (d - 1) hd (by omega) (by omega) := by
  have : NeZero d := ⟨by omega⟩
  ext γ ⟨h, l⟩; rw [alphaCyclic_apply, betaGen_apply]
  have hh := h.val_lt; have hl := l.val_lt
  simp only [show (0 < h.val ∧ h.val ≤ d - 1 ∧ 0 < l.val ∧ l.val ≤ d - 1 ∧
      d - 1 < h.val + l.val) ↔ d ≤ h.val + l.val by omega,
    show ¬ (d - 1 < h.val ∧ d - 1 < l.val ∧ h.val + l.val ≤ d - 1 + d) by omega, ↓reduceIte]

/-- Every canonical cyclic generator `betaGen d k γ` is cohomologous to `alphaCyclic d hd γ`. -/
theorem harr2_mk_betaGen_eq_alphaCyclic {d k : ℕ} (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkd : k < d)
    {I : Type*} [AddCommGroup I] (γ : I) :
    Harr2.mk (betaGen d k hd hk1 hkd γ) = Harr2.mk (alphaCyclic d hd γ) := by
  have hbase : ∀ m, (hm1 : 1 ≤ m) → (hmd : m < d) →
      Harr2.mk (betaGen d m hd hm1 hmd γ) = Harr2.mk (betaGen d 1 hd (le_refl 1) (by omega) γ) := by
    intro m; induction m with
    | zero => intro hm1 _; omega
    | succ m ih =>
      intro _ hmd; rcases eq_or_ne m 0 with rfl | hm0
      · rfl
      · have : NeZero d := ⟨by omega⟩
        exact ((Harr2.mk_eq_mk_iff _ _).mpr ⟨chiGen d (m + 1) (by omega) hmd γ,
          trivialCoboundary₁ToSymm_chiGen_of_one_lt hd (by omega) hmd γ⟩).trans
          (ih (by omega) (by omega))
  rw [alphaCyclic_eq_betaGen d hd, hbase k hk1 hkd, hbase (d - 1) (by omega) (by omega)]

/-- The cohomology class of `alphaCyclic d hd (d • γ)` vanishes in `Harr2 (ZMod d) I`. -/
theorem harr2_mk_alphaCyclic_nsmul {d : ℕ} (hd : 2 ≤ d) {I : Type*} [AddCommGroup I] (γ : I) :
    Harr2.mk (alphaCyclic d hd (d • γ)) = 0 := by
  have : NeZero d := ⟨by omega⟩
  rw [Harr2.mk_eq_zero_iff]
  refine ⟨⟨fun x ↦ x.val • γ, by rw [mem_pointedOneCochains_iff]; simp [ZMod.val_zero]⟩, ?_⟩
  ext ⟨h, l⟩; rw [trivialCoboundary₁ToSymm_apply, alphaCyclic_apply]
  change l.val • γ - (h + l).val • γ + h.val • γ = if d ≤ h.val + l.val then d • γ else 0
  have hh := h.val_lt; have hl := l.val_lt; rw [ZMod.val_add]
  by_cases hle : d ≤ h.val + l.val
  · have hmod : (h.val + l.val) % d = h.val + l.val - d := by
      conv_lhs => rw [show h.val + l.val = (h.val + l.val - d) + d by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, ite_eq_left_iff.mpr fun h' ↦ absurd hle h']
    have hsplit : (h.val + l.val) • γ = (h.val + l.val - d) • γ + d • γ := by
      rw [← add_nsmul, Nat.sub_add_cancel hle]
    apply sub_eq_zero.mp
    rw [show l.val • γ - (h.val + l.val - d) • γ + h.val • γ - d • γ =
        (h.val • γ + l.val • γ) - ((h.val + l.val - d) • γ + d • γ) by abel,
      ← add_nsmul, hsplit, sub_self]
  · rw [Nat.mod_eq_of_lt (by omega), ite_eq_right_iff.mpr fun h' ↦ absurd h' hle, add_nsmul]; abel

/-- Explicit isomorphism $\mathrm{Harr}^2(\mathbb{Z}/d\mathbb{Z}, I) \simeq_+ I / dI$ for
$2 \le d$, whose inverse sends $[\gamma]$ to $[\alpha_d(\gamma)]$. -/
def harr2ZModEquiv (d : ℕ) (hd : 2 ≤ d) (I : Type*) [AddCommGroup I] :
    Harr2 (ZMod d) I ≃+ (I ⧸ (nsmulAddMonoidHom (α := I) d).range) :=
  let toFunHom : Harr2 (ZMod d) I →+ (I ⧸ (nsmulAddMonoidHom (α := I) d).range) :=
    QuotientAddGroup.lift (harrisonTwoCoboundaries (ZMod d) I)
      ((QuotientAddGroup.mk' (nsmulAddMonoidHom (α := I) d).range).comp
        { toFun := fun β ↦ ∑ k ∈ Finset.Ico 1 d, β.val.val (1, (k : ZMod d))
          map_zero' := by simp, map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib] })
      fun β hβ ↦ by
        have : NeZero d := ⟨by omega⟩
        rcases mem_harrisonTwoCoboundaries_iff.mp hβ with ⟨t, ht⟩
        change QuotientAddGroup.mk (∑ k ∈ Finset.Ico 1 d, β.val.val (1, (k : ZMod d))) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        have hβ0 : β.val.val (1, 0) = 0 :=
            ((mem_pointedSymmTwoCochains_iff.mp β.val.property).1 1).2
        have hsum_eq : ∑ k ∈ Finset.Ico 1 d, β.val.val (1, (k : ZMod d)) =
            ∑ x : ZMod d, β.val.val (1, x) := by
          have hrange : ∑ k ∈ Finset.range d, β.val.val (1, (k : ZMod d)) =
              ∑ x : ZMod d, β.val.val (1, x) := by
            rw [← Fin.sum_univ_eq_sum_range (fun k ↦ β.val.val (1, (k : ZMod d))) d]
            exact Fintype.sum_equiv (ZMod.finEquiv d).toEquiv _ _ fun k ↦ by
              have hk : ((ZMod.finEquiv d).toEquiv k : ZMod d) = (k.val : ZMod d) := by
                apply ZMod.val_injective; rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
                cases d with | zero => exact absurd rfl (NeZero.ne 0) | succ _ => rfl
              rw [hk]
          rw [← hrange, ← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive
            (fun k ↦ β.val.val (1, (k : ZMod d))) (Nat.zero_le 1) (by omega)]; simp [hβ0]
        rw [hsum_eq]
        have hval : ∀ x : ZMod d, β.val.val (1, x) = t.val x - t.val (1 + x) + t.val 1 := fun x ↦ by
          simpa [trivialCoboundary₁ToSymm_apply] using
            (congrFun (congrArg Subtype.val ht) (1, x)).symm
        simp_rw [hval]
        have hshift : ∑ x : ZMod d, t.val (1 + x) = ∑ x : ZMod d, t.val x :=
          Fintype.sum_equiv (Equiv.addLeft (1 : ZMod d)) (fun x ↦ t.val (1 + x)) (fun x ↦ t.val x)
            fun _ ↦ rfl
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift,
          sub_self, zero_add, Finset.sum_const, Finset.card_univ, ZMod.card]
        exact ⟨t.val 1, rfl⟩
  { toFun := toFunHom
    invFun := QuotientAddGroup.lift (nsmulAddMonoidHom (α := I) d).range
      (Harr2.mk.comp (alphaCyclic d hd)) fun _ ⟨γ, hγ⟩ ↦ hγ ▸ harr2_mk_alphaCyclic_nsmul hd γ
    left_inv := fun x ↦ by
      obtain ⟨β, rfl⟩ := Harr2.mk_surjective x
      change Harr2.mk (alphaCyclic d hd (∑ k ∈ Finset.Ico 1 d, β.val.val (1, (k : ZMod d)))) =
        Harr2.mk β
      conv_rhs => rw [harrisonTwoCocycles_zmod_eq_sum_betaGen hd β]
      rw [map_sum, map_sum, map_sum, ← Finset.sum_attach (Finset.Ico 1 d)]
      exact Finset.sum_congr rfl fun k _ ↦ (harr2_mk_betaGen_eq_alphaCyclic hd
        (Finset.mem_Ico.mp k.property).1 (Finset.mem_Ico.mp k.property).2 (β.val.val (1,
            (k.val : ZMod d)))).symm
    right_inv := fun q ↦ by
      obtain ⟨γ, rfl⟩ := QuotientAddGroup.mk_surjective q
      change QuotientAddGroup.mk (∑ k ∈ Finset.Ico 1 d,
        (alphaCyclic d hd γ).val.val (1, (k : ZMod d))) = QuotientAddGroup.mk γ
      have h1val : (1 : ZMod d).val = 1 := by
        rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hterm : ∀ k ∈ Finset.Ico 1 d,
          (alphaCyclic d hd γ).val.val (1, (k : ZMod d)) = if k = d - 1 then γ else 0 :=
              fun k hk ↦ by
        have hk1 := (Finset.mem_Ico.mp hk).1; have hkd := (Finset.mem_Ico.mp hk).2
        rw [alphaCyclic_apply, h1val, ZMod.val_natCast, Nat.mod_eq_of_lt hkd]
        simp only [show d ≤ 1 + k ↔ k = d - 1 by omega]
      have hmem : d - 1 ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.Ico 1 d) (d - 1)]
      simp only [hmem, ↓reduceIte]
    map_add' := toFunHom.map_add' }

@[simp, grind =]
theorem harr2ZModEquiv_mk {d : ℕ} (hd : 2 ≤ d) {I : Type*} [AddCommGroup I]
    (β : harrisonTwoCocycles (ZMod d) I) : harr2ZModEquiv d hd I (Harr2.mk β) =
      QuotientAddGroup.mk (∑ k ∈ Finset.Ico 1 d, β.val.val (1, (k : ZMod d))) := rfl

@[simp, grind =]
theorem harr2ZModEquiv_symm_mk {d : ℕ} (hd : 2 ≤ d) {I : Type*} [AddCommGroup I] (γ : I) :
    (harr2ZModEquiv d hd I).symm (QuotientAddGroup.mk γ) = Harr2.mk (alphaCyclic d hd γ) := rfl

/-- `harr2ZModEquiv` identifies the cohomology class of `alphaCyclic d hd γ` with `[γ] ∈ I / dI`.
-/
theorem harr2ZModEquiv_mk_alphaCyclic {d : ℕ} (hd : 2 ≤ d) {I : Type*} [AddCommGroup I] (γ : I) :
    harr2ZModEquiv d hd I (Harr2.mk (alphaCyclic d hd γ)) = QuotientAddGroup.mk γ := by
  rw [← harr2ZModEquiv_symm_mk hd γ, AddEquiv.apply_symm_apply]

end ZModHarrison

/-! ### 6. Direct sum of cyclic groups `∀ i : Fin n, ZMod (d i)` -/

section PiZModHarrison

/-- Standard symmetric Harrison $2$-cocycle $\alpha_{\gamma_1, \dots, \gamma_n}$ on
$\prod_{i : \mathrm{Fin}\,n} \mathbb{Z}/d_i\mathbb{Z}$ ($d_i \ge 2$). -/
def stdSymmCocycle {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i) {I : Type*} [AddCommGroup I] :
    (Fin n → I) →+ harrisonTwoCocycles (∀ i, ZMod (d i)) I where
  toFun γ := ∑ i : Fin n,
    harrisonTwoCocyclesComap (Pi.evalAddMonoidHom (fun j ↦ ZMod (d j)) i)
      (alphaCyclic (d i) (hd i) (γ i))
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

@[simp, grind =]
theorem stdSymmCocycle_apply {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i)
    {I : Type*} [AddCommGroup I] (γ : Fin n → I) (h l : ∀ i, ZMod (d i)) :
    (stdSymmCocycle d hd γ).val.val (h, l) =
      ∑ i : Fin n, if d i ≤ (h i).val + (l i).val then γ i else 0 := by
  change (∑ i : Fin n,
    harrisonTwoCocyclesComap (Pi.evalAddMonoidHom (fun j ↦ ZMod (d j)) i)
      (alphaCyclic (d i) (hd i) (γ i))).val.val (h, l) = _
  rw [coe_sum_harrisonTwoCocycles_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Evaluation of `stdSymmCocycle` on two elements supported in the same coordinate `i`. -/
theorem stdSymmCocycle_apply_single {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i)
    {I : Type*} [AddCommGroup I] (γ : Fin n → I) (i : Fin n) (a b : ZMod (d i)) :
    (stdSymmCocycle d hd γ).val.val
        (Pi.single (M := fun j ↦ ZMod (d j)) i a, Pi.single (M := fun j ↦ ZMod (d j)) i b) =
      if d i ≤ a.val + b.val then γ i else 0 := by
  rw [stdSymmCocycle_apply]
  have hterm : ∀ j : Fin n,
      (if d j ≤ (Pi.single (M := fun k ↦ ZMod (d k)) i a j).val +
          (Pi.single (M := fun k ↦ ZMod (d k)) i b j).val then γ j else 0) =
      if j = i then (if d i ≤ a.val + b.val then γ i else 0) else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · have hdj := hd j; simp [ZMod.val_zero, show ¬ d j ≤ 0 by omega, hji]
  simp [hterm]

/-- `stdSymmCocycle` vanishes on `(Pi.single i a, Pi.single i b)` whenever `a.val + b.val < d i`.
-/
theorem stdSymmCocycle_apply_single_of_lt {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i)
    {I : Type*} [AddCommGroup I] (γ : Fin n → I) (i : Fin n) {a b : ZMod (d i)}
    (hab : a.val + b.val < d i) :
    (stdSymmCocycle d hd γ).val.val
      (Pi.single (M := fun j ↦ ZMod (d j)) i a, Pi.single (M := fun j ↦ ZMod (d j)) i b) = 0 := by
  rw [stdSymmCocycle_apply_single]; simp only [show ¬ d i ≤ a.val + b.val by omega, ↓reduceIte]

/-- `stdSymmCocycle` evaluates to `γ i` on `(e_i, (d i - 1) • e_i)`. -/
theorem stdSymmCocycle_apply_single_pred {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i)
    {I : Type*} [AddCommGroup I] (γ : Fin n → I) (i : Fin n) :
    (stdSymmCocycle d hd γ).val.val
      (Pi.single (M := fun j ↦ ZMod (d j)) i (1 : ZMod (d i)),
        Pi.single (M := fun j ↦ ZMod (d j)) i ((d i - 1 : ℕ) : ZMod (d i))) = γ i := by
  have hdi := hd i
  have h1val : (1 : ZMod (d i)).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hpval : (((d i - 1 : ℕ) : ZMod (d i))).val = d i - 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [stdSymmCocycle_apply_single, h1val, hpval]
  simp only [show d i ≤ 1 + (d i - 1) by omega, ↓reduceIte]

/-- `stdSymmCocycle` vanishes on pairs `(h, l)` with coordinatewise disjoint supports. -/
theorem stdSymmCocycle_apply_disjoint {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i)
    {I : Type*} [AddCommGroup I] (γ : Fin n → I) {h l : ∀ i, ZMod (d i)}
    (hdisj : ∀ i, h i = 0 ∨ l i = 0) :
    (stdSymmCocycle d hd γ).val.val (h, l) = 0 := by
  rw [stdSymmCocycle_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have : NeZero (d i) := ⟨by have := hd i; omega⟩
  rcases hdisj i with hi | hi
  · rw [hi, ZMod.val_zero, zero_add]; simp only [not_le.mpr (l i).val_lt, ↓reduceIte]
  · rw [hi, ZMod.val_zero, add_zero]; simp only [not_le.mpr (h i).val_lt, ↓reduceIte]

/-- Explicit isomorphism
$\mathrm{Harr}^2(\prod_{i : \mathrm{Fin}\,n} \mathbb{Z}/d_i\mathbb{Z}, I) \simeq_+
\prod_{i : \mathrm{Fin}\,n} (I / d_i I)$ for $d_i \ge 2$. -/
def harr2PiZModEquiv {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i) (I : Type*) [AddCommGroup I] :
    Harr2 (∀ i, ZMod (d i)) I ≃+ (∀ i, I ⧸ (nsmulAddMonoidHom (α := I) (d i)).range) :=
  (harr2PiEquiv (fun i ↦ ZMod (d i)) I).trans
    (AddEquiv.piCongrRight fun i ↦ harr2ZModEquiv (d i) (hd i) I)

@[simp, grind =]
theorem harr2PiZModEquiv_apply {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i)
    (I : Type*) [AddCommGroup I] (x : Harr2 (∀ i, ZMod (d i)) I) (i : Fin n) :
    harr2PiZModEquiv d hd I x i =
      harr2ZModEquiv (d i) (hd i) I
        (harr2Comap (AddMonoidHom.single (fun j ↦ ZMod (d j)) i) x) := rfl

@[simp]
theorem harr2PiZModEquiv_symm_mk {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i)
    {I : Type*} [AddCommGroup I] (γ : Fin n → I) :
    (harr2PiZModEquiv d hd I).symm (fun i ↦ QuotientAddGroup.mk (γ i)) =
      Harr2.mk (stdSymmCocycle d hd γ) := by
  change (harr2PiEquiv (fun i ↦ ZMod (d i)) I).symm
      (fun i ↦ (harr2ZModEquiv (d i) (hd i) I).symm (QuotientAddGroup.mk (γ i))) = _
  simp only [harr2ZModEquiv_symm_mk, harr2PiEquiv_symm_apply, harr2Comap_mk, ← map_sum]; rfl

/-- `harr2PiZModEquiv` identifies the class of `stdSymmCocycle d hd γ` with `i ↦ [γ i]`. -/
theorem harr2PiZModEquiv_mk_stdSymmCocycle {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i)
    {I : Type*} [AddCommGroup I] (γ : Fin n → I) (i : Fin n) :
    harr2PiZModEquiv d hd I (Harr2.mk (stdSymmCocycle d hd γ)) i = QuotientAddGroup.mk (γ i) := by
  rw [← harr2PiZModEquiv_symm_mk d hd γ, AddEquiv.apply_symm_apply]

/-- Every cohomology class in $\mathrm{Harr}^2(\prod_{i : \mathrm{Fin}\,n}
\mathbb{Z}/d_i\mathbb{Z}, I)$ is represented by a standard symmetric cocycle
`stdSymmCocycle d hd γ`. -/
theorem surjective_harr2_mk_stdSymmCocycle {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i)
    {I : Type*} [AddCommGroup I] :
    Function.Surjective (Harr2.mk.comp (stdSymmCocycle d hd (I := I))) := by
  intro x; let q := harr2PiZModEquiv d hd I x
  choose γ hγ using fun i ↦ QuotientAddGroup.mk_surjective (q i)
  refine ⟨γ, ?_⟩; change Harr2.mk (stdSymmCocycle d hd γ) = x
  rw [← harr2PiZModEquiv_symm_mk d hd γ,
    show (fun i ↦ QuotientAddGroup.mk (γ i)) = q from funext hγ]
  exact (harr2PiZModEquiv d hd I).symm_apply_apply x

/-- Every Harrison $2$-cocycle on $\prod_{i : \mathrm{Fin}\,n} \mathbb{Z}/d_i\mathbb{Z}$
($d_i \ge 2$) differs from a standard symmetric cocycle `stdSymmCocycle d hd γ` by a
trivial-action $1$-coboundary. -/
theorem exists_stdSymmCocycle_add_coboundary {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i)
    {I : Type*} [AddCommGroup I] (β : harrisonTwoCocycles (∀ i, ZMod (d i)) I) :
    ∃ (γ : Fin n → I) (t : pointedOneCochains (∀ i, ZMod (d i)) I),
      β.val = (stdSymmCocycle d hd γ).val + trivialCoboundary₁ToSymm _ _ t := by
  obtain ⟨γ, hγ⟩ := surjective_harr2_mk_stdSymmCocycle d hd (Harr2.mk β)
  rcases (Harr2.mk_eq_mk_iff β (stdSymmCocycle d hd γ)).mp hγ.symm with ⟨t, ht⟩
  exact ⟨γ, t, eq_add_of_sub_eq' ht.symm⟩

end PiZModHarrison

/-! ### 7. Positive and negative nontrivial witnesses -/

section Witnesses

/-- Positive witness: `Harr2 (ZMod 2) (ZMod 2)` is nontrivial. -/
theorem nontrivial_harr2_zmod_two_two : Nontrivial (Harr2 (ZMod 2) (ZMod 2)) := by
  refine ⟨⟨Harr2.mk (alphaCyclic 2 (by decide) (1 : ZMod 2)), 0, fun h0 ↦ ?_⟩⟩
  have hq : QuotientAddGroup.mk (1 : ZMod 2) =
      (0 : ZMod 2 ⧸ (nsmulAddMonoidHom (α := ZMod 2) 2).range) := by
    rw [← harr2ZModEquiv_mk_alphaCyclic (by decide) (1 : ZMod 2), h0, map_zero]
  rcases (QuotientAddGroup.eq_zero_iff (1 : ZMod 2)).mp hq with ⟨x, hx⟩
  have h2x : (2 : ℕ) • x = (0 : ZMod 2) := by revert x; decide
  exact absurd (h2x.symm.trans hx) (by decide)

/-- Vanishing witness: `Harr2 (ZMod 2) (ZMod 3)` is subsingleton (since multiplication by $2$ is
surjective on $\mathbb{Z}/3\mathbb{Z}$). -/
theorem subsingleton_harr2_zmod_two_three : Subsingleton (Harr2 (ZMod 2) (ZMod 3)) := by
  have hsub : Subsingleton (ZMod 3 ⧸ (nsmulAddMonoidHom (α := ZMod 3) 2).range) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
    refine ⟨2 * (x - y), ?_⟩; change (2 : ℕ) • (2 * (x - y)) = x - y; revert x y; decide
  exact (harr2ZModEquiv 2 (by decide) (ZMod 3)).toEquiv.subsingleton

/-- Negative cocycle witness: on $(\mathbb{Z}/3\mathbb{Z}, \mathbb{Z}/3\mathbb{Z})$, some pointed
symmetric $2$-cochain does not lie in `harrisonTwoCocycles`. -/
theorem exists_pointedSymmTwoCochain_not_mem_harrisonTwoCocycles :
    ∃ β : pointedSymmTwoCochains (ZMod 3) (ZMod 3),
      β ∉ harrisonTwoCocycles (ZMod 3) (ZMod 3) := by
  let β : pointedSymmTwoCochains (ZMod 3) (ZMod 3) :=
    ⟨fun p ↦ if p.1 = 1 ∧ p.2 = 1 then 1 else 0, by
      rw [mem_pointedSymmTwoCochains_iff]
      refine ⟨fun x ↦ ⟨by simp [show (0 : ZMod 3) ≠ 1 by decide],
        by simp [show (0 : ZMod 3) ≠ 1 by decide]⟩, fun _ _ ↦ by simp [and_comm]⟩⟩
  refine ⟨β, fun hcoc ↦ ?_⟩
  have hc := (mem_harrisonTwoCocycles_iff.mp hcoc) 1 1 2
  have h12 : (1 : ZMod 3) + 1 = 2 := by decide
  have h21 : (1 : ZMod 3) + 2 = 0 := by decide
  have hne21 : (2 : ZMod 3) ≠ 1 := by decide
  have hne01 : (0 : ZMod 3) ≠ 1 := by decide
  change (if (1 : ZMod 3) = 1 ∧ (2 : ZMod 3) = 1 then (1 : ZMod 3) else 0) -
      (if (1 : ZMod 3) + 1 = 1 ∧ (2 : ZMod 3) = 1 then 1 else 0) +
      (if (1 : ZMod 3) = 1 ∧ (1 : ZMod 3) + 2 = 1 then 1 else 0) -
      (if (1 : ZMod 3) = 1 ∧ (1 : ZMod 3) = 1 then 1 else 0) = 0 at hc
  simp [h12, h21, hne21, hne01] at hc

/-- Negative $3$-cochain witness: on $(\mathbb{Z}/3\mathbb{Z}, \mathbb{Z}/3\mathbb{Z})$, some
normalized $3$-cochain fails the Harrison shuffle relations. -/
theorem exists_not_mem_harrisonThreeCochains :
    ∃ f : ZMod 3 × ZMod 3 × ZMod 3 → ZMod 3,
      f ∉ harrisonThreeCochains (ZMod 3) (ZMod 3) := by
  refine ⟨fun p ↦ if p.1 = 1 ∧ p.2.1 = 1 ∧ p.2.2 = 2 then 1 else 0, fun hf ↦ ?_⟩
  have hsh := ((mem_harrisonThreeCochains_iff.mp hf).2 1 1 2).2
  have hne : (2 : ZMod 3) ≠ 1 := by decide
  simp [hne] at hsh

end Witnesses

end AddGroup

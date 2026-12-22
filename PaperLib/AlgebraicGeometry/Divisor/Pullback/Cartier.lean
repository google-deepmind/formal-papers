module

public import TauCeti.AlgebraicGeometry.CartierDivisor.ClassGroup
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Dominant Pullback of Integral Cartier Divisors

Let $f : X \to Y$ be a dominant morphism between integral schemes. Because $f$ sends the generic
point of $X$ to the generic point of $Y$, its function-field pullback $f^* : K(Y) \to K(X)$ carries
regular units on $U \subseteq Y$ to regular units on $f^{-1}(U)$, allowing local rational equations
of a Cartier divisor $D$ on $Y$ to glue uniquely in $\mathcal{K}_X^\times / \mathcal{O}_X^\times$
to the dominant Cartier pullback $f^* D$. We prove contravariant functoriality on $\mathrm{Cart}$
and $\mathrm{CaCl}$, compatibility with principal and effective divisors, and the canonical sheaf
and Picard isomorphism $f^* \mathcal{O}_Y(D) \cong \mathcal{O}_X(f^* D)$.

## Main declarations

- `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.existsUnique_pullback`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.pullback`,
  `Scheme.CartierDivisor.pullback_restrict_of_restrict_eq_rationalUnitClass`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.eq_pullback_iff`: existence, uniqueness, and
  local equation characterization of the dominant Cartier pullback homomorphism
  `CartierDivisor Y →+ CartierDivisor X`.
- `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.IsLocalEquationAt.pullback`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.pullback_id`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.pullback_comp`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.pullback_principalCartierDivisor`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.IsEffective.pullback`: functoriality and
  compatibility with local equations, principal divisors, and effectivity.
- `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.ClassGroup.pullback`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.ClassGroup.pullback_divisorClass`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.ClassGroup.pullback_id`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.ClassGroup.pullback_comp`: induced dominant
  pullback on the Cartier class group $\mathrm{CaCl}(Y) \to \mathrm{CaCl}(X)$.
- `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.pullbackSheafIso`,
  `TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toLineBundleClass_pullback`: sheaf and Picard
  comparison $f^* \mathcal{O}_Y(D) \cong \mathcal{O}_X(f^* D)$.
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry Opposite

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace Scheme.CartierDivisor

section Pullback

variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

private lemma units_map_regularUnitToFunctionField (f : X ⟶ Y) [IsDominant f]
    (U : Y.Opens) [Nonempty U] (r : Γ(Y, U)ˣ) :
    Units.map f.functionFieldMap.hom.toMonoidHom (Scheme.regularUnitToFunctionField Y U r) =
      Scheme.regularUnitToFunctionField X (f ⁻¹ᵁ U) (Units.map (f.app U).hom.toMonoidHom r) := by
  ext
  simp only [Scheme.regularUnitToFunctionField_apply, Units.coe_map]
  exact congrArg (fun k ↦ k (r : Γ(Y, U))) (f.germToFunctionField_functionFieldMap U)

private theorem rationalUnitClass_preimage_eq_of_eq (f : X ⟶ Y) [IsDominant f]
    (U : Y.Opens) [Nonempty U] {g₁ g₂ : Additive Y.functionFieldˣ}
    (h : Scheme.rationalUnitClass Y U g₁ = Scheme.rationalUnitClass Y U g₂) :
    Scheme.rationalUnitClass X (f ⁻¹ᵁ U)
        (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom (Additive.toMul g₁))) =
      Scheme.rationalUnitClass X (f ⁻¹ᵁ U)
        (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom (Additive.toMul g₂))) := by
  obtain ⟨r, hr⟩ := (Scheme.rationalUnitClass_eq_rationalUnitClass_iff Y U
    (Additive.toMul g₁) (Additive.toMul g₂)).mp h
  apply (Scheme.rationalUnitClass_eq_rationalUnitClass_iff X (f ⁻¹ᵁ U) _ _).mpr
  refine ⟨Units.map (f.app U).hom.toMonoidHom r, ?_⟩
  rw [← units_map_regularUnitToFunctionField f U r, ← map_mul, hr]

/-- **Existence and uniqueness of dominant Cartier pullback.** Along a dominant morphism
$f : X \to Y$ between integral schemes, a Cartier divisor $D$ on $Y$ pulls back to a unique Cartier
divisor $E$ on $X$ restricting to the class of $f^* g$ on $f^{-1}(U)$ whenever $D|_U$ is
represented by $g \in K(Y)^\times$ on a nonempty open $U \subseteq Y$. -/
theorem existsUnique_pullback (f : X ⟶ Y) [IsDominant f] (D : CartierDivisor Y) :
    ∃! E : CartierDivisor X, ∀ (U : Y.Opens) [Nonempty U] (g : Additive Y.functionFieldˣ),
      D |_ U = Scheme.rationalUnitClass Y U g →
        E |_ (f ⁻¹ᵁ U) = Scheme.rationalUnitClass X (f ⁻¹ᵁ U)
          (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom (Additive.toMul g))) := by
  choose U _ hxU s hs using fun y : Y ↦ Scheme.exists_local_equation Y D y (Opens.mem_top y)
  have hneU : ∀ y : Y, Nonempty (U y) := fun y ↦ ⟨⟨y, hxU y⟩⟩
  let g : Y → Additive Y.functionFieldˣ := fun y ↦
    @Scheme.rationalUnitSectionsEquiv Y _ (U y) (hneU y) (s y)
  have hDg : ∀ y : Y,
      D |_ (U y) = @Scheme.rationalUnitClass Y _ (U y) (hneU y) (g y) := fun y ↦ by
    let _ := hneU y
    rw [Scheme.rationalUnitClass_apply]
    simpa only [g, AddEquiv.symm_apply_apply] using (hs y).symm
  let V : Y → X.Opens := fun y ↦ f ⁻¹ᵁ U y
  have hnePre : ∀ y : Y, Nonempty (V y) := fun y ↦ by
    let _ := hneU y; exact f.nonempty_preimage_of_isDominant (U y)
  let sf : ∀ y : Y, ((Scheme.cartierDivisorSheaf X).obj.obj (op (V y)) : Type u) := fun y ↦
    @Scheme.rationalUnitClass X _ (V y) (hnePre y)
      (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom (Additive.toMul (g y))))
  have hcompat : TopCat.Presheaf.IsCompatible (Scheme.cartierDivisorSheaf X).obj V sf :=
    fun y₁ y₂ ↦ by
      let _ := hneU y₁; let _ := hneU y₂; let _ := hnePre y₁; let _ := hnePre y₂
      have _ : Nonempty (U y₁ ⊓ U y₂ : Y.Opens) := by
        simpa using nonempty_preirreducible_inter (U y₁).isOpen (U y₂).isOpen
          (by simpa using hneU y₁) (by simpa using hneU y₂)
      have _ : Nonempty (V y₁ ⊓ V y₂ : X.Opens) := f.nonempty_preimage_of_isDominant (U y₁ ⊓ U y₂)
      have heqY : Scheme.rationalUnitClass Y (U y₁ ⊓ U y₂) (g y₁) =
          Scheme.rationalUnitClass Y (U y₁ ⊓ U y₂) (g y₂) :=
        (rationalUnitClass_eq_of_le (f := Additive.toMul (g y₁)) inf_le_left (hDg y₁).symm).trans
          (rationalUnitClass_eq_of_le (f := Additive.toMul (g y₂)) inf_le_right (hDg y₂).symm).symm
      have heqX : Scheme.rationalUnitClass X (V y₁ ⊓ V y₂)
            (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom
              (Additive.toMul (g y₁)))) =
          Scheme.rationalUnitClass X (V y₁ ⊓ V y₂)
            (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom
              (Additive.toMul (g y₂)))) :=
        rationalUnitClass_preimage_eq_of_eq f (U y₁ ⊓ U y₂) heqY
      exact (Scheme.rationalUnitClass_restrict X (U := V y₁) (V := V y₁ ⊓ V y₂) inf_le_left _).trans
        (heqX.trans
          (Scheme.rationalUnitClass_restrict X (U := V y₂) (V := V y₁ ⊓ V y₂) inf_le_right _).symm)
  have hcover : (⊤ : X.Opens) ≤ ⨆ y : Y, V y := fun x _ ↦ Opens.mem_iSup.mpr ⟨f x, hxU (f x)⟩
  obtain ⟨E, hE, -⟩ := (Scheme.cartierDivisorSheaf X).existsUnique_gluing' V ⊤
    (fun _ ↦ homOfLE le_top) hcover sf hcompat
  refine ⟨E, fun W hW k hDk ↦ ?_, fun E' hE' ↦ ?_⟩
  · refine (Scheme.cartierDivisorSheaf X).eq_of_locally_eq'
      (fun y : Y ↦ V y ⊓ f ⁻¹ᵁ W) (f ⁻¹ᵁ W) (fun _ ↦ homOfLE inf_le_right)
      (fun x hx ↦ Opens.mem_iSup.mpr ⟨f x, ⟨hxU (f x), hx⟩⟩) _ _ fun y ↦ ?_
    let _ := hneU y; let _ := hnePre y
    have _ : Nonempty (U y ⊓ W : Y.Opens) := by
      simpa using nonempty_preirreducible_inter (U y).isOpen W.isOpen
        (by simpa using hneU y) (by simpa using hW)
    have _ : Nonempty (V y ⊓ f ⁻¹ᵁ W : X.Opens) := f.nonempty_preimage_of_isDominant (U y ⊓ W)
    have heqYW : Scheme.rationalUnitClass Y (U y ⊓ W) (g y) =
        Scheme.rationalUnitClass Y (U y ⊓ W) k :=
      (rationalUnitClass_eq_of_le (f := Additive.toMul (g y)) inf_le_left (hDg y).symm).trans
        (rationalUnitClass_eq_of_le (f := Additive.toMul k) inf_le_right hDk.symm).symm
    have heqXW : Scheme.rationalUnitClass X (V y ⊓ f ⁻¹ᵁ W)
          (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom (Additive.toMul (g y)))) =
        Scheme.rationalUnitClass X (V y ⊓ f ⁻¹ᵁ W)
          (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom (Additive.toMul k))) :=
      rationalUnitClass_preimage_eq_of_eq f (U y ⊓ W) heqYW
    calc
      (E |_ (f ⁻¹ᵁ W)) |_ (V y ⊓ f ⁻¹ᵁ W) = (E |_ V y) |_ (V y ⊓ f ⁻¹ᵁ W) :=
        (TopCat.Presheaf.restrict_restrict (inf_le_right : V y ⊓ f ⁻¹ᵁ W ≤ f ⁻¹ᵁ W) le_top E).trans
          (TopCat.Presheaf.restrict_restrict (inf_le_left : V y ⊓ f ⁻¹ᵁ W ≤ V y) le_top E).symm
      _ = sf y |_ (V y ⊓ f ⁻¹ᵁ W) := congrArg (fun t ↦ t |_ (V y ⊓ f ⁻¹ᵁ W)) (hE y)
      _ = (Scheme.rationalUnitClass X (f ⁻¹ᵁ W)
            (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom (Additive.toMul k)))) |_
          (V y ⊓ f ⁻¹ᵁ W) :=
        (Scheme.rationalUnitClass_restrict X inf_le_left _).trans
          (heqXW.trans (Scheme.rationalUnitClass_restrict X inf_le_right _).symm)
  · refine (Scheme.cartierDivisorSheaf X).eq_of_locally_eq' V ⊤ (fun _ ↦ homOfLE le_top) hcover
      E' E fun y ↦ ?_
    exact (@hE' (U y) (hneU y) (g y) (hDg y)).trans (hE y).symm

private lemma eq_choose_pullback_of_forall_exists (f : X ⟶ Y) [IsDominant f]
    {D : CartierDivisor Y} {E : CartierDivisor X}
    (hloc : ∀ y : Y, ∃ (U : Y.Opens) (hne : Nonempty U) (g : Additive Y.functionFieldˣ),
      y ∈ U ∧ D |_ U = @Scheme.rationalUnitClass Y _ U hne g ∧
        E |_ (f ⁻¹ᵁ U) = @Scheme.rationalUnitClass X _ (f ⁻¹ᵁ U)
          (@Scheme.Hom.nonempty_preimage_of_isDominant _ _ f _ U hne)
          (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom (Additive.toMul g)))) :
    E = (existsUnique_pullback f D).choose := by
  choose U hne g hyU hDg hEg using hloc
  refine (Scheme.cartierDivisorSheaf X).eq_of_locally_eq' (fun y ↦ f ⁻¹ᵁ U y) ⊤
    (fun _ ↦ homOfLE le_top) (fun x _ ↦ Opens.mem_iSup.mpr ⟨f x, hyU (f x)⟩) E
    (existsUnique_pullback f D).choose fun y ↦
    (hEg y).trans (@(existsUnique_pullback f D).choose_spec.1 (U y) (hne y) (g y) (hDg y)).symm

/-- **Dominant pullback of Cartier divisors.** Along a dominant morphism $f : X \to Y$ between
integral schemes, pulling back local rational equations defines an additive-group homomorphism
$\mathrm{Cart}(Y) \to \mathrm{Cart}(X)$. -/
noncomputable def pullback (f : X ⟶ Y) [IsDominant f] : CartierDivisor Y →+ CartierDivisor X where
  toFun D := (existsUnique_pullback f D).choose
  map_zero' := by
    symm
    refine eq_choose_pullback_of_forall_exists f fun y ↦
      ⟨⊤, ⟨⟨y, trivial⟩⟩, 0, trivial, ?_, ?_⟩
    · let _ : Nonempty (⊤ : Y.Opens) := ⟨⟨y, trivial⟩⟩
      simp only [map_zero, TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict]
    · let _ : Nonempty (⊤ : Y.Opens) := ⟨⟨y, trivial⟩⟩
      simp only [toMul_zero, map_one, ofMul_one, map_zero, TopCat.Presheaf.restrictOpen,
        TopCat.Presheaf.restrict]
  map_add' D₁ D₂ := by
    symm
    refine eq_choose_pullback_of_forall_exists f fun y ↦ ?_
    obtain ⟨U₁, -, hy₁, g₁, hg₁⟩ := D₁.exists_localEquation_le ⊤ (Opens.mem_top y)
    obtain ⟨U₂, -, hy₂, g₂, hg₂⟩ := D₂.exists_localEquation_le ⊤ (Opens.mem_top y)
    let _ : Nonempty U₁ := ⟨⟨y, hy₁⟩⟩
    let _ : Nonempty U₂ := ⟨⟨y, hy₂⟩⟩
    let hne : Nonempty (U₁ ⊓ U₂ : Y.Opens) := ⟨⟨y, hy₁, hy₂⟩⟩
    have hD₁ : D₁ |_ (U₁ ⊓ U₂) = Scheme.rationalUnitClass Y (U₁ ⊓ U₂) (Additive.ofMul g₁) :=
      (rationalUnitClass_eq_of_le inf_le_left hg₁).symm
    have hD₂ : D₂ |_ (U₁ ⊓ U₂) = Scheme.rationalUnitClass Y (U₁ ⊓ U₂) (Additive.ofMul g₂) :=
      (rationalUnitClass_eq_of_le inf_le_right hg₂).symm
    refine ⟨U₁ ⊓ U₂, hne, Additive.ofMul (g₁ * g₂), ⟨hy₁, hy₂⟩, ?_, ?_⟩
    · rw [ofMul_mul, map_add, ← hD₁, ← hD₂]
      exact map_add ((Scheme.cartierDivisorSheaf Y).obj.map
        (homOfLE (le_top : U₁ ⊓ U₂ ≤ ⊤)).op).hom D₁ D₂
    · have hP₁ : (existsUnique_pullback f D₁).choose |_ (f ⁻¹ᵁ (U₁ ⊓ U₂)) =
          Scheme.rationalUnitClass X (f ⁻¹ᵁ (U₁ ⊓ U₂))
            (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom g₁)) :=
        (existsUnique_pullback f D₁).choose_spec.1 (U₁ ⊓ U₂) (Additive.ofMul g₁) hD₁
      have hP₂ : (existsUnique_pullback f D₂).choose |_ (f ⁻¹ᵁ (U₁ ⊓ U₂)) =
          Scheme.rationalUnitClass X (f ⁻¹ᵁ (U₁ ⊓ U₂))
            (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom g₂)) :=
        (existsUnique_pullback f D₂).choose_spec.1 (U₁ ⊓ U₂) (Additive.ofMul g₂) hD₂
      rw [toMul_ofMul, map_mul, ofMul_mul, map_add, ← hP₁, ← hP₂]
      exact map_add ((Scheme.cartierDivisorSheaf X).obj.map
        (homOfLE (le_top : f ⁻¹ᵁ (U₁ ⊓ U₂) ≤ ⊤)).op).hom _ _

/-- Definitional characterization of `pullback` via `existsUnique_pullback`. -/
lemma pullback_def (f : X ⟶ Y) [IsDominant f] (D : CartierDivisor Y) :
    pullback f D = (existsUnique_pullback f D).choose := by rfl

/-- **Local equation property of dominant Cartier pullback.** -/
theorem pullback_restrict_of_restrict_eq_rationalUnitClass (f : X ⟶ Y) [IsDominant f]
    (D : CartierDivisor Y) (U : Y.Opens) [Nonempty U] (g : Additive Y.functionFieldˣ)
    (hD : D |_ U = Scheme.rationalUnitClass Y U g) :
    (pullback f D) |_ (f ⁻¹ᵁ U) = Scheme.rationalUnitClass X (f ⁻¹ᵁ U)
      (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom (Additive.toMul g))) :=
  (existsUnique_pullback f D).choose_spec.1 U g hD

/-- Multiplicative-unit variant of `pullback_restrict_of_restrict_eq_rationalUnitClass`. -/
theorem pullback_restrict_rationalUnitClass (f : X ⟶ Y) [IsDominant f]
    {D : CartierDivisor Y} {U : Y.Opens} [Nonempty U] {g : Y.functionFieldˣ}
    (hD : Scheme.rationalUnitClass Y U (Additive.ofMul g) = D |_ U) :
    Scheme.rationalUnitClass X (f ⁻¹ᵁ U)
        (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom g)) =
      (pullback f D) |_ (f ⁻¹ᵁ U) :=
  (pullback_restrict_of_restrict_eq_rationalUnitClass f D U (Additive.ofMul g) hD.symm).symm

/-- **Uniqueness criterion for dominant Cartier pullback.** -/
theorem eq_pullback_iff (f : X ⟶ Y) [IsDominant f] {D : CartierDivisor Y} {E : CartierDivisor X} :
    E = pullback f D ↔ ∀ (U : Y.Opens) [Nonempty U] (g : Additive Y.functionFieldˣ),
      D |_ U = Scheme.rationalUnitClass Y U g →
        E |_ (f ⁻¹ᵁ U) = Scheme.rationalUnitClass X (f ⁻¹ᵁ U)
          (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom (Additive.toMul g))) :=
  ⟨fun h U _ g hD ↦ h ▸ pullback_restrict_of_restrict_eq_rationalUnitClass f D U g hD,
    fun h ↦ (existsUnique_pullback f D).choose_spec.2 E h⟩

/-- **Compatibility with `IsLocalEquationAt`.** Pulling back a local equation of $D$ at $f(x)$
gives a local equation of $f^* D$ at $x$. -/
theorem IsLocalEquationAt.pullback {D : CartierDivisor Y} {x : X} {g : Y.functionFieldˣ}
    (f : X ⟶ Y) [IsDominant f] (hg : D.IsLocalEquationAt (f x) g) :
    (pullback f D).IsLocalEquationAt x (Units.map f.functionFieldMap.hom.toMonoidHom g) := by
  obtain ⟨U, hxU, hU⟩ := isLocalEquationAt_iff.mp hg
  let _ : Nonempty U := ⟨⟨f x, hxU⟩⟩
  exact isLocalEquationAt_iff.mpr ⟨f ⁻¹ᵁ U, hxU, pullback_restrict_rationalUnitClass f hU⟩

/-- **Identity functoriality of dominant Cartier pullback.** -/
@[simp, grind =]
theorem pullback_id : pullback (𝟙 X) = AddMonoidHom.id (CartierDivisor X) := by
  ext D; symm
  refine (eq_pullback_iff (𝟙 X)).mpr fun U _ g hD ↦ ?_
  change D |_ U = Scheme.rationalUnitClass X U
    (Additive.ofMul
      (Units.map (Scheme.Hom.functionFieldMap (𝟙 X)).hom.toMonoidHom (Additive.toMul g)))
  rw [Scheme.Hom.functionFieldMap_id]
  simpa using hD

/-- **Composition functoriality of dominant Cartier pullback.** -/
@[simp, grind =]
theorem pullback_comp [IsIntegral Z] (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f] [IsDominant g] :
    pullback (f ≫ g) = (pullback f).comp (pullback g) := by
  ext D; symm
  refine (eq_pullback_iff (f ≫ g)).mpr fun U _ h hD ↦ ?_
  have hgD := pullback_restrict_of_restrict_eq_rationalUnitClass g D U h hD
  have hfD := pullback_restrict_of_restrict_eq_rationalUnitClass f (pullback g D) (g ⁻¹ᵁ U)
    (Additive.ofMul (Units.map g.functionFieldMap.hom.toMonoidHom (Additive.toMul h))) hgD
  change (pullback f (pullback g D)) |_ (f ⁻¹ᵁ (g ⁻¹ᵁ U)) =
    Scheme.rationalUnitClass X (f ⁻¹ᵁ (g ⁻¹ᵁ U))
      (Additive.ofMul (Units.map (f ≫ g).functionFieldMap.hom.toMonoidHom (Additive.toMul h)))
  rw [hfD]
  congr 2
  ext
  simp [Scheme.Hom.functionFieldMap_comp]

/-- **Pullback of principal Cartier divisors.** -/
@[simp, grind =]
theorem pullback_principalCartierDivisor (f : X ⟶ Y) [IsDominant f] (g : Y.functionFieldˣ) :
    pullback f (Scheme.principalCartierDivisor Y g) =
      Scheme.principalCartierDivisor X (Units.map f.functionFieldMap.hom.toMonoidHom g) := by
  let _ : Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.choice (inferInstanceAs (Nonempty Y)), trivial⟩⟩
  let _ : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice (inferInstanceAs (Nonempty X)), trivial⟩⟩
  have htop : (pullback f (Scheme.principalCartierDivisor Y g)) |_ (⊤ : X.Opens) =
      (Scheme.principalCartierDivisor X
        (Units.map f.functionFieldMap.hom.toMonoidHom g)) |_ (⊤ : X.Opens) := by
    change (pullback f (Scheme.principalCartierDivisor Y g)) |_ (f ⁻¹ᵁ (⊤ : Y.Opens)) = _
    rw [pullback_restrict_of_restrict_eq_rationalUnitClass f _ ⊤ (Additive.ofMul g)
      (Scheme.principalCartierDivisor_restrict Y g ⊤), toMul_ofMul,
      Scheme.principalCartierDivisor_restrict X _ ⊤]
    rfl
  exact (Scheme.cartierDivisorSheaf X).eq_of_locally_eq' (fun _ : PUnit.{1} ↦ (⊤ : X.Opens)) ⊤
    (fun _ ↦ homOfLE le_top) (fun _ _ ↦ Opens.mem_iSup.mpr ⟨PUnit.unit, trivial⟩) _ _
    fun _ ↦ htop

/-- **Induced dominant pullback on $\mathrm{CaCl}(Y) \to \mathrm{CaCl}(X)$.** -/
noncomputable def ClassGroup.pullback (f : X ⟶ Y) [IsDominant f] : ClassGroup Y →+ ClassGroup X :=
  ClassGroup.lift ((divisorClass (X := X)).comp (CartierDivisor.pullback f)) fun g ↦ by
    simp [pullback_principalCartierDivisor]

/-- Definitional unfolding of `ClassGroup.pullback`. -/
lemma ClassGroup.pullback_def (f : X ⟶ Y) [IsDominant f] :
    ClassGroup.pullback f =
      ClassGroup.lift ((divisorClass (X := X)).comp (CartierDivisor.pullback f))
        (fun g ↦ by simp [pullback_principalCartierDivisor]) := by rfl

/-- Evaluation of `ClassGroup.pullback f` on the class of a Cartier divisor `D`. -/
@[simp, grind =]
lemma ClassGroup.pullback_divisorClass (f : X ⟶ Y) [IsDominant f] (D : CartierDivisor Y) :
    ClassGroup.pullback f (divisorClass D) = divisorClass (CartierDivisor.pullback f D) :=
  ClassGroup.lift_divisorClass _ _ D

/-- Identity functoriality of `ClassGroup.pullback`. -/
@[simp, grind =]
theorem ClassGroup.pullback_id : ClassGroup.pullback (𝟙 X) = AddMonoidHom.id (ClassGroup X) := by
  apply AddMonoidHom.ext; intro c
  obtain ⟨D, rfl⟩ := divisorClass_surjective (X := X) c; simp

/-- Composition functoriality of `ClassGroup.pullback` along dominant morphisms. -/
@[simp, grind =]
theorem ClassGroup.pullback_comp [IsIntegral Z] (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsDominant f] [IsDominant g] :
    ClassGroup.pullback (f ≫ g) = (ClassGroup.pullback f).comp (ClassGroup.pullback g) := by
  apply AddMonoidHom.ext; intro c
  obtain ⟨D, rfl⟩ := divisorClass_surjective (X := Z) c; simp

/-- **Preservation of effectivity under dominant Cartier pullback.** -/
theorem IsEffective.pullback {D : CartierDivisor Y} (hD : D.IsEffective)
    (f : X ⟶ Y) [IsDominant f] : (CartierDivisor.pullback f D).IsEffective := by
  refine isEffective_iff_exists.mpr fun x ↦ ?_
  obtain ⟨g, hg, a, ha⟩ := isEffective_iff_exists.mp hD (f x)
  refine ⟨Units.map f.functionFieldMap.hom.toMonoidHom g, hg.pullback f, f.stalkMap x a, ?_⟩
  rw [← f.functionFieldMap_algebraMap_stalk x a, ha]; rfl

/-! #### Sheaf and Picard Comparison for Dominant Cartier Pullback -/

private noncomputable def rationalFunctionsPushforwardMap (f : X ⟶ Y) [IsDominant f] :
    Scheme.rationalFunctions Y ⟶
      (Scheme.Modules.pushforward f).obj (Scheme.rationalFunctions X) := by
  classical
  refine
    { val :=
      { app := fun U ↦ if hU : Nonempty U.unop then
          let := hU; let _ : Nonempty (f ⁻¹ᵁ U.unop) := f.nonempty_preimage_of_isDominant U.unop
          ModuleCat.ofHom
            (X := ((Scheme.rationalFunctions Y).val.obj U : Type u))
            (Y := (((Scheme.Modules.pushforward f).obj
              (Scheme.rationalFunctions X)).val.obj U : Type u))
            (R := (Y.ringCatSheaf.obj.obj U : Type u))
            { toFun := fun s ↦ (Scheme.rationalFunctionsEquiv (f ⁻¹ᵁ U.unop)).symm
                (f.functionFieldMap.hom (Scheme.rationalFunctionsEquiv U.unop s))
              map_add' := fun s t ↦ by
                let s' : Γ(Scheme.rationalFunctions Y, U.unop) := s
                let t' : Γ(Scheme.rationalFunctions Y, U.unop) := t
                change (Scheme.rationalFunctionsEquiv (f ⁻¹ᵁ U.unop)).symm
                    (f.functionFieldMap.hom (Scheme.rationalFunctionsEquiv U.unop (s' + t'))) =
                  (Scheme.rationalFunctionsEquiv (f ⁻¹ᵁ U.unop)).symm
                    (f.functionFieldMap.hom (Scheme.rationalFunctionsEquiv U.unop s')) +
                  (Scheme.rationalFunctionsEquiv (f ⁻¹ᵁ U.unop)).symm
                    (f.functionFieldMap.hom (Scheme.rationalFunctionsEquiv U.unop t'))
                rw [map_add, map_add, map_add]
              map_smul' := fun r s ↦ by
                let r' : Γ(Y, U.unop) := r
                let s' : Γ(Scheme.rationalFunctions Y, U.unop) := s
                change (Scheme.rationalFunctionsEquiv (f ⁻¹ᵁ U.unop)).symm
                    (f.functionFieldMap.hom (Scheme.rationalFunctionsEquiv U.unop (r' • s'))) =
                  (f.app U.unop r' • (Scheme.rationalFunctionsEquiv (f ⁻¹ᵁ U.unop)).symm
                    (f.functionFieldMap.hom (Scheme.rationalFunctionsEquiv U.unop s')) :
                    Γ(Scheme.rationalFunctions X, f ⁻¹ᵁ U.unop))
                apply (Scheme.rationalFunctionsEquiv (f ⁻¹ᵁ U.unop)).injective
                rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul, LinearEquiv.map_smul,
                  LinearEquiv.apply_symm_apply, Algebra.smul_def, Algebra.smul_def,
                  map_mul, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra]
                have h := congrArg (fun k ↦ k r') (f.germToFunctionField_functionFieldMap U.unop)
                simp only [CommRingCat.comp_apply] at h
                exact congrArg
                  (· * f.functionFieldMap.hom (Scheme.rationalFunctionsEquiv U.unop s')) h }
        else 0
        naturality := fun {U V} i ↦ by
          induction U using Opposite.rec with | op U => ?_
          induction V using Opposite.rec with | op V => ?_
          by_cases hV : Nonempty V
          · let := hV
            have hU : Nonempty U :=
              ⟨⟨(Classical.choice hV).val, i.unop.le (Classical.choice hV).property⟩⟩
            let := hU
            let _ : Nonempty (f ⁻¹ᵁ V) := f.nonempty_preimage_of_isDominant V
            let _ : Nonempty (f ⁻¹ᵁ U) := f.nonempty_preimage_of_isDominant U
            simp only [unop_op, dite_eq_left hU, dite_eq_left hV]; ext s
            let s' : Γ(Scheme.rationalFunctions Y, U) := s
            change (Scheme.rationalFunctionsEquiv (f ⁻¹ᵁ V)).symm
                (f.functionFieldMap.hom (Scheme.rationalFunctionsEquiv V
                  ((Scheme.rationalFunctions Y).presheaf.map i.unop.op s'))) =
              (Scheme.rationalFunctions X).presheaf.map ((Opens.map f.base).map i.unop).op
                ((Scheme.rationalFunctionsEquiv (f ⁻¹ᵁ U)).symm
                  (f.functionFieldMap.hom (Scheme.rationalFunctionsEquiv U s')))
            apply (Scheme.rationalFunctionsEquiv (f ⁻¹ᵁ V)).injective
            rw [LinearEquiv.apply_symm_apply, Scheme.rationalFunctionsEquiv_map i.unop,
              Scheme.rationalFunctionsEquiv_map ((Opens.map f.base).map i.unop),
              LinearEquiv.apply_symm_apply]
          · ext s
            exact TopCat.Presheaf.section_ext
              ⟨(Scheme.rationalFunctions X).presheaf, (Scheme.rationalFunctions X).isSheaf⟩
              (f ⁻¹ᵁ V) _ _ fun x hx ↦ (hV ⟨⟨f x, hx⟩⟩).elim } }

private lemma rationalFunctionsPushforwardMap_app (f : X ⟶ Y) [IsDominant f]
    (U : Y.Opens) [Nonempty U] (s : Γ(Scheme.rationalFunctions Y, U)) :
    Scheme.rationalFunctionsEquiv (f ⁻¹ᵁ U) ((rationalFunctionsPushforwardMap f).app U s) =
      f.functionFieldMap.hom (Scheme.rationalFunctionsEquiv U s) := by
  let _ : Nonempty (f ⁻¹ᵁ U) := f.nonempty_preimage_of_isDominant U
  dsimp only [rationalFunctionsPushforwardMap, Scheme.Modules.Hom.app]
  rw [dite_eq_left ‹Nonempty U›]
  exact (Scheme.rationalFunctionsEquiv (f ⁻¹ᵁ U)).apply_symm_apply _

private noncomputable def rationalFunctionsPullbackMap (f : X ⟶ Y) [IsDominant f] :
    (Scheme.Modules.pullback f).obj (Scheme.rationalFunctions Y) ⟶ Scheme.rationalFunctions X :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (rationalFunctionsPushforwardMap f)

private lemma rationalFunctionsPullbackMap_pullbackSections (f : X ⟶ Y) [IsDominant f]
    (U : Y.Opens) (s : Γ(Scheme.rationalFunctions Y, U)) :
    (rationalFunctionsPullbackMap f).app (f ⁻¹ᵁ U)
      (f.pullbackSections (Scheme.rationalFunctions Y) U s) =
    (rationalFunctionsPushforwardMap f).app U s := by
  rw [Scheme.Hom.pullbackSections_apply]
  have h := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_unit
    (Scheme.rationalFunctions Y) (Scheme.rationalFunctions X)
    (rationalFunctionsPullbackMap f)).symm
  rw [rationalFunctionsPullbackMap, Equiv.apply_symm_apply] at h
  exact (congrArg (fun φ ↦ φ.app U s) h)

private lemma rationalFunctionsPushforwardMap_mem_sections (f : X ⟶ Y) [IsDominant f]
    (D : CartierDivisor Y) (U : Y.Opens) {s : Γ(Scheme.rationalFunctions Y, U)}
    (hs : s ∈ D.sections U) :
    (rationalFunctionsPushforwardMap f).app U s ∈ (pullback f D).sections (f ⁻¹ᵁ U) := by
  refine mem_sections_iff_exists.mpr fun x hx ↦ ?_
  have hyU : f x ∈ U := hx
  let _ : Nonempty U := ⟨⟨f x, hyU⟩⟩; let _ : Nonempty (f ⁻¹ᵁ U) := ⟨⟨x, hx⟩⟩
  obtain ⟨g, hg, a, ha⟩ := mem_sections_iff_exists.mp hs (f x) hyU
  refine ⟨Units.map f.functionFieldMap.hom.toMonoidHom g, hg.pullback f, f.stalkMap x a, ?_⟩
  rw [rationalFunctionsPushforwardMap_app, ← f.functionFieldMap_algebraMap_stalk x a, ha, map_mul]
  rfl

private lemma pullback_sheafι_comp_mem_sections (f : X ⟶ Y) [IsDominant f]
    (D : CartierDivisor Y) (W : X.Opens) (t : Γ((Scheme.Modules.pullback f).obj D.sheaf, W)) :
    Scheme.Modules.Hom.app
      ((Scheme.Modules.pullback f).map D.sheafι ≫ rationalFunctionsPullbackMap f) W t ∈
      (pullback f D).sections W := by
  let ψ : D.sheaf ⟶ (Scheme.Modules.pushforward f).obj (pullback f D).sheaf :=
    { val :=
      { app := fun U ↦ ModuleCat.ofHom
          (X := (D.sheaf.val.obj U : Type u))
          (Y := (((Scheme.Modules.pushforward f).obj (pullback f D).sheaf).val.obj U : Type u))
          (R := (Y.ringCatSheaf.obj.obj U : Type u))
          (let mkSec : Γ(D.sheaf, U.unop) → Γ((pullback f D).sheaf, f ⁻¹ᵁ U.unop) := fun s ↦
            sectionMk (D := pullback f D) (U := f ⁻¹ᵁ U.unop)
              ((rationalFunctionsPushforwardMap f).app U.unop (D.sheafι.app U.unop s))
              (rationalFunctionsPushforwardMap_mem_sections f D U.unop (D.sheafι_app_mem U.unop s))
          { toFun := mkSec
            map_add' := fun s₁ s₂ ↦ (pullback f D).sheafι_app_injective (f ⁻¹ᵁ U.unop) <|
              let s₁' : Γ(D.sheaf, U.unop) := s₁
              let s₂' : Γ(D.sheaf, U.unop) := s₂
              (sheafι_app_sectionMk _ _).trans <|
                (congrArg ((rationalFunctionsPushforwardMap f).app U.unop)
                  (map_add (D.sheafι.app U.unop).hom s₁' s₂')).trans <|
                (map_add ((rationalFunctionsPushforwardMap f).app U.unop).hom _ _).trans <|
                (congrArg₂ (· + ·) (sheafι_app_sectionMk _ _).symm
                  (sheafι_app_sectionMk _ _).symm).trans <|
                (map_add ((pullback f D).sheafι.app (f ⁻¹ᵁ U.unop)).hom
                  (mkSec s₁') (mkSec s₂')).symm
            map_smul' := fun r s ↦ (pullback f D).sheafι_app_injective (f ⁻¹ᵁ U.unop) <|
              let r' : Γ(Y, U.unop) := r
              let s' : Γ(D.sheaf, U.unop) := s
              (sheafι_app_sectionMk _ _).trans <|
                (congrArg ((rationalFunctionsPushforwardMap f).app U.unop)
                  (Scheme.Modules.Hom.app_smul D.sheafι r' s')).trans <|
                (Scheme.Modules.Hom.app_smul (rationalFunctionsPushforwardMap f) r' _).trans <|
                (congrArg (f.app U.unop r' • ·) (sheafι_app_sectionMk _ _).symm).trans <|
                (Scheme.Modules.Hom.app_smul (pullback f D).sheafι
                  (f.app U.unop r') (mkSec s')).symm })
        naturality := fun {U V} i ↦ by
          ext s; let s' : Γ(D.sheaf, U.unop) := s
          apply (pullback f D).sheafι_app_injective (f ⁻¹ᵁ V.unop)
          have hn1 := D.sheafι.mapPresheaf.naturality_apply i s'
          have hn2 := (rationalFunctionsPushforwardMap f).mapPresheaf.naturality_apply i
            (D.sheafι.app U.unop s')
          have hmem :=
            rationalFunctionsPushforwardMap_mem_sections f D U.unop (D.sheafι_app_mem U.unop s')
          have hn3 := (pullback f D).sheafι.mapPresheaf.naturality_apply
            ((Opens.map f.base).map i.unop).op
            (sectionMk ((rationalFunctionsPushforwardMap f).app U.unop (D.sheafι.app U.unop s'))
              hmem)
          simp only [Scheme.Modules.mapPresheaf_app] at hn1 hn2 hn3
          exact (sheafι_app_sectionMk _ _).trans
            ((congrArg ((rationalFunctionsPushforwardMap f).app V.unop) hn1).trans
              (hn2.trans ((congrArg ((Scheme.rationalFunctions X).presheaf.map _)
                (sheafι_app_sectionMk _ _).symm).trans hn3.symm))) } }
  let χ : (Scheme.Modules.pullback f).obj D.sheaf ⟶ (pullback f D).sheaf :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm ψ
  have hfac : χ ≫ (pullback f D).sheafι =
      (Scheme.Modules.pullback f).map D.sheafι ≫ rationalFunctionsPullbackMap f := by
    refine Scheme.Modules.pullback_hom_ext fun U s ↦ ?_
    have hχ : χ.app (f ⁻¹ᵁ U) (f.pullbackSections D.sheaf U s) = ψ.app U s := by
      rw [Scheme.Hom.pullbackSections_apply]
      have hu := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_unit
        D.sheaf (pullback f D).sheaf χ).symm
      rw [Equiv.apply_symm_apply] at hu; exact congrArg (fun φ ↦ φ.app U s) hu
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [hχ, f.pullbackSections_naturality D.sheaf U D.sheafι s,
      rationalFunctionsPullbackMap_pullbackSections]
    exact sheafι_app_sectionMk _ _
  rw [← hfac, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact (pullback f D).sheafι_app_mem W (χ.app W t)

/-- The canonical comparison morphism $f^* \mathcal{O}_Y(D) \to \mathcal{O}_X(f^* D)$ along a
dominant morphism $f : X \to Y$ of integral schemes. -/
private noncomputable def pullbackSheafHom (f : X ⟶ Y) [IsDominant f] (D : CartierDivisor Y) :
    (Scheme.Modules.pullback f).obj D.sheaf ⟶ (pullback f D).sheaf :=
  (pullback f D).sheafLift
    ((Scheme.Modules.pullback f).map D.sheafι ≫ rationalFunctionsPullbackMap f)
    (pullback_sheafι_comp_mem_sections f D)

private lemma pullbackSheafHom_ι (f : X ⟶ Y) [IsDominant f] (D : CartierDivisor Y) :
    pullbackSheafHom f D ≫ (pullback f D).sheafι =
      (Scheme.Modules.pullback f).map D.sheafι ≫ rationalFunctionsPullbackMap f :=
  sheafLift_ι _ _ _

private lemma bijective_smul_inv_localEquation {E : CartierDivisor X} {V : X.Opens} [Nonempty V]
    {g : X.functionFieldˣ} (hg : Scheme.rationalUnitClass X V (Additive.ofMul g) = E |_ V)
    {W : X.Opens} (i : W ⟶ V) :
    let eV : Γ(E.sheaf, V) := sectionMk
      ((Scheme.rationalFunctionsEquiv V).symm (g⁻¹ : X.functionField))
      ((mem_sections_iff_of_rationalUnitClass_eq le_rfl hg).mpr ⟨1, by simp⟩)
    Function.Bijective fun r : Γ(X, W) ↦ r • E.sheaf.presheaf.map i.op eV := by
  intro eV
  have hnat := E.sheafι.mapPresheaf.naturality_apply i.op eV
  simp only [Scheme.Modules.mapPresheaf_app, unop_op] at hnat
  rcases isEmpty_or_nonempty W with hW | hW
  · have hbot : W = ⊥ := Opens.coe_eq_empty.mp (Set.isEmpty_coe_sort.mp hW)
    have _ : Subsingleton Γ(X, W) :=
      CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hbot)
    have _ : Subsingleton Γ(E.sheaf, W) :=
      ⟨fun a b ↦ E.sheafι_app_injective W (@Subsingleton.elim _
        (Scheme.subsingleton_rationalFunctions W hbot) _ _)⟩
    exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · refine ⟨fun r₁ r₂ hr ↦ ?_, fun y ↦ ?_⟩
    · have hr' := congrArg (Scheme.Modules.Hom.app E.sheafι W) hr
      rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, hnat,
        sheafι_app_sectionMk] at hr'
      have hr'' := congrArg (Scheme.rationalFunctionsEquiv W) hr'
      rw [LinearEquiv.map_smul, LinearEquiv.map_smul,
        Scheme.rationalFunctionsEquiv_map, LinearEquiv.apply_symm_apply,
        Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra] at hr''
      exact X.germToFunctionField_injective W (mul_right_cancel₀ (inv_ne_zero g.ne_zero) hr'')
    · obtain ⟨r, hr⟩ := (mem_sections_iff_of_rationalUnitClass_eq i.le hg).mp
        (E.sheafι_app_mem W y)
      refine ⟨r, E.sheafι_app_injective W ((Scheme.rationalFunctionsEquiv W).injective ?_)⟩
      rw [Scheme.Modules.Hom.app_smul, hnat, sheafι_app_sectionMk,
        LinearEquiv.map_smul, Scheme.rationalFunctionsEquiv_map,
        LinearEquiv.apply_symm_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hr,
        mul_comm, ← mul_assoc, inv_mul_cancel₀ g.ne_zero, one_mul]

private lemma isIso_pullbackSheafHom (f : X ⟶ Y) [IsDominant f] (D : CartierDivisor Y) :
    IsIso (pullbackSheafHom f D) := by
  have _ : SheafOfModules.isInvertible Y D.sheaf := D.isInvertible_sheaf
  refine Scheme.Modules.isIso_of_forall_exists_bijective_smul (pullbackSheafHom f D) fun x ↦ ?_
  obtain ⟨U, -, hxU, g, hg⟩ := D.exists_localEquation_le ⊤ (Opens.mem_top (f x))
  let _ : Nonempty U := ⟨⟨f x, hxU⟩⟩; let _ : Nonempty (f ⁻¹ᵁ U) := ⟨⟨x, hxU⟩⟩
  let sU : Γ(D.sheaf, U) := sectionMk
    ((Scheme.rationalFunctionsEquiv U).symm (g⁻¹ : Y.functionField))
    ((mem_sections_iff_of_rationalUnitClass_eq le_rfl hg).mpr ⟨1, by simp⟩)
  let gX : X.functionFieldˣ := Units.map f.functionFieldMap.hom.toMonoidHom g
  have hgX : Scheme.rationalUnitClass X (f ⁻¹ᵁ U) (Additive.ofMul gX) =
      (pullback f D) |_ (f ⁻¹ᵁ U) := pullback_restrict_rationalUnitClass f hg
  let eX : Γ((pullback f D).sheaf, f ⁻¹ᵁ U) := sectionMk
    ((Scheme.rationalFunctionsEquiv (f ⁻¹ᵁ U)).symm (gX⁻¹ : X.functionField))
    ((mem_sections_iff_of_rationalUnitClass_eq le_rfl hgX).mpr ⟨1, by simp⟩)
  refine ⟨f ⁻¹ᵁ U, hxU, f.pullbackSections D.sheaf U sU, fun W i ↦ ?_⟩
  have himg : (pullbackSheafHom f D).app (f ⁻¹ᵁ U) (f.pullbackSections D.sheaf U sU) = eX := by
    apply (pullback f D).sheafι_app_injective (f ⁻¹ᵁ U)
    apply (Scheme.rationalFunctionsEquiv (f ⁻¹ᵁ U)).injective
    have hcomp := congrArg (fun φ ↦ φ.app (f ⁻¹ᵁ U) (f.pullbackSections D.sheaf U sU))
      (pullbackSheafHom_ι f D)
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hcomp
    rw [hcomp, f.pullbackSections_naturality D.sheaf U D.sheafι sU,
      rationalFunctionsPullbackMap_pullbackSections, rationalFunctionsPushforwardMap_app,
      sheafι_app_sectionMk (D := D), sheafι_app_sectionMk (D := pullback f D),
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact map_inv₀ f.functionFieldMap.hom (g : Y.functionField)
  rw [himg]; exact bijective_smul_inv_localEquation hgX i

/-- **Isomorphism $f^* \mathcal{O}_Y(D) \cong \mathcal{O}_X(f^* D)$ of associated line bundles.** -/
noncomputable def pullbackSheafIso (f : X ⟶ Y) [IsDominant f] (D : CartierDivisor Y) :
    (Scheme.Modules.pullback f).obj D.sheaf ≅ (pullback f D).sheaf :=
  let _ := isIso_pullbackSheafHom f D
  asIso (pullbackSheafHom f D)

/-- **Picard-group compatibility of dominant Cartier pullback.** -/
@[simp, grind =]
theorem toLineBundleClass_pullback (f : X ⟶ Y) [IsDominant f] (D : CartierDivisor Y) :
    LineBundleClass.pullback f D.toLineBundleClass = (pullback f D).toLineBundleClass := by
  have hY : D.toLineBundleClass = LineBundleClass.mk D.toInvertibleSheaf := by
    apply toLineBundleClass_eq_mk_iff.mpr
    rw [toInvertibleSheaf_obj]
    exact ⟨Iso.refl _⟩
  rw [hY, LineBundleClass.pullback_mk, eq_comm, toLineBundleClass_eq_mk_iff,
    InvertibleSheaf.pullback_obj_obj, toInvertibleSheaf_obj]
  exact ⟨(pullbackSheafIso f D).symm⟩

end Pullback

end Scheme.CartierDivisor

end

end TauCeti.AlgebraicGeometry

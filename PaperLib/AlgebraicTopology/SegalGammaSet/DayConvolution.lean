module

public import PaperLib.AlgebraicTopology.SegalGammaSet.MonoidSmash

/-!
# Lydakis--Day Convolution, $\mathbb{S}$-Algebra Quotients, and Relative Tensor Products

This module constructs the Lydakis--Day convolution tensor product on $\mathbb{S}$-modules and
commutative $\mathbb{S}$-algebras, establishes its bilinear and coproduct universal properties,
develops $\mathbb{S}$-algebra congruences and quotients, and constructs the relative
Lydakis--Day tensor product $A \otimes_K B$ of commutative $\mathbb{S}$-algebras over a fixed
base $\mathbb{S}$-algebra $K$ together with the Eilenberg--MacLane $\mathbb{S}[\pm 1]$-algebra
instantiation $HR$.

## Main declarations

- `SModule.dayTensor`, `SModule.dayTensorMk`, `SModule.dayTensor_induction`,
  `SModule.BilinearHom`, `SModule.dayTensorHomEquiv`: Lydakis--Day convolution tensor product of
  $\mathbb{S}$-modules as a coend quotient, pointed bilinear morphisms, and the universal
  bijection $(M \otimes_{\mathrm{Day}} N \longrightarrow P) \simeq \mathrm{BilinearHom}(M, N, P)$.
- `IsCommSAlgebra.mul_mul_mul_comm`, `SAlgebra.dayTensor`, `SAlgebra.isCommSAlgebra_dayTensor`,
  `SAlgebra.dayTensorInl`, `SAlgebra.dayTensorInr`, `SAlgebra.dayTensorHomEquiv`:
  Lydakis--Day convolution tensor product $A \otimes_{\mathrm{Day}} B$ of commutative
  $\mathbb{S}$-algebras, canonical inclusions, and its coproduct universal property.
- `SAlgebra.Congruence`, `SAlgebra.Congruence.generate`, `SAlgebra.Quotient`,
  `SAlgebra.isCommSAlgebra_quotient`, `SAlgebra.Quotient.mkHom`, `SAlgebra.Quotient.liftHom`,
  `SAlgebra.Quotient.homEquiv`: $\mathbb{S}$-algebra congruences, inductive congruence closure,
  and quotients preserving commutativity.
- `SegalGammaSet.CommSAlgebraOver`, `SegalGammaSet.CommSAlgebraOver.Hom`,
  `SegalGammaSet.CommSAlgebraOver.tensor`, `SegalGammaSet.CommSAlgebraOver.tensorInl`,
  `SegalGammaSet.CommSAlgebraOver.tensorInr`,
  `SegalGammaSet.CommSAlgebraOver.tensorInl_structureHom_eq_tensorInr`,
  `SegalGammaSet.CommSAlgebraOver.tensorHomEquiv`, `SegalGammaSet.emCommSAlgebraOverSpm`,
  `SegalGammaSet.emCommSAlgebraOverSpm_int_tensor_neg_one`: commutative $\mathbb{S}$-algebras
  over $K$, the relative Lydakis--Day tensor product $A \otimes_K B$, and the
  $\mathbb{S}[\pm 1]$-algebra structure on $HR$.

## References

* Alain Connes, Caterina Consani, *The Absolute Twistor Line and the Geometry of
  $\overline{\text{Spec}\, \mathbf Z}$*, arXiv:2609.00299 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open CategoryTheory

section DayConvolution

universe u

namespace SModule

/-- Raw coend summand type for the Lydakis--Day convolution tensor product `M.dayTensor N` at
arity `m`. -/
abbrev DayTensorRaw (M N : SModule.{u}) (m : ℕ) : Type u :=
  Option (Σ (k : ℕ) (ℓ : ℕ), M.obj k × N.obj ℓ × (SegalGammaOp.mk (k * ℓ) ⟶ SegalGammaOp.mk m))

/-- Generating coend relation on `SModule.DayTensorRaw` collapsing basepoints and enforcing
dinaturality along `SegalGammaOp.smashMap`. -/
inductive DayTensorRel (M N : SModule.{u}) (m : ℕ) :
    DayTensorRaw M N m → DayTensorRaw M N m → Prop
  /-- Collapse left basepoint elements to `none`. -/
  | zero_left {k ℓ : ℕ} (y : N.obj ℓ) (f : SegalGammaOp.mk (k * ℓ) ⟶ SegalGammaOp.mk m) :
      DayTensorRel M N m (some ⟨k, ℓ, M.zero k, y, f⟩) none
  /-- Collapse right basepoint elements to `none`. -/
  | zero_right {k ℓ : ℕ} (x : M.obj k) (f : SegalGammaOp.mk (k * ℓ) ⟶ SegalGammaOp.mk m) :
      DayTensorRel M N m (some ⟨k, ℓ, x, N.zero ℓ, f⟩) none
  /-- Dinaturality along smash products of morphisms in $\Gamma^{\mathrm{op}}$. -/
  | dinat {k₁ k₂ ℓ₁ ℓ₂ : ℕ}
      (u : SegalGammaOp.mk k₁ ⟶ SegalGammaOp.mk k₂)
      (v : SegalGammaOp.mk ℓ₁ ⟶ SegalGammaOp.mk ℓ₂)
      (x : M.obj k₁) (y : N.obj ℓ₁)
      (g : SegalGammaOp.mk (k₂ * ℓ₂) ⟶ SegalGammaOp.mk m) :
      DayTensorRel M N m
        (some ⟨k₁, ℓ₁, x, y, SegalGammaOp.smashMap u v ≫ g⟩)
        (some ⟨k₂, ℓ₂, M.map u x, N.map v y, g⟩)

/-- Pushforward of raw coend summands along a morphism $h : m_+ \longrightarrow n_+$ in
$\Gamma^{\mathrm{op}}$. -/
def dayTensorRawMap {M N : SModule.{u}} {m n : ℕ}
    (h : SegalGammaOp.mk m ⟶ SegalGammaOp.mk n) : DayTensorRaw M N m → DayTensorRaw M N n
  | none => none
  | some ⟨k, ℓ, x, y, f⟩ => some ⟨k, ℓ, x, y, f ≫ h⟩

/-- `SModule.dayTensorRawMap` preserves `SModule.DayTensorRel`. -/
lemma dayTensorRawMap_rel {M N : SModule.{u}} {m n : ℕ}
    (h : SegalGammaOp.mk m ⟶ SegalGammaOp.mk n) {a b : DayTensorRaw M N m}
    (hab : DayTensorRel M N m a b) :
    DayTensorRel M N n (dayTensorRawMap h a) (dayTensorRawMap h b) := by
  cases hab with
  | zero_left y f => exact DayTensorRel.zero_left y (f ≫ h)
  | zero_right x f => exact DayTensorRel.zero_right x (f ≫ h)
  | dinat u v x y g =>
    simpa only [dayTensorRawMap, Category.assoc] using DayTensorRel.dinat u v x y (g ≫ h)

/-- Any raw coend summand indexed by `SegalGammaOp.zeroHom` is equivalent to `none`. -/
lemma dayTensor_zeroHom_eq_none {M N : SModule.{u}} {m k ℓ : ℕ}
    (x : M.obj k) (y : N.obj ℓ) :
    Quot.mk (DayTensorRel M N m)
        (some ⟨k, ℓ, x, y, SegalGammaOp.zeroHom (SegalGammaOp.mk (k * ℓ)) (SegalGammaOp.mk m)⟩) =
      Quot.mk (DayTensorRel M N m) none := by
  have hf : SegalGammaOp.zeroHom (SegalGammaOp.mk (k * ℓ)) (SegalGammaOp.mk m) =
      SegalGammaOp.smashMap (SegalGammaOp.zeroHom (SegalGammaOp.mk k) (SegalGammaOp.mk 0))
        (𝟙 (SegalGammaOp.mk ℓ)) ≫
        SegalGammaOp.zeroHom (SegalGammaOp.mk (0 * ℓ)) (SegalGammaOp.mk m) := by simp
  rw [hf]
  refine (Quot.sound (DayTensorRel.dinat _ _ x y _)).trans ?_
  rw [M.eq_zero_of_zero (M.map _ x)]
  exact Quot.sound (DayTensorRel.zero_left _ _)

/-- Lydakis--Day convolution tensor product `M.dayTensor N` of $\mathbb{S}$-modules, constructed as
the coend quotient of `Option (Σ k ℓ : ℕ, M.obj k × N.obj ℓ × (mk (k * ℓ) ⟶ mk m))` by
basepoint collapse and dinaturality along `SegalGammaOp.smashMap`. -/
def dayTensor (M N : SModule.{u}) : SModule.{u} where
  obj m := Quot (DayTensorRel M N m)
  zero m := Quot.mk (DayTensorRel M N m) none
  subsingleton_zero := ⟨fun a b ↦ Quot.inductionOn a fun r ↦ Quot.inductionOn b fun s ↦ by
    have hnone (t : DayTensorRaw M N 0) :
        Quot.mk (DayTensorRel M N 0) t = Quot.mk (DayTensorRel M N 0) none := by
      rcases t with _ | ⟨k, ℓ, x, y, f⟩
      · rfl
      · rw [SegalGammaOp.eq_zeroHom_of_arity_right rfl f]
        exact dayTensor_zeroHom_eq_none x y
    exact (hnone r).trans (hnone s).symm⟩
  map h := Quot.lift (fun a ↦ Quot.mk (DayTensorRel M N _) (dayTensorRawMap h a))
    fun _ _ hab ↦ Quot.sound (dayTensorRawMap_rel h hab)
  map_zero _ := rfl
  map_id k a := Quot.inductionOn a fun r ↦ by
    rcases r with _ | p
    · rfl
    · change Quot.mk (DayTensorRel M N k)
          (some ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2 ≫ 𝟙 (SegalGammaOp.mk k)⟩) = _
      simp
  map_comp {k ℓ m} h₁ h₂ a := Quot.inductionOn a fun r ↦ by
    rcases r with _ | p
    · rfl
    · change Quot.mk (DayTensorRel M N m)
          (some ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2 ≫ (h₁ ≫ h₂)⟩) =
        Quot.mk (DayTensorRel M N m)
          (some ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, (p.2.2.2.2 ≫ h₁) ≫ h₂⟩)
      rw [Category.assoc]

/-- Canonical tensor pairing $x \otimes y \in (M \otimes_{\mathrm{Day}} N)((k \cdot \ell)_+)$. -/
def dayTensorMk {M N : SModule.{u}} {k ℓ : ℕ} (x : M.obj k) (y : N.obj ℓ) :
    (M.dayTensor N).obj (k * ℓ) :=
  Quot.mk (DayTensorRel M N (k * ℓ)) (some ⟨k, ℓ, x, y, 𝟙 (SegalGammaOp.mk (k * ℓ))⟩)

/-- Left basepoint absorption for `SModule.dayTensorMk`. -/
@[simp, grind =] lemma dayTensorMk_zero_left {M N : SModule.{u}} {k ℓ : ℕ} (y : N.obj ℓ) :
    dayTensorMk (M.zero k) y = (M.dayTensor N).zero (k * ℓ) :=
  Quot.sound (DayTensorRel.zero_left y _)

/-- Right basepoint absorption for `SModule.dayTensorMk`. -/
@[simp, grind =] lemma dayTensorMk_zero_right {M N : SModule.{u}} {k ℓ : ℕ} (x : M.obj k) :
    dayTensorMk x (N.zero ℓ) = (M.dayTensor N).zero (k * ℓ) :=
  Quot.sound (DayTensorRel.zero_right x _)

/-- Dinaturality of `SModule.dayTensorMk` along `SegalGammaOp.smashMap`. -/
@[simp, grind =] lemma dayTensorMk_naturality {M N : SModule.{u}} {k₁ k₂ ℓ₁ ℓ₂ : ℕ}
    (u : SegalGammaOp.mk k₁ ⟶ SegalGammaOp.mk k₂)
    (v : SegalGammaOp.mk ℓ₁ ⟶ SegalGammaOp.mk ℓ₂)
    (x : M.obj k₁) (y : N.obj ℓ₁) :
    (M.dayTensor N).map (SegalGammaOp.smashMap u v) (dayTensorMk x y) =
      dayTensorMk (M.map u x) (N.map v y) := by
  change Quot.mk (DayTensorRel M N (k₂ * ℓ₂))
      (some ⟨k₁, ℓ₁, x, y, 𝟙 (SegalGammaOp.mk (k₁ * ℓ₁)) ≫ SegalGammaOp.smashMap u v⟩) = _
  rw [Category.id_comp, ← Category.comp_id (SegalGammaOp.smashMap u v)]
  exact Quot.sound (DayTensorRel.dinat u v x y _)

/-- Induction principle for elements of `(M.dayTensor N).obj m`: every element is either the
basepoint or the image under a $\Gamma^{\mathrm{op}}$-morphism of some `SModule.dayTensorMk`. -/
@[elab_as_elim]
theorem dayTensor_induction {M N : SModule.{u}} {m : ℕ}
    {P : (M.dayTensor N).obj m → Prop}
    (zero : P ((M.dayTensor N).zero m))
    (mk : ∀ {k ℓ : ℕ} (x : M.obj k) (y : N.obj ℓ)
      (f : SegalGammaOp.mk (k * ℓ) ⟶ SegalGammaOp.mk m),
      P ((M.dayTensor N).map f (dayTensorMk x y)))
    (z : (M.dayTensor N).obj m) : P z := by
  refine Quot.inductionOn z fun r ↦ ?_
  cases r with
  | none => exact zero
  | some p =>
    have heq : (M.dayTensor N).map p.2.2.2.2 (dayTensorMk p.2.2.1 p.2.2.2.1) =
        Quot.mk (DayTensorRel M N m) (some p) := by
      change Quot.mk (DayTensorRel M N m)
          (some ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1,
            𝟙 (SegalGammaOp.mk (p.1 * p.2.1)) ≫ p.2.2.2.2⟩) = _
      rw [Category.id_comp]
    rw [← heq]; exact mk p.2.2.1 p.2.2.2.1 p.2.2.2.2

/-- Pointed bilinear morphisms $M \times N \to P$ of $\mathbb{S}$-modules, natural along
`SegalGammaOp.smashMap`. -/
structure BilinearHom (M N P : SModule.{u}) : Type u where
  /-- Levelwise bilinear pairing $M(k_+) \times N(\ell_+) \to P((k \cdot \ell)_+)$. -/
  app : ∀ {k ℓ : ℕ}, M.obj k → N.obj ℓ → P.obj (k * ℓ)
  /-- Left basepoint absorption $*_k \cdot y = *_{k\ell}$. -/
  app_zero_left' : ∀ {k ℓ : ℕ} (y : N.obj ℓ), app (M.zero k) y = P.zero (k * ℓ)
  /-- Right basepoint absorption $x \cdot *_\ell = *_{k\ell}$. -/
  app_zero_right' : ∀ {k ℓ : ℕ} (x : M.obj k), app x (N.zero ℓ) = P.zero (k * ℓ)
  /-- Bifunctorial naturality with respect to `SegalGammaOp.smashMap`. -/
  naturality' : ∀ {k₁ k₂ ℓ₁ ℓ₂ : ℕ}
    (u : SegalGammaOp.mk k₁ ⟶ SegalGammaOp.mk k₂)
    (v : SegalGammaOp.mk ℓ₁ ⟶ SegalGammaOp.mk ℓ₂)
    (x : M.obj k₁) (y : N.obj ℓ₁),
    P.map (SegalGammaOp.smashMap u v) (app x y) = app (M.map u x) (N.map v y)

namespace BilinearHom

/-- Extensionality for `SModule.BilinearHom` by levelwise evaluation. -/
@[ext] lemma hom_ext {M N P : SModule.{u}} {B₁ B₂ : BilinearHom M N P}
    (h : ∀ {k ℓ : ℕ} (x : M.obj k) (y : N.obj ℓ), B₁.app x y = B₂.app x y) : B₁ = B₂ := by
  obtain ⟨a₁, _, _, _⟩ := B₁; obtain ⟨a₂, _, _, _⟩ := B₂
  have ha : @a₁ = @a₂ := funext fun _ ↦ funext fun _ ↦ funext fun x ↦ funext fun y ↦ h x y
  subst ha; rfl

/-- Left basepoint absorption for `SModule.BilinearHom`. -/
@[simp, grind =] lemma app_zero_left {M N P : SModule.{u}} (B : BilinearHom M N P) {k ℓ : ℕ}
    (y : N.obj ℓ) : B.app (M.zero k) y = P.zero (k * ℓ) := B.app_zero_left' y

/-- Right basepoint absorption for `SModule.BilinearHom`. -/
@[simp, grind =] lemma app_zero_right {M N P : SModule.{u}} (B : BilinearHom M N P) {k ℓ : ℕ}
    (x : M.obj k) : B.app x (N.zero ℓ) = P.zero (k * ℓ) := B.app_zero_right' x

/-- Bifunctorial naturality of `SModule.BilinearHom` with respect to `SegalGammaOp.smashMap`. -/
@[simp, grind =] lemma naturality {M N P : SModule.{u}} (B : BilinearHom M N P)
    {k₁ k₂ ℓ₁ ℓ₂ : ℕ}
    (u : SegalGammaOp.mk k₁ ⟶ SegalGammaOp.mk k₂)
    (v : SegalGammaOp.mk ℓ₁ ⟶ SegalGammaOp.mk ℓ₂)
    (x : M.obj k₁) (y : N.obj ℓ₁) :
    P.map (SegalGammaOp.smashMap u v) (B.app x y) = B.app (M.map u x) (N.map v y) :=
  B.naturality' u v x y

end BilinearHom

/-- Descend a `SModule.BilinearHom` to an $\mathbb{S}$-module morphism out of
`SModule.dayTensor`. -/
def dayTensorLift {M N P : SModule.{u}} (B : BilinearHom M N P) :
    M.dayTensor N ⟶ P :=
  homMk
    (fun m z ↦ Quot.lift (fun r ↦ match r with
      | none => P.zero m
      | some ⟨_, _, x, y, f⟩ => P.map f (B.app x y))
      (fun _ _ hrel ↦ by
        cases hrel with
        | zero_left y f => simp
        | zero_right x f => simp
        | dinat u v x y g => simp only [P.map_comp, B.naturality]) z)
    (fun _ ↦ rfl)
    (fun {m₁ m₂} h z ↦ by
      rcases Quot.exists_rep z with ⟨r, rfl⟩
      rcases r with _ | p
      · exact (P.map_zero h).symm
      · change P.map (p.2.2.2.2 ≫ h) (B.app p.2.2.1 p.2.2.2.1) =
          P.map h (P.map p.2.2.2.2 (B.app p.2.2.1 p.2.2.2.1))
        exact P.map_comp p.2.2.2.2 h _)

/-- Universal equivalence `(M.dayTensor N ⟶ P) ≃ SModule.BilinearHom M N P` characterizing
morphisms out of the Lydakis--Day convolution tensor product. -/
def dayTensorHomEquiv (M N P : SModule.{u}) : (M.dayTensor N ⟶ P) ≃ BilinearHom M N P where
  toFun φ :=
    { app := fun x y ↦ φ.app _ (dayTensorMk x y)
      app_zero_left' := fun y ↦ by rw [dayTensorMk_zero_left, app_zero]
      app_zero_right' := fun x ↦ by rw [dayTensorMk_zero_right, app_zero]
      naturality' := fun u v x y ↦ by rw [← naturality, dayTensorMk_naturality] }
  invFun := dayTensorLift
  left_inv φ := hom_ext fun m z ↦ dayTensor_induction (app_zero φ m).symm
    (fun x y f ↦ by
      rw [naturality, naturality]
      congr 1
      change P.map (𝟙 _) (φ.app _ (dayTensorMk x y)) = φ.app _ (dayTensorMk x y)
      rw [P.map_id]) z
  right_inv B := BilinearHom.hom_ext fun x y ↦ by
    change P.map (𝟙 _) (B.app x y) = B.app x y
    rw [P.map_id]

/-- Forward evaluation of `SModule.dayTensorHomEquiv` on `SModule.dayTensorMk`. -/
@[simp, grind =] lemma dayTensorHomEquiv_apply_app {M N P : SModule.{u}}
    (φ : M.dayTensor N ⟶ P) {k ℓ : ℕ} (x : M.obj k) (y : N.obj ℓ) :
    (dayTensorHomEquiv M N P φ).app x y = φ.app (k * ℓ) (dayTensorMk x y) := rfl

/-- Evaluation of the inverse of `SModule.dayTensorHomEquiv` on `SModule.dayTensorMk`. -/
@[simp, grind =] lemma dayTensorHomEquiv_symm_app_mk {M N P : SModule.{u}}
    (B : BilinearHom M N P) {k ℓ : ℕ} (x : M.obj k) (y : N.obj ℓ) :
    ((dayTensorHomEquiv M N P).symm B).app (k * ℓ) (dayTensorMk x y) = B.app x y := by
  change P.map (𝟙 _) (B.app x y) = B.app x y
  rw [P.map_id]

/-- Evaluation of the inverse of `SModule.dayTensorHomEquiv` on mapped generators. -/
@[grind =] lemma dayTensorHomEquiv_symm_app_map_mk {M N P : SModule.{u}}
    (B : BilinearHom M N P) {k ℓ m : ℕ} (f : SegalGammaOp.mk (k * ℓ) ⟶ SegalGammaOp.mk m)
    (x : M.obj k) (y : N.obj ℓ) :
    ((dayTensorHomEquiv M N P).symm B).app m ((M.dayTensor N).map f (dayTensorMk x y)) =
      P.map f (B.app x y) := by
  rw [naturality, dayTensorHomEquiv_symm_app_mk]

end SModule

namespace SAlgebra

/-- Extensionality for morphisms of $\mathbb{S}$-algebras by levelwise evaluation. -/
@[ext] lemma hom_ext {A B : SAlgebra.{u}} {φ ψ : A ⟶ B}
    (h : ∀ (k : ℕ) (x : A.obj k), φ.toHom.app k x = ψ.toHom.app k x) : φ = ψ :=
  Hom.ext (SModule.hom_ext h)

/-- Inverse-associativity identity along `SegalGammaOp.smashAssociator` in any
$\mathbb{S}$-algebra. -/
lemma mul_assoc_inv (A : SAlgebra.{u}) {k ℓ m : ℕ}
    (x : A.obj k) (y : A.obj ℓ) (z : A.obj m) :
    A.map (SegalGammaOp.smashAssociator (SegalGammaOp.mk k) (SegalGammaOp.mk ℓ)
        (SegalGammaOp.mk m)).inv (A.mul x (A.mul y z)) = A.mul (A.mul x y) z := by
  rw [← A.mul_assoc, ← A.map_comp, Iso.hom_inv_id, A.map_id]

end SAlgebra

/-- Middle-four interchange law for smash multiplication in any commutative
$\mathbb{S}$-algebra. -/
theorem IsCommSAlgebra.mul_mul_mul_comm {C : SAlgebra.{u}} (hC : IsCommSAlgebra C)
    {k₁ k₂ ℓ₁ ℓ₂ : ℕ} (c₁ : C.obj k₁) (c₂ : C.obj k₂) (d₁ : C.obj ℓ₁) (d₂ : C.obj ℓ₂) :
    C.map (SegalGammaOp.smashMiddleFour (SegalGammaOp.mk k₁) (SegalGammaOp.mk k₂)
        (SegalGammaOp.mk ℓ₁) (SegalGammaOp.mk ℓ₂)).hom
        (C.mul (C.mul c₁ c₂) (C.mul d₁ d₂)) =
      C.mul (C.mul c₁ d₁) (C.mul c₂ d₂) := by
  rw [SegalGammaOp.smashMiddleFour_eq_associator_braiding]
  simp only [C.map_comp]
  rw [C.mul_assoc]
  rw [C.mul_naturality, C.map_id, SAlgebra.mul_assoc_inv]
  rw [C.mul_naturality, C.map_id]
  rw [C.mul_naturality, C.map_id]
  rw [C.mul_naturality, C.map_id, hC c₂ d₁, C.mul_assoc, SAlgebra.mul_assoc_inv]

namespace SAlgebra

/-- Auxiliary bilinear morphism defining right multiplication by a fixed generator `dayTensorMk a
b` in `SAlgebra.dayTensor`. -/
def dayTensorMulLeftAux (A B : SAlgebra.{u}) {k ℓ : ℕ} (a : A.obj k) (b : B.obj ℓ) :
    SModule.BilinearHom A.toSModule B.toSModule
      ((A.toSModule.dayTensor B.toSModule).shift (k * ℓ)) where
  app {k' ℓ'} a' b' :=
    (A.toSModule.dayTensor B.toSModule).map
      (SegalGammaOp.smashMiddleFour (SegalGammaOp.mk k) (SegalGammaOp.mk k')
        (SegalGammaOp.mk ℓ) (SegalGammaOp.mk ℓ')).hom
      (SModule.dayTensorMk (A.mul a a') (B.mul b b'))
  app_zero_left' {k' ℓ'} b' := by
    simp [A.mul_zero_right, SModule.dayTensorMk_zero_left]; rfl
  app_zero_right' {k' ℓ'} a' := by
    simp [B.mul_zero_right, SModule.dayTensorMk_zero_right]; rfl
  naturality' {k₁ k₂ ℓ₁ ℓ₂} u v a' b' := by
    change (A.toSModule.dayTensor B.toSModule).map
        (SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk (k * ℓ))) (SegalGammaOp.smashMap u v))
        ((A.toSModule.dayTensor B.toSModule).map
          (SegalGammaOp.smashMiddleFour (SegalGammaOp.mk k) (SegalGammaOp.mk k₁)
            (SegalGammaOp.mk ℓ) (SegalGammaOp.mk ℓ₁)).hom
          (SModule.dayTensorMk (A.mul a a') (B.mul b b'))) =
      (A.toSModule.dayTensor B.toSModule).map
        (SegalGammaOp.smashMiddleFour (SegalGammaOp.mk k) (SegalGammaOp.mk k₂)
          (SegalGammaOp.mk ℓ) (SegalGammaOp.mk ℓ₂)).hom
        (SModule.dayTensorMk (A.mul a (A.map u a')) (B.mul b (B.map v b')))
    rw [← (A.toSModule.dayTensor B.toSModule).map_comp]
    have hnat := SegalGammaOp.smashMiddleFour_naturality (𝟙 (SegalGammaOp.mk k)) u
      (𝟙 (SegalGammaOp.mk ℓ)) v
    rw [SegalGammaOp.smashMap_id] at hnat
    rw [← hnat, (A.toSModule.dayTensor B.toSModule).map_comp,
      SModule.dayTensorMk_naturality, A.mul_naturality, B.mul_naturality, A.map_id, B.map_id]

/-- Left multiplication by `dayTensorMk a b` viewed as an $\mathbb{S}$-module morphism
$(A \otimes_{\mathrm{Day}} B) \longrightarrow (A \otimes_{\mathrm{Day}} B)[k \cdot \ell]$. -/
def dayTensorMulLeft (A B : SAlgebra.{u}) {k ℓ : ℕ} (a : A.obj k) (b : B.obj ℓ) :
    (A.toSModule.dayTensor B.toSModule) ⟶
      ((A.toSModule.dayTensor B.toSModule).shift (k * ℓ)) :=
  (SModule.dayTensorHomEquiv A.toSModule B.toSModule
    ((A.toSModule.dayTensor B.toSModule).shift (k * ℓ))).symm (dayTensorMulLeftAux A B a b)

/-- Bilinear morphism staging left multiplication on `SAlgebra.dayTensor`. -/
def dayTensorMulBilinear (A B : SAlgebra.{u}) :
    SModule.BilinearHom A.toSModule B.toSModule
      ((A.toSModule.dayTensor B.toSModule).internalHom (A.toSModule.dayTensor B.toSModule)) where
  app := dayTensorMulLeft A B
  app_zero_left' {k ℓ} b := by
    rw [SModule.internalHom_zero]
    refine SModule.hom_ext fun m z ↦ SModule.dayTensor_induction (by simp; rfl) (fun a' b' f ↦ ?_) z
    rw [SModule.naturality, SModule.zeroHom_app]
    have h0 : (dayTensorMulLeft A B (A.zero k) b).app _ (SModule.dayTensorMk a' b') =
        ((A.toSModule.dayTensor B.toSModule).shift (k * ℓ)).zero _ := by
      dsimp only [dayTensorMulLeft]
      rw [SModule.dayTensorHomEquiv_symm_app_mk]
      simp [dayTensorMulLeftAux, A.mul_zero_left]; rfl
    rw [h0, SModule.map_zero]
  app_zero_right' {k ℓ} a := by
    rw [SModule.internalHom_zero]
    refine SModule.hom_ext fun m z ↦ SModule.dayTensor_induction (by simp; rfl) (fun a' b' f ↦ ?_) z
    rw [SModule.naturality, SModule.zeroHom_app]
    have h0 : (dayTensorMulLeft A B a (B.zero ℓ)).app _ (SModule.dayTensorMk a' b') =
        ((A.toSModule.dayTensor B.toSModule).shift (k * ℓ)).zero _ := by
      dsimp only [dayTensorMulLeft]
      rw [SModule.dayTensorHomEquiv_symm_app_mk]
      simp [dayTensorMulLeftAux, B.mul_zero_left]; rfl
    rw [h0, SModule.map_zero]
  naturality' {k₁ k₂ ℓ₁ ℓ₂} u v a b := by
    rw [SModule.internalHom_map]
    refine SModule.hom_ext fun m z ↦ SModule.dayTensor_induction (by simp; rfl)
      (fun {k' ℓ'} a' b' f ↦ ?_) z
    change (((A.toSModule.dayTensor B.toSModule).shiftMap (SegalGammaOp.smashMap u v)).app m
        ((dayTensorMulLeft A B a b).app m ((A.toSModule.dayTensor B.toSModule).map f
          (SModule.dayTensorMk a' b')))) =
      (dayTensorMulLeft A B (A.map u a) (B.map v b)).app m
        ((A.toSModule.dayTensor B.toSModule).map f (SModule.dayTensorMk a' b'))
    rw [SModule.naturality (dayTensorMulLeft A B a b) f,
      SModule.naturality (dayTensorMulLeft A B (A.map u a) (B.map v b)) f, SModule.naturality]
    congr 1
    rw [SModule.shiftMap_app]
    dsimp only [dayTensorMulLeft]
    rw [SModule.dayTensorHomEquiv_symm_app_mk, SModule.dayTensorHomEquiv_symm_app_mk]
    dsimp only [dayTensorMulLeftAux]
    rw [← (A.toSModule.dayTensor B.toSModule).map_comp]
    have hnat := SegalGammaOp.smashMiddleFour_naturality u (𝟙 (SegalGammaOp.mk k')) v
      (𝟙 (SegalGammaOp.mk ℓ'))
    rw [SegalGammaOp.smashMap_id] at hnat
    rw [← hnat, (A.toSModule.dayTensor B.toSModule).map_comp,
      SModule.dayTensorMk_naturality, A.mul_naturality, B.mul_naturality, A.map_id, B.map_id]

/-- Curried internal-hom multiplication morphism for `SAlgebra.dayTensor`. -/
def dayTensorMulHom (A B : SAlgebra.{u}) :
    A.toSModule.dayTensor B.toSModule ⟶
      (A.toSModule.dayTensor B.toSModule).internalHom (A.toSModule.dayTensor B.toSModule) :=
  (SModule.dayTensorHomEquiv A.toSModule B.toSModule _).symm (dayTensorMulBilinear A B)

/-- Uncurried smash multiplication on `SModule.dayTensor`. -/
def dayTensorMul (A B : SAlgebra.{u}) {m n : ℕ}
    (x : (A.toSModule.dayTensor B.toSModule).obj m)
    (y : (A.toSModule.dayTensor B.toSModule).obj n) :
    (A.toSModule.dayTensor B.toSModule).obj (m * n) :=
  (((dayTensorMulHom A B).app m x :
    A.toSModule.dayTensor B.toSModule ⟶
      (A.toSModule.dayTensor B.toSModule).shift m)).app n y

/-- Left basepoint absorption for `SAlgebra.dayTensorMul`. -/
@[simp, grind =] lemma dayTensorMul_zero_left (A B : SAlgebra.{u}) {m n : ℕ}
    (y : (A.toSModule.dayTensor B.toSModule).obj n) :
    dayTensorMul A B ((A.toSModule.dayTensor B.toSModule).zero m) y =
      (A.toSModule.dayTensor B.toSModule).zero (m * n) := by
  have hz : ((dayTensorMulHom A B).app m ((A.toSModule.dayTensor B.toSModule).zero m) :
      A.toSModule.dayTensor B.toSModule ⟶ (A.toSModule.dayTensor B.toSModule).shift m) =
      SModule.zeroHom (A.toSModule.dayTensor B.toSModule)
        ((A.toSModule.dayTensor B.toSModule).shift m) := by
    rw [SModule.app_zero]; rfl
  change (((dayTensorMulHom A B).app m ((A.toSModule.dayTensor B.toSModule).zero m) :
      A.toSModule.dayTensor B.toSModule ⟶
        (A.toSModule.dayTensor B.toSModule).shift m)).app n y = _
  rw [hz, SModule.zeroHom_app]; rfl

/-- Right basepoint absorption for `SAlgebra.dayTensorMul`. -/
@[simp, grind =] lemma dayTensorMul_zero_right (A B : SAlgebra.{u}) {m n : ℕ}
    (x : (A.toSModule.dayTensor B.toSModule).obj m) :
    dayTensorMul A B x ((A.toSModule.dayTensor B.toSModule).zero n) =
      (A.toSModule.dayTensor B.toSModule).zero (m * n) :=
  (SModule.app_zero ((dayTensorMulHom A B).app m x :
    A.toSModule.dayTensor B.toSModule ⟶ (A.toSModule.dayTensor B.toSModule).shift m) n)

/-- Evaluation of `SAlgebra.dayTensorMul` on `SModule.dayTensorMk` generators. -/
@[simp, grind =] lemma dayTensorMul_mk (A B : SAlgebra.{u}) {k ℓ k' ℓ' : ℕ}
    (a : A.obj k) (b : B.obj ℓ) (a' : A.obj k') (b' : B.obj ℓ') :
    dayTensorMul A B (SModule.dayTensorMk a b) (SModule.dayTensorMk a' b') =
      (A.toSModule.dayTensor B.toSModule).map
        (SegalGammaOp.smashMiddleFour (SegalGammaOp.mk k) (SegalGammaOp.mk k')
          (SegalGammaOp.mk ℓ) (SegalGammaOp.mk ℓ')).hom
        (SModule.dayTensorMk (A.mul a a') (B.mul b b')) := by
  have h1 : ((dayTensorMulHom A B).app (k * ℓ) (SModule.dayTensorMk a b) :
      A.toSModule.dayTensor B.toSModule ⟶
        (A.toSModule.dayTensor B.toSModule).shift (k * ℓ)) =
      dayTensorMulLeft A B a b := by
    dsimp only [dayTensorMulHom]
    exact SModule.dayTensorHomEquiv_symm_app_mk (dayTensorMulBilinear A B) a b
  dsimp only [dayTensorMul]
  rw [h1]
  dsimp only [dayTensorMulLeft]
  exact SModule.dayTensorHomEquiv_symm_app_mk (dayTensorMulLeftAux A B a b) a' b'

/-- Bifunctorial naturality of `SAlgebra.dayTensorMul` with respect to `SegalGammaOp.smashMap`. -/
lemma dayTensorMul_naturality (A B : SAlgebra.{u}) {m₁ m₂ n₁ n₂ : ℕ}
    (f : SegalGammaOp.mk m₁ ⟶ SegalGammaOp.mk m₂)
    (g : SegalGammaOp.mk n₁ ⟶ SegalGammaOp.mk n₂)
    (x : (A.toSModule.dayTensor B.toSModule).obj m₁)
    (y : (A.toSModule.dayTensor B.toSModule).obj n₁) :
    (A.toSModule.dayTensor B.toSModule).map (SegalGammaOp.smashMap f g) (dayTensorMul A B x y) =
      dayTensorMul A B ((A.toSModule.dayTensor B.toSModule).map f x)
        ((A.toSModule.dayTensor B.toSModule).map g y) := by
  let hx : A.toSModule.dayTensor B.toSModule ⟶ (A.toSModule.dayTensor B.toSModule).shift m₁ :=
    (dayTensorMulHom A B).app m₁ x
  let hx' : A.toSModule.dayTensor B.toSModule ⟶ (A.toSModule.dayTensor B.toSModule).shift m₂ :=
    (dayTensorMulHom A B).app m₂ ((A.toSModule.dayTensor B.toSModule).map f x)
  have hnat : hx' = hx ≫ (A.toSModule.dayTensor B.toSModule).shiftMap f :=
    (SModule.naturality (dayTensorMulHom A B) f x).trans rfl
  let z : (A.toSModule.dayTensor B.toSModule).obj (m₁ * n₁) := hx.app n₁ y
  have hs : hx'.app n₂ ((A.toSModule.dayTensor B.toSModule).map g y) =
      (A.toSModule.dayTensor B.toSModule).map
        (SegalGammaOp.smashMap f (𝟙 (SegalGammaOp.mk n₂)))
        ((A.toSModule.dayTensor B.toSModule).map
          (SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk m₁)) g) z) := by
    rw [hnat, SModule.comp_app, SModule.naturality hx g y, SModule.shiftMap_app]
    rfl
  have hcomp := ((A.toSModule.dayTensor B.toSModule).map_comp
    (SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk m₁)) g)
    (SegalGammaOp.smashMap f (𝟙 (SegalGammaOp.mk n₂))) z).symm
  rw [← SegalGammaOp.smashMap_comp, Category.id_comp, Category.comp_id] at hcomp
  exact (hs.trans hcomp).symm

/-- Lydakis--Day convolution tensor product `SAlgebra.dayTensor A B hA hB` of commutative
$\mathbb{S}$-algebras. -/
def dayTensor (A B : SAlgebra.{u}) (_hA : IsCommSAlgebra A) (_hB : IsCommSAlgebra B) :
    SAlgebra.{u} where
  toSModule := A.toSModule.dayTensor B.toSModule
  one := SModule.dayTensorMk A.one B.one
  mul := dayTensorMul A B
  mul_zero_left {m n} y := dayTensorMul_zero_left A B y
  mul_zero_right {m n} x := dayTensorMul_zero_right A B x
  mul_naturality := dayTensorMul_naturality A B
  one_mul {n} y := by
    refine SModule.dayTensor_induction (by
      rw [dayTensorMul_zero_right, (A.toSModule.dayTensor B.toSModule).map_zero])
      (fun {k' ℓ'} a' b' g ↦ ?_) y
    change (A.toSModule.dayTensor B.toSModule).map (SegalGammaOp.smashLeftUnitor _).hom
        (dayTensorMul A B (SModule.dayTensorMk A.one B.one)
          ((A.toSModule.dayTensor B.toSModule).map g (SModule.dayTensorMk a' b'))) = _
    rw [← (A.toSModule.dayTensor B.toSModule).map_id 1 (SModule.dayTensorMk A.one B.one),
      ← dayTensorMul_naturality A B, ← (A.toSModule.dayTensor B.toSModule).map_comp,
      SegalGammaOp.smashLeftUnitor_naturality g, (A.toSModule.dayTensor B.toSModule).map_comp]
    congr 1
    rw [dayTensorMul_mk,
      ← (A.toSModule.dayTensor B.toSModule).map_comp, SegalGammaOp.smashMiddleFour_leftUnitor,
      SModule.dayTensorMk_naturality, A.one_mul, B.one_mul]
  mul_one {m} x := by
    refine SModule.dayTensor_induction (by
      rw [dayTensorMul_zero_left, (A.toSModule.dayTensor B.toSModule).map_zero])
      (fun {k ℓ} a b f ↦ ?_) x
    change (A.toSModule.dayTensor B.toSModule).map (SegalGammaOp.smashRightUnitor _).hom
        (dayTensorMul A B ((A.toSModule.dayTensor B.toSModule).map f (SModule.dayTensorMk a b))
          (SModule.dayTensorMk A.one B.one)) = _
    rw [← (A.toSModule.dayTensor B.toSModule).map_id 1 (SModule.dayTensorMk A.one B.one),
      ← dayTensorMul_naturality A B, ← (A.toSModule.dayTensor B.toSModule).map_comp,
      SegalGammaOp.smashRightUnitor_naturality f, (A.toSModule.dayTensor B.toSModule).map_comp]
    congr 1
    rw [dayTensorMul_mk,
      ← (A.toSModule.dayTensor B.toSModule).map_comp, SegalGammaOp.smashMiddleFour_rightUnitor,
      SModule.dayTensorMk_naturality, A.mul_one, B.mul_one]
  mul_assoc {m₁ m₂ m₃} x y z := by
    refine SModule.dayTensor_induction (by
      change (A.toSModule.dayTensor B.toSModule).map _ (dayTensorMul A B (dayTensorMul A B
        ((A.toSModule.dayTensor B.toSModule).zero m₁) y) z) =
        dayTensorMul A B ((A.toSModule.dayTensor B.toSModule).zero m₁) (dayTensorMul A B y z)
      rw [dayTensorMul_zero_left, dayTensorMul_zero_left, dayTensorMul_zero_left,
        (A.toSModule.dayTensor B.toSModule).map_zero])
      (fun {k₁ ℓ₁} a₁ b₁ f₁ ↦ ?_) x
    refine SModule.dayTensor_induction (by
      change (A.toSModule.dayTensor B.toSModule).map _ (dayTensorMul A B (dayTensorMul A B _
        ((A.toSModule.dayTensor B.toSModule).zero m₂)) z) =
        dayTensorMul A B _ (dayTensorMul A B ((A.toSModule.dayTensor B.toSModule).zero m₂) z)
      rw [dayTensorMul_zero_right, dayTensorMul_zero_left, dayTensorMul_zero_left,
        dayTensorMul_zero_right, (A.toSModule.dayTensor B.toSModule).map_zero])
      (fun {k₂ ℓ₂} a₂ b₂ f₂ ↦ ?_) y
    refine SModule.dayTensor_induction (by
      change (A.toSModule.dayTensor B.toSModule).map _ (dayTensorMul A B _
        ((A.toSModule.dayTensor B.toSModule).zero m₃)) =
        dayTensorMul A B _ (dayTensorMul A B _ ((A.toSModule.dayTensor B.toSModule).zero m₃))
      rw [dayTensorMul_zero_right, dayTensorMul_zero_right, dayTensorMul_zero_right,
        (A.toSModule.dayTensor B.toSModule).map_zero])
      (fun {k₃ ℓ₃} a₃ b₃ f₃ ↦ ?_) z
    change (A.toSModule.dayTensor B.toSModule).map (SegalGammaOp.smashAssociator _ _ _).hom
        (dayTensorMul A B (dayTensorMul A B
            ((A.toSModule.dayTensor B.toSModule).map f₁ (SModule.dayTensorMk a₁ b₁))
            ((A.toSModule.dayTensor B.toSModule).map f₂ (SModule.dayTensorMk a₂ b₂)))
          ((A.toSModule.dayTensor B.toSModule).map f₃ (SModule.dayTensorMk a₃ b₃))) =
      dayTensorMul A B ((A.toSModule.dayTensor B.toSModule).map f₁ (SModule.dayTensorMk a₁ b₁))
        (dayTensorMul A B ((A.toSModule.dayTensor B.toSModule).map f₂ (SModule.dayTensorMk a₂ b₂))
          ((A.toSModule.dayTensor B.toSModule).map f₃ (SModule.dayTensorMk a₃ b₃)))
    rw [← dayTensorMul_naturality A B f₁ f₂,
      ← dayTensorMul_naturality A B (SegalGammaOp.smashMap f₁ f₂) f₃,
      ← dayTensorMul_naturality A B f₂ f₃,
      ← dayTensorMul_naturality A B f₁ (SegalGammaOp.smashMap f₂ f₃),
      ← (A.toSModule.dayTensor B.toSModule).map_comp,
      SegalGammaOp.smashAssociator_naturality f₁ f₂ f₃,
      (A.toSModule.dayTensor B.toSModule).map_comp]
    congr 1
    have hLHS : dayTensorMul A B
        (dayTensorMul A B (SModule.dayTensorMk a₁ b₁) (SModule.dayTensorMk a₂ b₂))
        (SModule.dayTensorMk a₃ b₃) =
      (A.toSModule.dayTensor B.toSModule).map
        ((SegalGammaOp.smashMiddleFour (SegalGammaOp.mk (k₁ * k₂)) (SegalGammaOp.mk k₃)
            (SegalGammaOp.mk (ℓ₁ * ℓ₂)) (SegalGammaOp.mk ℓ₃)).hom ≫
          SegalGammaOp.smashMap
            (SegalGammaOp.smashMiddleFour (SegalGammaOp.mk k₁) (SegalGammaOp.mk k₂)
              (SegalGammaOp.mk ℓ₁) (SegalGammaOp.mk ℓ₂)).hom
            (𝟙 (SegalGammaOp.mk (k₃ * ℓ₃))))
        (SModule.dayTensorMk (A.mul (A.mul a₁ a₂) a₃) (B.mul (B.mul b₁ b₂) b₃)) := by
      rw [dayTensorMul_mk,
        ← (A.toSModule.dayTensor B.toSModule).map_id (k₃ * ℓ₃) (SModule.dayTensorMk a₃ b₃),
        ← dayTensorMul_naturality A B, dayTensorMul_mk,
        ← (A.toSModule.dayTensor B.toSModule).map_comp]
    have hRHS : dayTensorMul A B (SModule.dayTensorMk a₁ b₁)
        (dayTensorMul A B (SModule.dayTensorMk a₂ b₂) (SModule.dayTensorMk a₃ b₃)) =
      (A.toSModule.dayTensor B.toSModule).map
        ((SegalGammaOp.smashMiddleFour (SegalGammaOp.mk k₁) (SegalGammaOp.mk (k₂ * k₃))
            (SegalGammaOp.mk ℓ₁) (SegalGammaOp.mk (ℓ₂ * ℓ₃))).hom ≫
          SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk (k₁ * ℓ₁)))
            (SegalGammaOp.smashMiddleFour (SegalGammaOp.mk k₂) (SegalGammaOp.mk k₃)
              (SegalGammaOp.mk ℓ₂) (SegalGammaOp.mk ℓ₃)).hom)
        (SModule.dayTensorMk (A.mul a₁ (A.mul a₂ a₃)) (B.mul b₁ (B.mul b₂ b₃))) := by
      rw [dayTensorMul_mk,
        ← (A.toSModule.dayTensor B.toSModule).map_id (k₁ * ℓ₁) (SModule.dayTensorMk a₁ b₁),
        ← dayTensorMul_naturality A B, dayTensorMul_mk,
        ← (A.toSModule.dayTensor B.toSModule).map_comp]
    rw [hLHS, hRHS, ← (A.toSModule.dayTensor B.toSModule).map_comp,
      Category.assoc, SegalGammaOp.smashMiddleFour_assoc,
      (A.toSModule.dayTensor B.toSModule).map_comp,
      (A.toSModule.dayTensor B.toSModule).map_comp,
      SModule.dayTensorMk_naturality, A.mul_assoc, B.mul_assoc]
    exact ((A.toSModule.dayTensor B.toSModule).map_comp _ _ _).symm

/-- Underlying $\mathbb{S}$-module of `SAlgebra.dayTensor`. -/
@[simp, grind =] lemma dayTensor_toSModule (A B : SAlgebra.{u}) (hA : IsCommSAlgebra A)
    (hB : IsCommSAlgebra B) :
    (dayTensor A B hA hB).toSModule = A.toSModule.dayTensor B.toSModule := rfl

/-- Levelwise zero of `SAlgebra.dayTensor`. -/
@[simp, grind =] lemma dayTensor_zero (A B : SAlgebra.{u}) (hA : IsCommSAlgebra A)
    (hB : IsCommSAlgebra B) (m : ℕ) :
    (dayTensor A B hA hB).zero m = (A.toSModule.dayTensor B.toSModule).zero m := rfl

/-- Functorial action of `SAlgebra.dayTensor`. -/
@[simp, grind =] lemma dayTensor_map (A B : SAlgebra.{u}) (hA : IsCommSAlgebra A)
    (hB : IsCommSAlgebra B) {m n : ℕ} (f : SegalGammaOp.mk m ⟶ SegalGammaOp.mk n)
    (x : (dayTensor A B hA hB).obj m) :
    (dayTensor A B hA hB).map f x = (A.toSModule.dayTensor B.toSModule).map f x := rfl

/-- Unit element of `SAlgebra.dayTensor`. -/
@[simp, grind =] lemma dayTensor_one (A B : SAlgebra.{u}) (hA : IsCommSAlgebra A)
    (hB : IsCommSAlgebra B) :
    (dayTensor A B hA hB).one = SModule.dayTensorMk A.one B.one := rfl

/-- Multiplication of `SAlgebra.dayTensor` evaluates via `SAlgebra.dayTensorMul`. -/
@[simp, grind =] lemma dayTensor_mul (A B : SAlgebra.{u}) (hA : IsCommSAlgebra A)
    (hB : IsCommSAlgebra B) {m n : ℕ}
    (x : (A.toSModule.dayTensor B.toSModule).obj m)
    (y : (A.toSModule.dayTensor B.toSModule).obj n) :
    (dayTensor A B hA hB).mul x y = dayTensorMul A B x y := rfl

/-- Evaluation of smash multiplication on `SModule.dayTensorMk` in `SAlgebra.dayTensor`. -/
@[grind =] lemma dayTensor_mul_mk (A B : SAlgebra.{u}) (hA : IsCommSAlgebra A)
    (hB : IsCommSAlgebra B) {k ℓ k' ℓ' : ℕ} (a : A.obj k) (b : B.obj ℓ)
    (a' : A.obj k') (b' : B.obj ℓ') :
    (dayTensor A B hA hB).mul (SModule.dayTensorMk a b) (SModule.dayTensorMk a' b') =
      (dayTensor A B hA hB).map
        (SegalGammaOp.smashMiddleFour (SegalGammaOp.mk k) (SegalGammaOp.mk k')
          (SegalGammaOp.mk ℓ) (SegalGammaOp.mk ℓ')).hom
        (SModule.dayTensorMk (A.mul a a') (B.mul b b')) :=
  dayTensorMul_mk A B a b a' b'

/-- Commutativity of the Lydakis--Day convolution tensor product `SAlgebra.dayTensor`. -/
theorem isCommSAlgebra_dayTensor (A B : SAlgebra.{u}) (hA : IsCommSAlgebra A)
    (hB : IsCommSAlgebra B) : IsCommSAlgebra (dayTensor A B hA hB) := by
  intro m n x y
  suffices h : ∀ (x' : (A.toSModule.dayTensor B.toSModule).obj m)
      (y' : (A.toSModule.dayTensor B.toSModule).obj n),
      (A.toSModule.dayTensor B.toSModule).map
          (SegalGammaOp.smashBraiding (SegalGammaOp.mk m) (SegalGammaOp.mk n)).hom
          (dayTensorMul A B x' y') = dayTensorMul A B y' x' from h x y
  intro x' y'
  refine SModule.dayTensor_induction (by simp) (fun {k ℓ} a b f ↦ ?_) x'
  refine SModule.dayTensor_induction (by simp) (fun {k' ℓ'} a' b' g ↦ ?_) y'
  rw [← dayTensorMul_naturality A B f g, ← dayTensorMul_naturality A B g f,
    ← (A.toSModule.dayTensor B.toSModule).map_comp, SegalGammaOp.smashBraiding_naturality f g,
    (A.toSModule.dayTensor B.toSModule).map_comp]
  congr 1
  rw [dayTensorMul_mk, dayTensorMul_mk, ← (A.toSModule.dayTensor B.toSModule).map_comp,
    SegalGammaOp.smashMiddleFour_braiding, (A.toSModule.dayTensor B.toSModule).map_comp,
    SModule.dayTensorMk_naturality, hA a a', hB b b']

/-- Canonical left inclusion $A \longrightarrow A \otimes_{\mathrm{Day}} B$ of commutative
$\mathbb{S}$-algebras. -/
def dayTensorInl (A B : SAlgebra.{u}) (hA : IsCommSAlgebra A) (hB : IsCommSAlgebra B) :
    A ⟶ dayTensor A B hA hB where
  toHom := SModule.homMk
    (fun k a ↦ (A.toSModule.dayTensor B.toSModule).map
      (SegalGammaOp.smashRightUnitor (SegalGammaOp.mk k)).hom (SModule.dayTensorMk a B.one))
    (fun k ↦ by
      rw [SModule.dayTensorMk_zero_left, (A.toSModule.dayTensor B.toSModule).map_zero]; rfl)
    (fun {k₁ k₂} f a ↦ by
      change (A.toSModule.dayTensor B.toSModule).map
          (SegalGammaOp.smashRightUnitor (SegalGammaOp.mk k₂)).hom
          (SModule.dayTensorMk (A.map f a) B.one) =
        (A.toSModule.dayTensor B.toSModule).map f ((A.toSModule.dayTensor B.toSModule).map
          (SegalGammaOp.smashRightUnitor (SegalGammaOp.mk k₁)).hom
          (SModule.dayTensorMk a B.one))
      conv_lhs =>
        rw [← B.map_id 1 B.one, ← SModule.dayTensorMk_naturality,
          ← (A.toSModule.dayTensor B.toSModule).map_comp]
      conv_rhs =>
        rw [← (A.toSModule.dayTensor B.toSModule).map_comp]
      rw [SegalGammaOp.smashRightUnitor_naturality f])
  map_one := by
    change (A.toSModule.dayTensor B.toSModule).map
        (SegalGammaOp.smashRightUnitor (SegalGammaOp.mk 1)).hom
        (SModule.dayTensorMk A.one B.one) = SModule.dayTensorMk A.one B.one
    rw [SegalGammaOp.smashRightUnitor_mk_one]
    exact (A.toSModule.dayTensor B.toSModule).map_id 1 (SModule.dayTensorMk A.one B.one)
  map_mul {k₁ k₂} a₁ a₂ := by
    change (A.toSModule.dayTensor B.toSModule).map
        (SegalGammaOp.smashRightUnitor (SegalGammaOp.mk (k₁ * k₂))).hom
        (SModule.dayTensorMk (A.mul a₁ a₂) B.one) =
      dayTensorMul A B
        ((A.toSModule.dayTensor B.toSModule).map (SegalGammaOp.smashRightUnitor _).hom
          (SModule.dayTensorMk a₁ B.one))
        ((A.toSModule.dayTensor B.toSModule).map (SegalGammaOp.smashRightUnitor _).hom
          (SModule.dayTensorMk a₂ B.one))
    rw [← dayTensorMul_naturality A B, dayTensorMul_mk,
      ← (A.toSModule.dayTensor B.toSModule).map_comp,
      SegalGammaOp.smashMiddleFour_rightUnitor_factor]
    have hB1 : B.mul B.one B.one = B.one := by
      have h := B.one_mul B.one
      rw [SegalGammaOp.smashLeftUnitor_mk_one] at h
      exact (B.map_id 1 _).symm.trans h
    rw [hB1]

/-- Levelwise evaluation of `SAlgebra.dayTensorInl`. -/
@[simp, grind =] lemma dayTensorInl_toHom_app (A B : SAlgebra.{u}) (hA : IsCommSAlgebra A)
    (hB : IsCommSAlgebra B) (k : ℕ) (a : A.obj k) :
    (dayTensorInl A B hA hB).toHom.app k a =
      (A.toSModule.dayTensor B.toSModule).map
        (SegalGammaOp.smashRightUnitor (SegalGammaOp.mk k)).hom
        (SModule.dayTensorMk a B.one) := rfl

/-- Canonical right inclusion $B \longrightarrow A \otimes_{\mathrm{Day}} B$ of commutative
$\mathbb{S}$-algebras. -/
def dayTensorInr (A B : SAlgebra.{u}) (hA : IsCommSAlgebra A) (hB : IsCommSAlgebra B) :
    B ⟶ dayTensor A B hA hB where
  toHom := SModule.homMk
    (fun ℓ b ↦ (A.toSModule.dayTensor B.toSModule).map
      (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).hom (SModule.dayTensorMk A.one b))
    (fun ℓ ↦ by
      rw [SModule.dayTensorMk_zero_right, (A.toSModule.dayTensor B.toSModule).map_zero]; rfl)
    (fun {ℓ₁ ℓ₂} g b ↦ by
      change (A.toSModule.dayTensor B.toSModule).map
          (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ₂)).hom
          (SModule.dayTensorMk A.one (B.map g b)) =
        (A.toSModule.dayTensor B.toSModule).map g ((A.toSModule.dayTensor B.toSModule).map
          (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ₁)).hom
          (SModule.dayTensorMk A.one b))
      conv_lhs =>
        rw [← A.map_id 1 A.one, ← SModule.dayTensorMk_naturality,
          ← (A.toSModule.dayTensor B.toSModule).map_comp]
      conv_rhs =>
        rw [← (A.toSModule.dayTensor B.toSModule).map_comp]
      rw [SegalGammaOp.smashLeftUnitor_naturality g])
  map_one := by
    change (A.toSModule.dayTensor B.toSModule).map
        (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk 1)).hom
        (SModule.dayTensorMk A.one B.one) = SModule.dayTensorMk A.one B.one
    rw [SegalGammaOp.smashLeftUnitor_mk_one]
    exact (A.toSModule.dayTensor B.toSModule).map_id 1 (SModule.dayTensorMk A.one B.one)
  map_mul {ℓ₁ ℓ₂} b₁ b₂ := by
    change (A.toSModule.dayTensor B.toSModule).map
        (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk (ℓ₁ * ℓ₂))).hom
        (SModule.dayTensorMk A.one (B.mul b₁ b₂)) =
      dayTensorMul A B
        ((A.toSModule.dayTensor B.toSModule).map (SegalGammaOp.smashLeftUnitor _).hom
          (SModule.dayTensorMk A.one b₁))
        ((A.toSModule.dayTensor B.toSModule).map (SegalGammaOp.smashLeftUnitor _).hom
          (SModule.dayTensorMk A.one b₂))
    rw [← dayTensorMul_naturality A B, dayTensorMul_mk,
      ← (A.toSModule.dayTensor B.toSModule).map_comp,
      SegalGammaOp.smashMiddleFour_leftUnitor_factor]
    have hA1 : A.mul A.one A.one = A.one := by
      have h := A.one_mul A.one
      rw [SegalGammaOp.smashLeftUnitor_mk_one] at h
      exact (A.map_id 1 _).symm.trans h
    rw [hA1]

/-- Levelwise evaluation of `SAlgebra.dayTensorInr`. -/
@[simp, grind =] lemma dayTensorInr_toHom_app (A B : SAlgebra.{u}) (hA : IsCommSAlgebra A)
    (hB : IsCommSAlgebra B) (ℓ : ℕ) (b : B.obj ℓ) :
    (dayTensorInr A B hA hB).toHom.app ℓ b =
      (A.toSModule.dayTensor B.toSModule).map
        (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).hom
        (SModule.dayTensorMk A.one b) := rfl

/-- Multiplying `SAlgebra.dayTensorInl` and `SAlgebra.dayTensorInr` recovers
`SModule.dayTensorMk`. -/
@[grind =] lemma dayTensorInl_mul_dayTensorInr (A B : SAlgebra.{u}) (hA : IsCommSAlgebra A)
    (hB : IsCommSAlgebra B) {k ℓ : ℕ} (a : A.obj k) (b : B.obj ℓ) :
    (dayTensor A B hA hB).mul ((dayTensorInl A B hA hB).toHom.app k a)
        ((dayTensorInr A B hA hB).toHom.app ℓ b) =
      SModule.dayTensorMk a b := by
  change dayTensorMul A B ((dayTensorInl A B hA hB).toHom.app k a)
      ((dayTensorInr A B hA hB).toHom.app ℓ b) = SModule.dayTensorMk a b
  rw [dayTensorInl_toHom_app, dayTensorInr_toHom_app, ← dayTensorMul_naturality A B,
    dayTensorMul_mk]
  have ha1 : A.mul a A.one = A.map (SegalGammaOp.smashRightUnitor (SegalGammaOp.mk k)).inv a :=
    calc A.mul a A.one = A.map (𝟙 _) (A.mul a A.one) := (A.map_id _ _).symm
      _ = A.map ((SegalGammaOp.smashRightUnitor _).hom ≫ (SegalGammaOp.smashRightUnitor _).inv)
            (A.mul a A.one) := by rw [Iso.hom_inv_id]
      _ = A.map (SegalGammaOp.smashRightUnitor (SegalGammaOp.mk k)).inv
            (A.map (SegalGammaOp.smashRightUnitor (SegalGammaOp.mk k)).hom (A.mul a A.one)) :=
          A.map_comp _ _ _
      _ = A.map (SegalGammaOp.smashRightUnitor (SegalGammaOp.mk k)).inv a := by rw [A.mul_one a]
  have hb1 : B.mul B.one b = B.map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).inv b :=
    calc B.mul B.one b = B.map (𝟙 _) (B.mul B.one b) := (B.map_id _ _).symm
      _ = B.map ((SegalGammaOp.smashLeftUnitor _).hom ≫ (SegalGammaOp.smashLeftUnitor _).inv)
            (B.mul B.one b) := by rw [Iso.hom_inv_id]
      _ = B.map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).inv
            (B.map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).hom (B.mul B.one b)) :=
          B.map_comp _ _ _
      _ = B.map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).inv b := by rw [B.one_mul b]
  rw [ha1, hb1, ← SModule.dayTensorMk_naturality,
    ← (A.toSModule.dayTensor B.toSModule).map_comp,
    ← (A.toSModule.dayTensor B.toSModule).map_comp,
    SegalGammaOp.smashMiddleFour_unitor_inv_mul, (A.toSModule.dayTensor B.toSModule).map_id]

/-- Lift a pair of $\mathbb{S}$-algebra morphisms into a commutative $\mathbb{S}$-algebra $C$
to `SAlgebra.dayTensor`. -/
def dayTensorLiftHom {A B C : SAlgebra.{u}} (hA : IsCommSAlgebra A)
    (hB : IsCommSAlgebra B) (hC : IsCommSAlgebra C) (f : A ⟶ C) (g : B ⟶ C) :
    dayTensor A B hA hB ⟶ C where
  toHom := (SModule.dayTensorHomEquiv A.toSModule B.toSModule C.toSModule).symm
    { app := fun a b ↦ C.mul (f.toHom.app _ a) (g.toHom.app _ b)
      app_zero_left' := fun b ↦ by rw [SModule.app_zero, C.mul_zero_left]
      app_zero_right' := fun a ↦ by rw [SModule.app_zero, C.mul_zero_right]
      naturality' := fun u v a b ↦ by
        rw [C.mul_naturality, SModule.naturality, SModule.naturality] }
  map_one := by
    change ((SModule.dayTensorHomEquiv A.toSModule B.toSModule C.toSModule).symm
      { app := fun a b ↦ C.mul (f.toHom.app _ a) (g.toHom.app _ b)
        app_zero_left' := fun b ↦ by rw [SModule.app_zero, C.mul_zero_left]
        app_zero_right' := fun a ↦ by rw [SModule.app_zero, C.mul_zero_right]
        naturality' := fun u v a b ↦ by
          rw [C.mul_naturality, SModule.naturality, SModule.naturality] }).app (1 * 1)
        (SModule.dayTensorMk A.one B.one) = C.one
    rw [SModule.dayTensorHomEquiv_symm_app_mk]
    dsimp only
    rw [f.map_one, g.map_one]
    have h1 := C.one_mul C.one
    rw [SegalGammaOp.smashLeftUnitor_mk_one] at h1
    exact (C.map_id 1 _).symm.trans h1
  map_mul {m n} x y := by
    let φ : A.toSModule.dayTensor B.toSModule ⟶ C.toSModule :=
      (SModule.dayTensorHomEquiv A.toSModule B.toSModule C.toSModule).symm
        { app := fun a b ↦ C.mul (f.toHom.app _ a) (g.toHom.app _ b)
          app_zero_left' := fun b ↦ by rw [SModule.app_zero, C.mul_zero_left]
          app_zero_right' := fun a ↦ by rw [SModule.app_zero, C.mul_zero_right]
          naturality' := fun u v a b ↦ by
            rw [C.mul_naturality, SModule.naturality, SModule.naturality] }
    suffices h : ∀ (x' : (A.toSModule.dayTensor B.toSModule).obj m)
        (y' : (A.toSModule.dayTensor B.toSModule).obj n),
        φ.app (m * n) (dayTensorMul A B x' y') = C.mul (φ.app m x') (φ.app n y') from h x y
    intro x' y'
    refine SModule.dayTensor_induction (by
      rw [dayTensorMul_zero_left, SModule.app_zero, SModule.app_zero, C.mul_zero_left])
      (fun {k₁ ℓ₁} a₁ b₁ p ↦ ?_) x'
    refine SModule.dayTensor_induction (by
      rw [dayTensorMul_zero_right, SModule.app_zero, SModule.app_zero, C.mul_zero_right])
      (fun {k₂ ℓ₂} a₂ b₂ q ↦ ?_) y'
    rw [← dayTensorMul_naturality A B p q, SModule.naturality φ,
      SModule.naturality φ p, SModule.naturality φ q, ← C.mul_naturality]
    congr 1
    rw [dayTensorMul_mk, SModule.naturality φ,
      SModule.dayTensorHomEquiv_symm_app_mk, SModule.dayTensorHomEquiv_symm_app_mk,
      SModule.dayTensorHomEquiv_symm_app_mk]
    dsimp only
    rw [f.map_mul, g.map_mul, hC.mul_mul_mul_comm]

private lemma dayTensor_hom_app_zero {A B C : SAlgebra.{u}} {hA : IsCommSAlgebra A}
    {hB : IsCommSAlgebra B} (φ : dayTensor A B hA hB ⟶ C) (m : ℕ) :
    φ.toHom.app m ((A.toSModule.dayTensor B.toSModule).zero m) = C.zero m :=
  SModule.app_zero φ.toHom m

private lemma dayTensor_hom_app_map {A B C : SAlgebra.{u}} {hA : IsCommSAlgebra A}
    {hB : IsCommSAlgebra B} (φ : dayTensor A B hA hB ⟶ C) {k m : ℕ}
    (p : SegalGammaOp.mk k ⟶ SegalGammaOp.mk m)
    (w : (A.toSModule.dayTensor B.toSModule).obj k) :
    φ.toHom.app m ((A.toSModule.dayTensor B.toSModule).map p w) =
      C.map p (φ.toHom.app k w) :=
  SModule.naturality φ.toHom p w

/-- Universal coproduct equivalence `(dayTensor A B hA hB ⟶ C) ≃ (A ⟶ C) × (B ⟶ C)` in
commutative $\mathbb{S}$-algebras. -/
def dayTensorHomEquiv (A B C : SAlgebra.{u}) (hA : IsCommSAlgebra A) (hB : IsCommSAlgebra B)
    (hC : IsCommSAlgebra C) :
    (dayTensor A B hA hB ⟶ C) ≃ (A ⟶ C) × (B ⟶ C) where
  toFun φ := (dayTensorInl A B hA hB ≫ φ, dayTensorInr A B hA hB ≫ φ)
  invFun fg := dayTensorLiftHom hA hB hC fg.1 fg.2
  left_inv φ := hom_ext fun m z ↦ by
    suffices h : ∀ z' : (A.toSModule.dayTensor B.toSModule).obj m,
        (dayTensorLiftHom hA hB hC (dayTensorInl A B hA hB ≫ φ)
          (dayTensorInr A B hA hB ≫ φ)).toHom.app m z' = φ.toHom.app m z' from h z
    intro z'
    refine SModule.dayTensor_induction (by
      rw [dayTensor_hom_app_zero, dayTensor_hom_app_zero])
      (fun {k ℓ} a b p ↦ ?_) z'
    rw [dayTensor_hom_app_map, dayTensor_hom_app_map]
    congr 1
    have hmk : SModule.dayTensorMk a b =
        (dayTensor A B hA hB).mul ((dayTensorInl A B hA hB).toHom.app k a)
          ((dayTensorInr A B hA hB).toHom.app ℓ b) :=
      (dayTensorInl_mul_dayTensorInr A B hA hB a b).symm
    rw [hmk, (dayTensorLiftHom hA hB hC (dayTensorInl A B hA hB ≫ φ)
        (dayTensorInr A B hA hB ≫ φ)).map_mul, φ.map_mul]
    have hL : (dayTensorLiftHom hA hB hC (dayTensorInl A B hA hB ≫ φ)
          (dayTensorInr A B hA hB ≫ φ)).toHom.app k ((dayTensorInl A B hA hB).toHom.app k a) =
        φ.toHom.app k ((dayTensorInl A B hA hB).toHom.app k a) := by
      dsimp only [dayTensorLiftHom]
      rw [dayTensorInl_toHom_app, SModule.naturality, SModule.dayTensorHomEquiv_symm_app_mk]
      dsimp only [comp_toHom, SModule.comp_app]
      rw [dayTensorInl_toHom_app, (dayTensorInr A B hA hB).map_one, φ.map_one, C.mul_one]
    have hR : (dayTensorLiftHom hA hB hC (dayTensorInl A B hA hB ≫ φ)
          (dayTensorInr A B hA hB ≫ φ)).toHom.app ℓ ((dayTensorInr A B hA hB).toHom.app ℓ b) =
        φ.toHom.app ℓ ((dayTensorInr A B hA hB).toHom.app ℓ b) := by
      dsimp only [dayTensorLiftHom]
      rw [dayTensorInr_toHom_app, SModule.naturality, SModule.dayTensorHomEquiv_symm_app_mk]
      dsimp only [comp_toHom, SModule.comp_app]
      rw [dayTensorInr_toHom_app, (dayTensorInl A B hA hB).map_one, φ.map_one, C.one_mul]
    rw [hL, hR]
  right_inv fg := Prod.ext
    (hom_ext fun k a ↦ by
      change (dayTensorLiftHom hA hB hC fg.1 fg.2).toHom.app k
          ((dayTensorInl A B hA hB).toHom.app k a) = fg.1.toHom.app k a
      dsimp only [dayTensorLiftHom]
      rw [dayTensorInl_toHom_app, SModule.naturality, SModule.dayTensorHomEquiv_symm_app_mk]
      dsimp only
      rw [fg.2.map_one, C.mul_one])
    (hom_ext fun ℓ b ↦ by
      change (dayTensorLiftHom hA hB hC fg.1 fg.2).toHom.app ℓ
          ((dayTensorInr A B hA hB).toHom.app ℓ b) = fg.2.toHom.app ℓ b
      dsimp only [dayTensorLiftHom]
      rw [dayTensorInr_toHom_app, SModule.naturality, SModule.dayTensorHomEquiv_symm_app_mk]
      dsimp only
      rw [fg.1.map_one, C.one_mul])

/-- Forward evaluation of `SAlgebra.dayTensorHomEquiv`. -/
@[simp, grind =] lemma dayTensorHomEquiv_apply {A B C : SAlgebra.{u}} (hA : IsCommSAlgebra A)
    (hB : IsCommSAlgebra B) (hC : IsCommSAlgebra C) (φ : dayTensor A B hA hB ⟶ C) :
    dayTensorHomEquiv A B C hA hB hC φ =
      (dayTensorInl A B hA hB ≫ φ, dayTensorInr A B hA hB ≫ φ) := rfl

/-- Evaluation of the inverse of `SAlgebra.dayTensorHomEquiv` on `SModule.dayTensorMk`. -/
@[simp, grind =] lemma dayTensorHomEquiv_symm_toHom_app_mk {A B C : SAlgebra.{u}}
    (hA : IsCommSAlgebra A) (hB : IsCommSAlgebra B) (hC : IsCommSAlgebra C)
    (fg : (A ⟶ C) × (B ⟶ C)) {k ℓ : ℕ} (a : A.obj k) (b : B.obj ℓ) :
    ((dayTensorHomEquiv A B C hA hB hC).symm fg).toHom.app (k * ℓ) (SModule.dayTensorMk a b) =
      C.mul (fg.1.toHom.app k a) (fg.2.toHom.app ℓ b) := by
  change ((dayTensorLiftHom hA hB hC fg.1 fg.2).toHom).app (k * ℓ) (SModule.dayTensorMk a b) = _
  dsimp only [dayTensorLiftHom]
  rw [SModule.dayTensorHomEquiv_symm_app_mk]

/-- Precomposing the inverse of `SAlgebra.dayTensorHomEquiv` with `SAlgebra.dayTensorInl`
recovers the first morphism. -/
@[simp, grind =] lemma dayTensorInl_comp_dayTensorHomEquiv_symm {A B C : SAlgebra.{u}}
    (hA : IsCommSAlgebra A) (hB : IsCommSAlgebra B) (hC : IsCommSAlgebra C)
    (fg : (A ⟶ C) × (B ⟶ C)) :
    dayTensorInl A B hA hB ≫ (dayTensorHomEquiv A B C hA hB hC).symm fg = fg.1 :=
  congrArg Prod.fst ((dayTensorHomEquiv A B C hA hB hC).apply_symm_apply fg)

/-- Precomposing the inverse of `SAlgebra.dayTensorHomEquiv` with `SAlgebra.dayTensorInr`
recovers the second morphism. -/
@[simp, grind =] lemma dayTensorInr_comp_dayTensorHomEquiv_symm {A B C : SAlgebra.{u}}
    (hA : IsCommSAlgebra A) (hB : IsCommSAlgebra B) (hC : IsCommSAlgebra C)
    (fg : (A ⟶ C) × (B ⟶ C)) :
    dayTensorInr A B hA hB ≫ (dayTensorHomEquiv A B C hA hB hC).symm fg = fg.2 :=
  congrArg Prod.snd ((dayTensorHomEquiv A B C hA hB hC).apply_symm_apply fg)

end SAlgebra

end DayConvolution

section QuotientAndOver

universe u

namespace SAlgebra

/-- Congruence on an $\mathbb{S}$-algebra $A$: a levelwise setoid closed under
$\Gamma^{\mathrm{op}}$ maps and left and right smash multiplication. -/
structure Congruence (A : SAlgebra.{u}) : Type u where
  /-- Levelwise setoid on $A(k_+)$ for each arity $k \in \mathbb{N}$. -/
  r : ∀ k : ℕ, Setoid (A.obj k)
  /-- Closure under all $\Gamma^{\mathrm{op}}$ structure maps. -/
  map_rel : ∀ {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) {x₁ x₂ : A.obj k},
    (r k).r x₁ x₂ → (r ℓ).r (A.map f x₁) (A.map f x₂)
  /-- Closure under right smash multiplication (`mul _ y`). -/
  mul_rel_left : ∀ {k ℓ : ℕ} {x₁ x₂ : A.obj k} (y : A.obj ℓ),
    (r k).r x₁ x₂ → (r (k * ℓ)).r (A.mul x₁ y) (A.mul x₂ y)
  /-- Closure under left smash multiplication (`mul x _`). -/
  mul_rel_right : ∀ {k ℓ : ℕ} (x : A.obj k) {y₁ y₂ : A.obj ℓ},
    (r ℓ).r y₁ y₂ → (r (k * ℓ)).r (A.mul x y₁) (A.mul x y₂)

namespace Congruence

/-- Extensionality for $\mathbb{S}$-algebra congruences by levelwise equivalence relations. -/
@[ext] lemma ext {A : SAlgebra.{u}} {c₁ c₂ : Congruence A}
    (h : ∀ (k : ℕ) (x y : A.obj k), (c₁.r k).r x y ↔ (c₂.r k).r x y) : c₁ = c₂ := by
  obtain ⟨r₁, _, _, _⟩ := c₁
  obtain ⟨r₂, _, _, _⟩ := c₂
  have hr : r₁ = r₂ := funext fun k ↦ Setoid.ext (h k)
  subst hr; rfl

/-- Reflexivity of an $\mathbb{S}$-algebra congruence at level $k$. -/
lemma refl {A : SAlgebra.{u}} (c : Congruence A) {k : ℕ} (x : A.obj k) : (c.r k).r x x :=
  (c.r k).iseqv.refl x

/-- Symmetry of an $\mathbb{S}$-algebra congruence at level $k$. -/
lemma symm {A : SAlgebra.{u}} (c : Congruence A) {k : ℕ} {x y : A.obj k}
    (h : (c.r k).r x y) : (c.r k).r y x :=
  (c.r k).iseqv.symm h

/-- Transitivity of an $\mathbb{S}$-algebra congruence at level $k$. -/
lemma trans {A : SAlgebra.{u}} (c : Congruence A) {k : ℕ} {x y z : A.obj k}
    (hxy : (c.r k).r x y) (hyz : (c.r k).r y z) : (c.r k).r x z :=
  (c.r k).iseqv.trans hxy hyz

/-- Simultaneous closure of an $\mathbb{S}$-algebra congruence under smash multiplication in both
arguments. -/
lemma mul_rel {A : SAlgebra.{u}} (c : Congruence A) {k ℓ : ℕ}
    {x₁ x₂ : A.obj k} {y₁ y₂ : A.obj ℓ}
    (hx : (c.r k).r x₁ x₂) (hy : (c.r ℓ).r y₁ y₂) :
    (c.r (k * ℓ)).r (A.mul x₁ y₁) (A.mul x₂ y₂) :=
  c.trans (c.mul_rel_left y₁ hx) (c.mul_rel_right x₂ hy)

/-- Inductive congruence closure of a levelwise relation $R$ on an $\mathbb{S}$-algebra $A$. -/
inductive GenRel (A : SAlgebra.{u}) (R : ∀ k : ℕ, A.obj k → A.obj k → Prop) :
    ∀ k : ℕ, A.obj k → A.obj k → Prop
  /-- Generating pairs of the base relation $R$. -/
  | of {k : ℕ} {x y : A.obj k} : R k x y → GenRel A R k x y
  /-- Reflexivity closure. -/
  | refl {k : ℕ} (x : A.obj k) : GenRel A R k x x
  /-- Symmetry closure. -/
  | symm {k : ℕ} {x y : A.obj k} : GenRel A R k x y → GenRel A R k y x
  /-- Transitivity closure. -/
  | trans {k : ℕ} {x y z : A.obj k} :
      GenRel A R k x y → GenRel A R k y z → GenRel A R k x z
  /-- Closure under $\Gamma^{\mathrm{op}}$ structure maps. -/
  | map {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) {x y : A.obj k} :
      GenRel A R k x y → GenRel A R ℓ (A.map f x) (A.map f y)
  /-- Closure under right smash multiplication. -/
  | mul_left {k ℓ : ℕ} {x₁ x₂ : A.obj k} (y : A.obj ℓ) :
      GenRel A R k x₁ x₂ → GenRel A R (k * ℓ) (A.mul x₁ y) (A.mul x₂ y)
  /-- Closure under left smash multiplication. -/
  | mul_right {k ℓ : ℕ} (x : A.obj k) {y₁ y₂ : A.obj ℓ} :
      GenRel A R ℓ y₁ y₂ → GenRel A R (k * ℓ) (A.mul x y₁) (A.mul x y₂)

/-- The $\mathbb{S}$-algebra congruence generated by a levelwise relation $R$ on $A$. -/
def generate (A : SAlgebra.{u}) (R : ∀ k : ℕ, A.obj k → A.obj k → Prop) : Congruence A where
  r k := ⟨GenRel A R k, ⟨GenRel.refl, GenRel.symm, GenRel.trans⟩⟩
  map_rel := @fun _ _ f _ _ h ↦ GenRel.map f h
  mul_rel_left y h := GenRel.mul_left y h
  mul_rel_right := @fun _ _ x _ _ h ↦ GenRel.mul_right x h

/-- Every pair in the generating relation $R$ belongs to `SAlgebra.Congruence.generate`. -/
lemma generate_rel_of {A : SAlgebra.{u}} (R : ∀ k : ℕ, A.obj k → A.obj k → Prop)
    {k : ℕ} {x y : A.obj k} (h : R k x y) : ((generate A R).r k).r x y :=
  GenRel.of h

/-- Any $\mathbb{S}$-algebra morphism coequalizing $R$ coequalizes
`SAlgebra.Congruence.generate`. -/
lemma hom_eq_of_generate {A B : SAlgebra.{u}} (R : ∀ k : ℕ, A.obj k → A.obj k → Prop)
    (φ : A ⟶ B) (hR : ∀ {k : ℕ} {x y : A.obj k}, R k x y → φ.toHom.app k x = φ.toHom.app k y)
    {k : ℕ} {x y : A.obj k} (h : ((generate A R).r k).r x y) :
    φ.toHom.app k x = φ.toHom.app k y := by
  induction h with
  | of hxy => exact hR hxy
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | map f _ ih => rw [SModule.naturality φ.toHom f, ih, SModule.naturality φ.toHom f]
  | mul_left y _ ih => rw [φ.map_mul, ih, φ.map_mul]
  | mul_right x _ ih => rw [φ.map_mul, ih, φ.map_mul]

end Congruence

/-- Quotient $\mathbb{S}$-algebra $A / c$ by an $\mathbb{S}$-algebra congruence $c$. -/
def Quotient (A : SAlgebra.{u}) (c : Congruence A) : SAlgebra.{u} where
  obj k := _root_.Quotient (c.r k)
  zero k := Quotient.mk (c.r k) (A.zero k)
  subsingleton_zero := ⟨fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ by
    rw [A.eq_zero_of_zero a, A.eq_zero_of_zero b]⟩
  map f := Quotient.lift (fun x ↦ Quotient.mk _ (A.map f x)) fun _ _ h ↦
    Quotient.sound (c.map_rel f h)
  map_zero f := congrArg (Quotient.mk _) (A.map_zero f)
  map_id k x := Quotient.inductionOn x fun a ↦ congrArg (Quotient.mk _) (A.map_id k a)
  map_comp f g x := Quotient.inductionOn x fun a ↦ congrArg (Quotient.mk _) (A.map_comp f g a)
  one := Quotient.mk (c.r 1) A.one
  mul := Quotient.lift₂ (fun x y ↦ Quotient.mk _ (A.mul x y)) fun _ _ _ _ hx hy ↦
    Quotient.sound (c.mul_rel hx hy)
  mul_zero_left y := Quotient.inductionOn y fun b ↦ congrArg (Quotient.mk _) (A.mul_zero_left b)
  mul_zero_right x := Quotient.inductionOn x fun a ↦ congrArg (Quotient.mk _) (A.mul_zero_right a)
  mul_naturality f g x y := Quotient.inductionOn₂ x y fun a b ↦
    congrArg (Quotient.mk _) (A.mul_naturality f g a b)
  one_mul y := Quotient.inductionOn y fun b ↦ congrArg (Quotient.mk _) (A.one_mul b)
  mul_one x := Quotient.inductionOn x fun a ↦ congrArg (Quotient.mk _) (A.mul_one a)
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun a b d ↦
    congrArg (Quotient.mk _) (A.mul_assoc a b d)

/-- Quotienting preserves commutativity of an $\mathbb{S}$-algebra. -/
theorem isCommSAlgebra_quotient {A : SAlgebra.{u}} (hA : IsCommSAlgebra A) (c : Congruence A) :
    IsCommSAlgebra (Quotient A c) := fun x y ↦
  Quotient.inductionOn₂ x y fun a b ↦ congrArg (Quotient.mk _) (hA a b)

namespace Quotient

/-- Level-$k$ carrier of `SAlgebra.Quotient`. -/
@[simp, grind =] lemma obj_eq (A : SAlgebra.{u}) (c : Congruence A) (k : ℕ) :
    (Quotient A c).obj k = _root_.Quotient (c.r k) := rfl

/-- Level-$k$ basepoint of `SAlgebra.Quotient`. -/
@[simp, grind =] lemma zero_eq (A : SAlgebra.{u}) (c : Congruence A) (k : ℕ) :
    (Quotient A c).zero k = _root_.Quotient.mk (c.r k) (A.zero k) := rfl

/-- Unit element of `SAlgebra.Quotient`. -/
@[simp, grind =] lemma one_eq (A : SAlgebra.{u}) (c : Congruence A) :
    (Quotient A c).one = _root_.Quotient.mk (c.r 1) A.one := rfl

/-- Functorial action on `SAlgebra.Quotient` on quotient classes. -/
@[simp, grind =] lemma map_mk {A : SAlgebra.{u}} (c : Congruence A) {k ℓ : ℕ}
    (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (x : A.obj k) :
    (Quotient A c).map f (_root_.Quotient.mk (c.r k) x) =
      _root_.Quotient.mk (c.r ℓ) (A.map f x) := rfl

/-- Multiplication on `SAlgebra.Quotient` on quotient classes. -/
@[simp, grind =] lemma mul_mk {A : SAlgebra.{u}} (c : Congruence A) {k ℓ : ℕ}
    (x : A.obj k) (y : A.obj ℓ) :
    (Quotient A c).mul (_root_.Quotient.mk (c.r k) x) (_root_.Quotient.mk (c.r ℓ) y) =
      _root_.Quotient.mk (c.r (k * ℓ)) (A.mul x y) := rfl

/-- Canonical quotient $\mathbb{S}$-algebra morphism $A \longrightarrow A / c$. -/
def mkHom (A : SAlgebra.{u}) (c : Congruence A) : A ⟶ Quotient A c where
  toHom := SModule.homMk (fun k x ↦ _root_.Quotient.mk (c.r k) x) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  map_one := rfl
  map_mul _ _ := rfl

/-- Levelwise evaluation of `SAlgebra.Quotient.mkHom`. -/
@[simp, grind =] lemma mkHom_toHom_app (A : SAlgebra.{u}) (c : Congruence A) (k : ℕ)
    (x : A.obj k) :
    (mkHom A c).toHom.app k x = _root_.Quotient.mk (c.r k) x := rfl

/-- Surjectivity of `SAlgebra.Quotient.mkHom` at every arity. -/
lemma mkHom_surjective (A : SAlgebra.{u}) (c : Congruence A) (k : ℕ) :
    Function.Surjective ((mkHom A c).toHom.app k) :=
  _root_.Quotient.exists_rep

/-- Descend an $\mathbb{S}$-algebra morphism $A \longrightarrow B$ respecting $c$ to the quotient
$A / c \longrightarrow B$. -/
def liftHom {A B : SAlgebra.{u}} (c : Congruence A) (φ : A ⟶ B)
    (hφ : ∀ {k : ℕ} {x y : A.obj k}, (c.r k).r x y → φ.toHom.app k x = φ.toHom.app k y) :
    Quotient A c ⟶ B where
  toHom := SModule.homMk (fun k ↦ _root_.Quotient.lift (φ.toHom.app k) fun _ _ h ↦ hφ h)
    (fun k ↦ SModule.app_zero φ.toHom k)
    (fun f z ↦ _root_.Quotient.inductionOn z fun x ↦ SModule.naturality φ.toHom f x)
  map_one := φ.map_one
  map_mul z₁ z₂ := _root_.Quotient.inductionOn₂ z₁ z₂ fun x y ↦ φ.map_mul x y

/-- Pointwise evaluation of `SAlgebra.Quotient.liftHom` on quotient classes. -/
@[simp, grind =] lemma liftHom_mk {A B : SAlgebra.{u}} (c : Congruence A) (φ : A ⟶ B)
    (hφ : ∀ {k : ℕ} {x y : A.obj k}, (c.r k).r x y → φ.toHom.app k x = φ.toHom.app k y)
    (k : ℕ) (x : A.obj k) :
    (liftHom c φ hφ).toHom.app k (_root_.Quotient.mk (c.r k) x) = φ.toHom.app k x := rfl

/-- Precomposing `SAlgebra.Quotient.liftHom` with `SAlgebra.Quotient.mkHom` recovers the original
morphism. -/
@[simp, grind =] lemma mkHom_comp_liftHom {A B : SAlgebra.{u}} (c : Congruence A) (φ : A ⟶ B)
    (hφ : ∀ {k : ℕ} {x y : A.obj k}, (c.r k).r x y → φ.toHom.app k x = φ.toHom.app k y) :
    mkHom A c ≫ liftHom c φ hφ = φ :=
  hom_ext fun _ _ ↦ rfl

/-- Universal property bijection for `SAlgebra.Quotient`: morphisms $A / c \longrightarrow B$
correspond bijectively to morphisms $A \longrightarrow B$ coequalizing $c$. -/
def homEquiv (A : SAlgebra.{u}) (c : Congruence A) (B : SAlgebra.{u}) :
    (Quotient A c ⟶ B) ≃
      {φ : A ⟶ B // ∀ {k : ℕ} {x y : A.obj k}, (c.r k).r x y → φ.toHom.app k x = φ.toHom.app k y}
    where
  toFun ψ := ⟨mkHom A c ≫ ψ, fun h ↦ by
    change ψ.toHom.app _ ((mkHom A c).toHom.app _ _) = ψ.toHom.app _ ((mkHom A c).toHom.app _ _)
    rw [mkHom_toHom_app, mkHom_toHom_app, _root_.Quotient.sound h]⟩
  invFun φ := liftHom c φ.val φ.property
  left_inv ψ := hom_ext fun k z ↦ _root_.Quotient.inductionOn z fun _ ↦ rfl
  right_inv φ := Subtype.ext (mkHom_comp_liftHom c φ.val φ.property)

/-- Forward evaluation of `SAlgebra.Quotient.homEquiv`. -/
@[simp, grind =] lemma homEquiv_apply (A : SAlgebra.{u}) (c : Congruence A) (B : SAlgebra.{u})
    (ψ : Quotient A c ⟶ B) :
    (homEquiv A c B ψ).val = mkHom A c ≫ ψ := rfl

/-- Inverse evaluation of `SAlgebra.Quotient.homEquiv`. -/
@[simp, grind =] lemma homEquiv_symm_apply (A : SAlgebra.{u}) (c : Congruence A) (B : SAlgebra.{u})
    (φ : {φ : A ⟶ B //
      ∀ {k : ℕ} {x y : A.obj k}, (c.r k).r x y → φ.toHom.app k x = φ.toHom.app k y}) :
    (homEquiv A c B).symm φ = liftHom c φ.val φ.property := rfl

end Quotient

end SAlgebra

namespace SegalGammaSet

/-- A commutative $\mathbb{S}$-algebra over a base $\mathbb{S}$-algebra $K$. -/
@[ext] structure CommSAlgebraOver (K : SAlgebra.{u}) : Type (u + 1) where
  /-- Underlying $\mathbb{S}$-algebra. -/
  toSAlgebra : SAlgebra.{u}
  /-- Commutativity of the underlying $\mathbb{S}$-algebra. -/
  isComm : IsCommSAlgebra toSAlgebra
  /-- Structure morphism $K \longrightarrow A$ equipping $A$ as a $K$-algebra. -/
  structureHom : K ⟶ toSAlgebra

namespace CommSAlgebraOver

/-- Morphisms of commutative $\mathbb{S}$-algebras over $K$: $\mathbb{S}$-algebra morphisms
commuting with the structure morphisms from $K$. -/
@[ext] structure Hom {K : SAlgebra.{u}} (A B : CommSAlgebraOver K) : Type u where
  /-- Underlying morphism of $\mathbb{S}$-algebras. -/
  toHom : A.toSAlgebra ⟶ B.toSAlgebra
  /-- Compatibility with the $K$-algebra structure morphisms. -/
  map_structure' : A.structureHom ≫ toHom = B.structureHom

/-- Category structure on commutative $\mathbb{S}$-algebras over $K$. -/
instance instLargeCategory (K : SAlgebra.{u}) : LargeCategory (CommSAlgebraOver K) where
  Hom := Hom
  id A := ⟨𝟙 A.toSAlgebra, Category.comp_id _⟩
  comp φ ψ := ⟨φ.toHom ≫ ψ.toHom, by
    rw [← Category.assoc, φ.map_structure', ψ.map_structure']⟩

/-- Construct a morphism in `CommSAlgebraOver` from an underlying $\mathbb{S}$-algebra morphism
commuting with the structure morphisms. -/
def homMk {K : SAlgebra.{u}} {A B : CommSAlgebraOver K} (toHom : A.toSAlgebra ⟶ B.toSAlgebra)
    (map_structure : A.structureHom ≫ toHom = B.structureHom) : A ⟶ B :=
  ⟨toHom, map_structure⟩

/-- Extensionality for morphisms in `CommSAlgebraOver` by underlying levelwise evaluation. -/
@[ext] lemma hom_ext {K : SAlgebra.{u}} {A B : CommSAlgebraOver K} {φ ψ : A ⟶ B}
    (h : ∀ (k : ℕ) (x : A.toSAlgebra.obj k), φ.toHom.toHom.app k x = ψ.toHom.toHom.app k x) :
    φ = ψ :=
  Hom.ext (SAlgebra.hom_ext h)

/-- Underlying $\mathbb{S}$-algebra morphism of `CommSAlgebraOver.homMk`. -/
@[simp, grind =] lemma homMk_toHom {K : SAlgebra.{u}} {A B : CommSAlgebraOver K}
    (toHom : A.toSAlgebra ⟶ B.toSAlgebra)
    (map_structure : A.structureHom ≫ toHom = B.structureHom) :
    (homMk toHom map_structure).toHom = toHom := rfl

/-- Underlying $\mathbb{S}$-algebra morphism of the identity in `CommSAlgebraOver`. -/
@[simp, grind =] lemma id_toHom {K : SAlgebra.{u}} (A : CommSAlgebraOver K) :
    (𝟙 A : A ⟶ A).toHom = 𝟙 A.toSAlgebra := rfl

/-- Underlying $\mathbb{S}$-algebra morphism of a composite in `CommSAlgebraOver`. -/
@[simp, grind =] lemma comp_toHom {K : SAlgebra.{u}} {A B C : CommSAlgebraOver K}
    (φ : A ⟶ B) (ψ : B ⟶ C) : (φ ≫ ψ).toHom = φ.toHom ≫ ψ.toHom := rfl

/-- Every morphism in `CommSAlgebraOver` preserves the $K$-algebra structure morphism. -/
@[simp, grind =] lemma Hom.map_structure {K : SAlgebra.{u}} {A B : CommSAlgebraOver K}
    (φ : A ⟶ B) :
    A.structureHom ≫ φ.toHom = B.structureHom := φ.map_structure'

/-- Generating $K$-linearity relation on `SAlgebra.dayTensor` identifying the left and right
$K$-actions. -/
def tensorRel {K : SAlgebra.{u}} (A B : CommSAlgebraOver K) (r : ℕ)
    (x y : (SAlgebra.dayTensor A.toSAlgebra B.toSAlgebra A.isComm B.isComm).obj r) : Prop :=
  ∃ c : K.obj r,
    x = (SAlgebra.dayTensorInl A.toSAlgebra B.toSAlgebra A.isComm B.isComm).toHom.app r
        (A.structureHom.toHom.app r c) ∧
      y = (SAlgebra.dayTensorInr A.toSAlgebra B.toSAlgebra A.isComm B.isComm).toHom.app r
        (B.structureHom.toHom.app r c)

/-- Congruence on `SAlgebra.dayTensor` generated by `CommSAlgebraOver.tensorRel`. -/
def tensorCongruence {K : SAlgebra.{u}} (A B : CommSAlgebraOver K) :
    SAlgebra.Congruence (SAlgebra.dayTensor A.toSAlgebra B.toSAlgebra A.isComm B.isComm) :=
  SAlgebra.Congruence.generate _ (tensorRel A B)

/-- Relative Lydakis--Day tensor product $A \otimes_K B$ of commutative $\mathbb{S}$-algebras
over $K$. -/
def tensor {K : SAlgebra.{u}} (A B : CommSAlgebraOver K) : CommSAlgebraOver K where
  toSAlgebra := SAlgebra.Quotient
    (SAlgebra.dayTensor A.toSAlgebra B.toSAlgebra A.isComm B.isComm) (tensorCongruence A B)
  isComm := SAlgebra.isCommSAlgebra_quotient
    (SAlgebra.isCommSAlgebra_dayTensor A.toSAlgebra B.toSAlgebra A.isComm B.isComm)
    (tensorCongruence A B)
  structureHom := A.structureHom ≫
    SAlgebra.dayTensorInl A.toSAlgebra B.toSAlgebra A.isComm B.isComm ≫
      SAlgebra.Quotient.mkHom _ (tensorCongruence A B)

/-- Canonical left inclusion $A \longrightarrow A \otimes_K B$ of commutative $\mathbb{S}$-algebras
over $K$. -/
def tensorInl {K : SAlgebra.{u}} (A B : CommSAlgebraOver K) : A ⟶ A.tensor B :=
  homMk
    (SAlgebra.dayTensorInl A.toSAlgebra B.toSAlgebra A.isComm B.isComm ≫
      SAlgebra.Quotient.mkHom _ (tensorCongruence A B))
    rfl

/-- Canonical right inclusion $B \longrightarrow A \otimes_K B$ of commutative $\mathbb{S}$-algebras
over $K$. -/
def tensorInr {K : SAlgebra.{u}} (A B : CommSAlgebraOver K) : B ⟶ A.tensor B :=
  homMk
    (SAlgebra.dayTensorInr A.toSAlgebra B.toSAlgebra A.isComm B.isComm ≫
      SAlgebra.Quotient.mkHom _ (tensorCongruence A B))
    (SAlgebra.hom_ext fun r c ↦ by
      change (SAlgebra.Quotient.mkHom _ (tensorCongruence A B)).toHom.app r
          ((SAlgebra.dayTensorInr A.toSAlgebra B.toSAlgebra A.isComm B.isComm).toHom.app r
            (B.structureHom.toHom.app r c)) =
        (SAlgebra.Quotient.mkHom _ (tensorCongruence A B)).toHom.app r
          ((SAlgebra.dayTensorInl A.toSAlgebra B.toSAlgebra A.isComm B.isComm).toHom.app r
            (A.structureHom.toHom.app r c))
      rw [SAlgebra.Quotient.mkHom_toHom_app, SAlgebra.Quotient.mkHom_toHom_app]
      exact (Quotient.sound (SAlgebra.Congruence.generate_rel_of (tensorRel A B)
        ⟨c, rfl, rfl⟩)).symm)

/-- Base-linearity law identifying the two $K$-actions on $A \otimes_K B$. -/
@[grind =] theorem tensorInl_structureHom_eq_tensorInr {K : SAlgebra.{u}}
    (A B : CommSAlgebraOver K) :
    A.structureHom ≫ (tensorInl A B).toHom = B.structureHom ≫ (tensorInr A B).toHom :=
  (tensorInl A B).map_structure.trans (tensorInr A B).map_structure.symm

/-- Pointwise base-linearity law on elements of $K(r_+)$ in $A \otimes_K B$. -/
theorem tensorInl_structureHom_app_eq_tensorInr {K : SAlgebra.{u}}
    (A B : CommSAlgebraOver K) (r : ℕ) (c : K.obj r) :
    (tensorInl A B).toHom.toHom.app r (A.structureHom.toHom.app r c) =
      (tensorInr A B).toHom.toHom.app r (B.structureHom.toHom.app r c) :=
  congrArg (fun φ : K ⟶ (A.tensor B).toSAlgebra ↦ φ.toHom.app r c)
    (tensorInl_structureHom_eq_tensorInr A B)

/-- Universal lift $A \otimes_K B \longrightarrow C$ of a pair of $K$-algebra morphisms into
$C$. -/
def tensorLift {K : SAlgebra.{u}} {A B C : CommSAlgebraOver K}
    (f : A ⟶ C) (g : B ⟶ C) : A.tensor B ⟶ C :=
  let dayHom : SAlgebra.dayTensor A.toSAlgebra B.toSAlgebra A.isComm B.isComm ⟶ C.toSAlgebra :=
    (SAlgebra.dayTensorHomEquiv A.toSAlgebra B.toSAlgebra C.toSAlgebra
      A.isComm B.isComm C.isComm).symm (f.toHom, g.toHom)
  have hrel : ∀ {r : ℕ} {x y : (SAlgebra.dayTensor A.toSAlgebra B.toSAlgebra
      A.isComm B.isComm).obj r},
      ((tensorCongruence A B).r r).r x y → dayHom.toHom.app r x = dayHom.toHom.app r y := by
    refine SAlgebra.Congruence.hom_eq_of_generate (tensorRel A B) dayHom ?_
    rintro r x y ⟨c, rfl, rfl⟩
    have hL : dayHom.toHom.app r
        ((SAlgebra.dayTensorInl A.toSAlgebra B.toSAlgebra A.isComm B.isComm).toHom.app r
          (A.structureHom.toHom.app r c)) = C.structureHom.toHom.app r c := by
      have hcomp :
          (SAlgebra.dayTensorInl A.toSAlgebra B.toSAlgebra A.isComm B.isComm ≫ dayHom).toHom.app r
            (A.structureHom.toHom.app r c) = f.toHom.toHom.app r (A.structureHom.toHom.app r c) :=
        congrArg (fun φ : A.toSAlgebra ⟶ C.toSAlgebra ↦ φ.toHom.app r
            (A.structureHom.toHom.app r c))
          (SAlgebra.dayTensorInl_comp_dayTensorHomEquiv_symm A.isComm B.isComm C.isComm
            (f.toHom, g.toHom))
      exact hcomp.trans (congrArg (fun ψ : K ⟶ C.toSAlgebra ↦ ψ.toHom.app r c) f.map_structure)
    have hR : dayHom.toHom.app r
        ((SAlgebra.dayTensorInr A.toSAlgebra B.toSAlgebra A.isComm B.isComm).toHom.app r
          (B.structureHom.toHom.app r c)) = C.structureHom.toHom.app r c := by
      have hcomp :
          (SAlgebra.dayTensorInr A.toSAlgebra B.toSAlgebra A.isComm B.isComm ≫ dayHom).toHom.app r
            (B.structureHom.toHom.app r c) = g.toHom.toHom.app r (B.structureHom.toHom.app r c) :=
        congrArg (fun φ : B.toSAlgebra ⟶ C.toSAlgebra ↦ φ.toHom.app r
            (B.structureHom.toHom.app r c))
          (SAlgebra.dayTensorInr_comp_dayTensorHomEquiv_symm A.isComm B.isComm C.isComm
            (f.toHom, g.toHom))
      exact hcomp.trans (congrArg (fun ψ : K ⟶ C.toSAlgebra ↦ ψ.toHom.app r c) g.map_structure)
    exact hL.trans hR.symm
  homMk (SAlgebra.Quotient.liftHom (tensorCongruence A B) dayHom hrel) (by
    change (A.structureHom ≫
        SAlgebra.dayTensorInl A.toSAlgebra B.toSAlgebra A.isComm B.isComm ≫
          SAlgebra.Quotient.mkHom _ (tensorCongruence A B)) ≫
        SAlgebra.Quotient.liftHom (tensorCongruence A B) dayHom hrel = C.structureHom
    rw [Category.assoc, Category.assoc, SAlgebra.Quotient.mkHom_comp_liftHom,
      SAlgebra.dayTensorInl_comp_dayTensorHomEquiv_symm A.isComm B.isComm C.isComm
        (f.toHom, g.toHom),
      f.map_structure])

/-- Universal coproduct equivalence `(A.tensor B ⟶ C) ≃ (A ⟶ C) × (B ⟶ C)` for commutative
$\mathbb{S}$-algebras over $K$. -/
def tensorHomEquiv {K : SAlgebra.{u}} (A B C : CommSAlgebraOver K) :
    (A.tensor B ⟶ C) ≃ (A ⟶ C) × (B ⟶ C) where
  toFun φ := (tensorInl A B ≫ φ, tensorInr A B ≫ φ)
  invFun fg := tensorLift fg.1 fg.2
  left_inv φ := by
    apply Hom.ext
    let dayHom : SAlgebra.dayTensor A.toSAlgebra B.toSAlgebra A.isComm B.isComm ⟶ C.toSAlgebra :=
      (SAlgebra.dayTensorHomEquiv A.toSAlgebra B.toSAlgebra C.toSAlgebra
        A.isComm B.isComm C.isComm).symm ((tensorInl A B ≫ φ).toHom, (tensorInr A B ≫ φ).toHom)
    have hday : dayHom = SAlgebra.Quotient.mkHom _ (tensorCongruence A B) ≫ φ.toHom := by
      apply (SAlgebra.dayTensorHomEquiv A.toSAlgebra B.toSAlgebra C.toSAlgebra
        A.isComm B.isComm C.isComm).injective
      dsimp only [dayHom]
      rw [SAlgebra.dayTensorHomEquiv_apply, SAlgebra.dayTensorHomEquiv_apply,
        SAlgebra.dayTensorInl_comp_dayTensorHomEquiv_symm,
        SAlgebra.dayTensorInr_comp_dayTensorHomEquiv_symm]
      ext1
      · change (tensorInl A B).toHom ≫ φ.toHom =
          SAlgebra.dayTensorInl _ _ _ _ ≫ (SAlgebra.Quotient.mkHom _ _ ≫ φ.toHom)
        exact Category.assoc _ _ _
      · change (tensorInr A B).toHom ≫ φ.toHom =
          SAlgebra.dayTensorInr _ _ _ _ ≫ (SAlgebra.Quotient.mkHom _ _ ≫ φ.toHom)
        exact Category.assoc _ _ _
    refine SAlgebra.hom_ext fun k z ↦ Quotient.inductionOn z fun x ↦ ?_
    change (SAlgebra.Quotient.liftHom (tensorCongruence A B) dayHom _).toHom.app k
        (_root_.Quotient.mk ((tensorCongruence A B).r k) x) =
      φ.toHom.toHom.app k (_root_.Quotient.mk ((tensorCongruence A B).r k) x)
    rw [SAlgebra.Quotient.liftHom_mk, ← SAlgebra.Quotient.mkHom_toHom_app]
    exact congrArg (fun η : SAlgebra.dayTensor _ _ _ _ ⟶ C.toSAlgebra ↦ η.toHom.app k x)
      hday
  right_inv fg := Prod.ext
    (Hom.ext (by
      change (SAlgebra.dayTensorInl A.toSAlgebra B.toSAlgebra A.isComm B.isComm ≫
          SAlgebra.Quotient.mkHom _ (tensorCongruence A B)) ≫
          SAlgebra.Quotient.liftHom (tensorCongruence A B) _ _ = fg.1.toHom
      rw [Category.assoc, SAlgebra.Quotient.mkHom_comp_liftHom,
        SAlgebra.dayTensorInl_comp_dayTensorHomEquiv_symm]))
    (Hom.ext (by
      change (SAlgebra.dayTensorInr A.toSAlgebra B.toSAlgebra A.isComm B.isComm ≫
          SAlgebra.Quotient.mkHom _ (tensorCongruence A B)) ≫
          SAlgebra.Quotient.liftHom (tensorCongruence A B) _ _ = fg.2.toHom
      rw [Category.assoc, SAlgebra.Quotient.mkHom_comp_liftHom,
        SAlgebra.dayTensorInr_comp_dayTensorHomEquiv_symm]))

/-- Forward evaluation of `CommSAlgebraOver.tensorHomEquiv`. -/
@[simp, grind =] lemma tensorHomEquiv_apply {K : SAlgebra.{u}} (A B C : CommSAlgebraOver K)
    (φ : A.tensor B ⟶ C) :
    tensorHomEquiv A B C φ = (tensorInl A B ≫ φ, tensorInr A B ≫ φ) := rfl

/-- Precomposing the inverse of `CommSAlgebraOver.tensorHomEquiv` with `CommSAlgebraOver.tensorInl`
recovers the first morphism. -/
@[simp, grind =] lemma tensorInl_comp_tensorHomEquiv_symm {K : SAlgebra.{u}}
    (A B C : CommSAlgebraOver K) (fg : (A ⟶ C) × (B ⟶ C)) :
    tensorInl A B ≫ (tensorHomEquiv A B C).symm fg = fg.1 :=
  congrArg Prod.fst ((tensorHomEquiv A B C).apply_symm_apply fg)

/-- Precomposing the inverse of `CommSAlgebraOver.tensorHomEquiv` with `CommSAlgebraOver.tensorInr`
recovers the second morphism. -/
@[simp, grind =] lemma tensorInr_comp_tensorHomEquiv_symm {K : SAlgebra.{u}}
    (A B C : CommSAlgebraOver K) (fg : (A ⟶ C) × (B ⟶ C)) :
    tensorInr A B ≫ (tensorHomEquiv A B C).symm fg = fg.2 :=
  congrArg Prod.snd ((tensorHomEquiv A B C).apply_symm_apply fg)

end CommSAlgebraOver

/-- Canonical `CommSAlgebraOver spmSAlgebraU` instance on the Eilenberg--MacLane
$\mathbb{S}$-algebra $HR$ of any commutative ring $R$. -/
def emCommSAlgebraOverSpm (R : Type u) [CommRing R] : CommSAlgebraOver spmSAlgebraU.{u} where
  toSAlgebra := emSAlgebra R
  isComm := isCommSAlgebra_emSAlgebra R
  structureHom := spmToEmSAlgebraHomU R

/-- Non-vacuity witness: in `(emCommSAlgebraOverSpm ℤ).tensor (emCommSAlgebraOverSpm ℤ)`, the
canonical inclusions identify the constant $-1$ tuples coming from `spmSAlgebraUEps`. -/
theorem emCommSAlgebraOverSpm_int_tensor_neg_one :
    ((emCommSAlgebraOverSpm ℤ).tensorInl (emCommSAlgebraOverSpm ℤ)).toHom.toHom.app 1
        (fun _ ↦ (-1 : ℤ)) =
      ((emCommSAlgebraOverSpm ℤ).tensorInr (emCommSAlgebraOverSpm ℤ)).toHom.toHom.app 1
        (fun _ ↦ (-1 : ℤ)) := by
  have h := CommSAlgebraOver.tensorInl_structureHom_app_eq_tensorInr
    (emCommSAlgebraOverSpm ℤ) (emCommSAlgebraOverSpm ℤ) 1 spmSAlgebraUEps
  change ((emCommSAlgebraOverSpm ℤ).tensorInl (emCommSAlgebraOverSpm ℤ)).toHom.toHom.app 1
      ((spmToEmSAlgebraHomU ℤ).toHom.app 1 spmSAlgebraUEps) =
    ((emCommSAlgebraOverSpm ℤ).tensorInr (emCommSAlgebraOverSpm ℤ)).toHom.toHom.app 1
      ((spmToEmSAlgebraHomU ℤ).toHom.app 1 spmSAlgebraUEps) at h
  rwa [spmToEmSAlgebraHomU_eps] at h

end SegalGammaSet

end QuotientAndOver
